//! Attach the diagnostic record to the link, so installation still renames one file.
use super::llvm_backend as backend;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::process::Command;

/// Keys are logical input names. The initial checkout and temporary directory
/// locations are not required to compare two records.
#[derive(Default, Serialize)]
pub(super) struct Inputs {
    pub(super) sha256: BTreeMap<&'static str, String>,
    pub(super) lean_toolchain: Option<&'static str>,
}

impl Inputs {
    pub(super) fn bytes(&mut self, name: &'static str, bytes: &[u8]) {
        self.sha256
            .insert(name, format!("{:x}", Sha256::digest(bytes)));
    }

    pub(super) fn object(&mut self, path: &Path) -> io::Result<()> {
        let mut hash = Sha256::new();
        io::copy(&mut File::open(path)?, &mut hash)?;
        self.sha256
            .insert("program.o", format!("{:x}", hash.finalize()));
        Ok(())
    }
}

pub(super) fn attach(
    command: &mut Command,
    directory: &Path,
    kind: &str,
    triple: &str,
    layout: &str,
    ir: &str,
    inputs: Inputs,
) -> io::Result<()> {
    let mut arguments = Vec::new();
    for arg in command.get_args() {
        let path = Path::new(arg);
        let value = if let Ok(private) = path.strip_prefix(directory) {
            private.to_str()
        } else if arguments.last() == Some(&"-L") {
            // boxed_linker passes the selected Lean installation's lib directory.
            Some("$lean/lib")
        } else {
            arg.to_str().filter(|arg| arg.starts_with('-'))
        }
        .ok_or_else(|| io::Error::other("unexpected native linker argument"))?;
        arguments.push(value);
    }
    let record = serde_json::json!({
        "schema": "vastitas.native-build.v1",
        "artifact": kind,
        "verification_endpoint": "modeled-llvm-bytes",
        "llvm": {
            "version": "23.1.4", "bindings": "llvm-sys 231.0.1", "linkage": "static",
            "static_archives_sha256": env!("VASTITAS_LLVM_ARCHIVES_SHA256"),
            "static_archive_count": env!("VASTITAS_LLVM_ARCHIVES_COUNT").parse::<u32>().unwrap(),
            "triple": triple, "layout": layout,
            "cpu": backend::CPU.to_str().unwrap(), "features": backend::FEATURES.to_str().unwrap(),
            "codegen": format!("{:?}", backend::OPT), "relocation": format!("{:?}", backend::RELOC),
            "code_model": format!("{:?}", backend::MODEL), "passes": [], "ir": ir,
        },
        "driver": if inputs.lean_toolchain.is_some() { "leanc" } else { "host-cc" },
        "link_arguments": arguments,
        "link_inputs": inputs,
    });
    if cfg!(target_os = "macos") {
        let path = directory.join("native-build.json");
        let mut out = BufWriter::new(File::create_new(&path)?);
        serde_json::to_writer(&mut out, &record)?;
        out.flush()?;
        command
            .args([
                "-Xlinker",
                "-sectcreate",
                "-Xlinker",
                "__TEXT",
                "-Xlinker",
                "__vastitas",
                "-Xlinker",
            ])
            .arg(path);
    } else {
        // A non-allocated ELF section occupies no space in the process image.
        // Encode data as quoted assembler strings so a build path containing
        // quotes, commas or newlines never becomes part of the assembly.
        let path = directory.join("native-build.s");
        let mut out = BufWriter::new(File::create_new(&path)?);
        writeln!(out, ".section .vastitas.build,\"\"")?;
        let bytes = serde_json::to_vec(&record)?;
        for chunk in bytes.chunks(1024) {
            out.write_all(b".ascii \"")?;
            for &b in chunk {
                match b {
                    b'"' | b'\\' => out.write_all(&[b'\\', b])?,
                    b' '..=b'~' => out.write_all(&[b])?,
                    _ => write!(out, "\\{b:03o}")?,
                }
            }
            out.write_all(b"\"\n")?;
        }
        writeln!(out, ".section .note.GNU-stack,\"\"")?;
        out.flush()?;
        command.arg(path);
    }
    Ok(())
}
