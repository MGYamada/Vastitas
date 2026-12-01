//! Snapshot the selected numerical link inputs into a private build directory.
use super::{Sources, shown};
use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

const INPUTS: [&str; 3] = [
    "include/cblas.h",
    "include/openblas_config.h",
    "lib/libopenblas.a",
];

pub(super) struct Provider<'a> {
    pub(super) prefix: &'a Path,
    pub(super) bundled: bool,
}

impl<'a> Provider<'a> {
    pub(super) fn select(explicit: Option<&'a Path>, bundled: Option<&'a Path>) -> Option<Self> {
        let prefix = explicit.or(bundled)?;
        let bundled = bundled.is_some_and(|installed| {
            if prefix == installed {
                return true;
            }
            let (Ok(a), Ok(b)) = (prefix.metadata(), installed.metadata()) else {
                return false;
            };
            (a.dev(), a.ino()) == (b.dev(), b.ino())
        });
        Some(Self { prefix, bundled })
    }

    pub(super) fn snapshot(
        &self,
        directory: &Path,
        sources: &mut Sources,
    ) -> Result<PathBuf, String> {
        let dest = directory.join("openblas");
        // Pre-digest distributions select only the prefix. Qualified launchers
        // provide all three pins even when the caller changes its environment.
        let pins = if self.bundled {
            std::env::var_os("VASTITAS_BUNDLED_OPENBLAS_SHA256")
        } else {
            None
        };
        let pins = pins.as_deref().map(parse_pins).transpose()?;
        for subdir in ["include", "lib"] {
            fs::create_dir_all(dest.join(subdir))
                .map_err(|e| format!("E_BUILD: cannot create private OpenBLAS directory: {e}"))?;
        }
        for (index, name) in INPUTS.iter().enumerate() {
            let path = self.prefix.join(name);
            snapshot_input(
                &path,
                &dest.join(name),
                pins.as_ref().map(|p| p[index]),
                sources,
            )
            .map_err(|e| format!("E_BUILD: cannot stage OpenBLAS input {}: {e}", shown(&path)))?;
        }
        Ok(dest)
    }
}

fn parse_pins(raw: &OsStr) -> Result<[&str; INPUTS.len()], String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Digests<'a> {
        #[serde(rename = "include/cblas.h")]
        cblas: &'a str,
        #[serde(rename = "include/openblas_config.h")]
        config: &'a str,
        #[serde(rename = "lib/libopenblas.a")]
        archive: &'a str,
    }
    let pins: Digests<'_> = serde_json::from_slice(raw.as_encoded_bytes())
        .map_err(|_| "E_BUILD: invalid bundled OpenBLAS SHA-256 identities")?;
    Ok([pins.cblas, pins.config, pins.archive])
}

fn snapshot_input(
    path: &Path,
    dest: &Path,
    pin: Option<&str>,
    sources: &mut Sources,
) -> io::Result<()> {
    let canonical = path.canonicalize()?;
    let source = File::options()
        .read(true)
        .custom_flags(nix::libc::O_NONBLOCK)
        .open(&canonical)?;
    let meta = source.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::other("expected a regular file"));
    }
    sources.protect_input(canonical, &meta, "OpenBLAS input");
    let mut input = source.take(meta.len().saturating_add(1));
    let mut output = File::create_new(dest)?;
    if let Some(expected) = pin {
        let mut hash = Sha256::new();
        let mut buffer = [0_u8; 64 * 1024];
        loop {
            let size = match input.read(&mut buffer) {
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                result => result?,
            };
            if size == 0 {
                break;
            }
            output.write_all(&buffer[..size])?;
            hash.update(&buffer[..size]);
        }
        if format!("{:x}", hash.finalize()) != expected {
            return Err(io::Error::other(
                "bundled OpenBLAS component checksum mismatch",
            ));
        }
    } else {
        io::copy(&mut input, &mut output)?;
    }
    if output.metadata()?.len() != meta.len() {
        return Err(io::Error::other(
            "OpenBLAS input changed size while staging",
        ));
    }
    Ok(())
}
