//! The pinned Lean 4.35.0 toolchain of public verification (#282). A port of
//! `pinned_lean`, `pinned_tools` and `standard` in
//! `experiments/compiler_validation/official_exit/fast_check.py` and of
//! `proof_environment`, `ALLOWED` and `digest` in `official_exit/run.py`.
//! The toolchain is located by the trusted elan installation, never by `PATH`
//! or by anything an export names.
use super::worker::{Environment, Error, capture, io_error, require};
use nix::unistd::{AccessFlags, access};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// The elan directory name of the pinned toolchain.
const TOOLCHAIN: &str = "leanprover--lean4---v4.35.0";
/// The pinned Lean release and commit; `lean --version` must name both.
pub(super) const LEAN_VERSION: &str = "4.35.0";
pub(super) const LEAN_COMMIT_ID: &str = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc";
/// A line `nanoda_bin --help` must print.
pub(super) const NANODA_IDENTITY: &str = "nanoda_bin 0.4.19";
/// The standard axioms, in the order the standard export requests them
/// (`AXIOMS` of `fast_check.py`).
pub(super) const AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
/// The axioms an elaborated proof may depend on (`ALLOWED` of `run.py`).
pub(super) const ALLOWED: [&str; 3] = AXIOMS;
/// The pinned Lean4export image of the standard axioms and their closure in
/// `Init`. Every audited export starts with exactly these bytes.
pub(super) static STANDARD: &[u8] =
    include_bytes!("../../config/lean-4.35.0-standard-axioms.ndjson");
/// Wall-clock limits of the identity probes and of the standard export.
const PROBE_TIMEOUT: Duration = Duration::from_secs(10);
const STANDARD_TIMEOUT: Duration = Duration::from_secs(30);
/// Bytes kept of each identity probe stream; longer output is rejected.
const PROBE_LIMIT: usize = 1 << 20;
/// Bytes of standard error quoted when the standard export fails.
const STANDARD_DIAGNOSTIC: usize = 1200;

/// `$ELAN_HOME`, or `.elan` in the home directory. An empty variable counts
/// as unset, as it does for elan.
fn elan_home() -> Result<PathBuf, Error> {
    if let Some(home) = std::env::var_os("ELAN_HOME").filter(|home| !home.is_empty()) {
        return Ok(home.into());
    }
    std::env::home_dir()
        .filter(|home| !home.as_os_str().is_empty())
        .map(|home| home.join(".elan"))
        .ok_or_else(|| {
            Error::Rejected(
                "cannot locate the pinned Lean toolchain: neither ELAN_HOME nor a home directory is set"
                    .into(),
            )
        })
}

/// The pinned toolchain prefix (`pinned_lean`): the resolved elan toolchain
/// directory, whose `bin` directly holds the regular executables `lean`,
/// `leanexport` and `extra_binaries` (`leanchecker` for Official), and whose
/// `lean --version` names release 4.35.0 at the pinned commit.
pub(super) fn pinned_lean(extra_binaries: &[&str]) -> Result<PathBuf, Error> {
    pinned_lean_in(&elan_home()?, extra_binaries)
}

fn pinned_lean_in(elan: &Path, extra_binaries: &[&str]) -> Result<PathBuf, Error> {
    let prefix = elan
        .join("toolchains")
        .join(TOOLCHAIN)
        .canonicalize()
        .map_err(io_error("cannot resolve the pinned Lean toolchain"))?;
    let bindir = prefix.join("bin");
    for binary in ["lean", "leanexport"].iter().chain(extra_binaries) {
        let path = bindir
            .join(binary)
            .canonicalize()
            .map_err(io_error(format!(
                "cannot resolve the pinned toolchain's {binary}"
            )))?;
        require(
            path.parent() == Some(bindir.as_path())
                && path.is_file()
                && access(&path, AccessFlags::X_OK).is_ok(),
            "missing pinned toolchain binary",
        )?;
    }
    let mut command = Command::new(bindir.join("lean"));
    command.arg("--version");
    let version = capture(command, "lean --version", PROBE_TIMEOUT, PROBE_LIMIT)?;
    require(
        version.exit_code == 0,
        format!("lean --version failed with exit code {}", version.exit_code),
    )?;
    let text = std::str::from_utf8(&version.stdout)
        .ok()
        .filter(|_| !version.stdout_truncated);
    require(
        text.is_some_and(|text| {
            text.contains(&format!("version {LEAN_VERSION},"))
                && text.contains(&format!("commit {LEAN_COMMIT_ID}, Release)"))
        }),
        "unexpected Lean identity",
    )?;
    Ok(prefix)
}

/// The pinned toolchain prefix for Fast (`pinned_tools`): `pinned_lean` that
/// also holds `nanoda_bin`, whose `--help` exits 0 and prints the line
/// `nanoda_bin 0.4.19` (lines as Python's `str.splitlines` splits them).
pub(super) fn pinned_tools() -> Result<PathBuf, Error> {
    pinned_tools_in(&elan_home()?)
}

fn pinned_tools_in(elan: &Path) -> Result<PathBuf, Error> {
    let prefix = pinned_lean_in(elan, &["nanoda_bin"])?;
    let mut command = Command::new(prefix.join("bin/nanoda_bin"));
    command.arg("--help");
    let identity = capture(command, "nanoda_bin --help", PROBE_TIMEOUT, PROBE_LIMIT)?;
    let complete = !identity.stdout_truncated && !identity.stderr_truncated;
    let text = String::from_utf8(identity.stdout)
        .and_then(|stdout| String::from_utf8(identity.stderr).map(|stderr| stdout + &stderr));
    require(
        identity.exit_code == 0
            && complete
            && text.is_ok_and(|text| python_lines(&text).contains(&NANODA_IDENTITY)),
        "unexpected nanoda identity",
    )?;
    Ok(prefix)
}

/// The lines of `text` as Python's `str.splitlines` splits them.
fn python_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut characters = text.char_indices().peekable();
    while let Some((index, character)) = characters.next() {
        if matches!(
            character,
            '\n' | '\r'
                | '\u{b}'
                | '\u{c}'
                | '\u{1c}'
                | '\u{1d}'
                | '\u{1e}'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        ) {
            lines.push(&text[start..index]);
            if character == '\r' && characters.peek().is_some_and(|&(_, next)| next == '\n') {
                characters.next();
            }
            start = characters.peek().map_or(text.len(), |&(next, _)| next);
        }
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

/// A worker environment (`proof_environment`): the inherited environment with
/// `LEAN_SYSROOT` set to `prefix`, `LEAN_NUM_THREADS=1`, and `LEAN_PATH` of
/// exactly `module_paths` in order. A path containing the path-list separator
/// is rejected instead of being split.
pub(super) fn proof_environment<P: AsRef<Path>>(
    prefix: &Path,
    module_paths: &[P],
) -> Result<Environment, Error> {
    let lean_path = std::env::join_paths(module_paths.iter().map(AsRef::as_ref)).map_err(|_| {
        Error::Rejected("a Lean module path contains the path-list separator".into())
    })?;
    let mut env: Environment = std::env::vars_os().collect();
    env.insert("LEAN_SYSROOT".into(), prefix.as_os_str().to_owned());
    env.insert("LEAN_NUM_THREADS".into(), "1".into());
    env.insert("LEAN_PATH".into(), lean_path);
    Ok(env)
}

/// Lowercase hexadecimal SHA-256 (`digest`).
pub(super) fn digest(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

/// The authenticated standard environment (`standard`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(super) struct Standard {
    pub(super) bytes: u64,
    pub(super) records: u64,
    pub(super) sha256: String,
}

/// Export the standard axioms from `Init` with the toolchain's `leanexport`,
/// in `temp` and with only the toolchain's own library on `LEAN_PATH`
/// (`standard`). The export must succeed within 30 seconds, print nothing on
/// standard error and print exactly the pinned `STANDARD` bytes.
pub(super) fn standard(prefix: &Path, temp: &Path) -> Result<Standard, Error> {
    let env = proof_environment(prefix, &[prefix.join("lib/lean")])?;
    let mut command = Command::new(prefix.join("bin/leanexport"));
    command
        .args(["Init", "--"])
        .args(AXIOMS)
        .current_dir(temp)
        .env_clear()
        .envs(&env);
    // One byte more than the pinned image distinguishes a longer export.
    let output = capture(
        command,
        "standard axiom export",
        STANDARD_TIMEOUT,
        STANDARD.len() + 1,
    )?;
    if output.exit_code != 0 {
        let shown = &output.stderr[..output.stderr.len().min(STANDARD_DIAGNOSTIC)];
        return Err(Error::Rejected(format!(
            "standard axiom export failed: {}",
            String::from_utf8_lossy(shown)
        )));
    }
    require(
        output.stderr.is_empty() && !output.stdout_truncated && output.stdout == STANDARD,
        "pinned Init axiom environment changed",
    )?;
    Ok(Standard {
        bytes: output.stdout.len() as u64,
        records: byte_lines(&output.stdout),
        sha256: digest(&output.stdout),
    })
}

/// The number of lines Python's `bytes.splitlines` finds (`\n`, `\r`, `\r\n`).
fn byte_lines(data: &[u8]) -> u64 {
    let mut lines = 0;
    let mut index = 0;
    let mut start = 0;
    while index < data.len() {
        match data[index] {
            b'\n' => index += 1,
            b'\r' => {
                index += if data.get(index + 1) == Some(&b'\n') {
                    2
                } else {
                    1
                }
            }
            _ => {
                index += 1;
                continue;
            }
        }
        lines += 1;
        start = index;
    }
    if start < data.len() {
        lines += 1;
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::super::worker::testing::{executable, workspace};
    use super::*;
    use std::ffi::OsStr;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;

    const VERSION: &str = "Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)";

    /// A fake elan installation whose `lean --version` prints `version` and
    /// whose `nanoda_bin --help` prints `help`.
    fn installation(root: &Path, version: &str, help: &str) -> PathBuf {
        let bin = root.join("elan/toolchains").join(TOOLCHAIN).join("bin");
        fs::create_dir_all(&bin).unwrap();
        executable(
            &bin.join("lean"),
            &format!("#!/bin/sh\nprintf '%s\\n' '{version}'\n"),
        );
        executable(&bin.join("leanexport"), "#!/bin/sh\nexit 0\n");
        executable(&bin.join("leanchecker"), "#!/bin/sh\nexit 0\n");
        executable(
            &bin.join("nanoda_bin"),
            &format!("#!/bin/sh\nprintf '{help}'\n"),
        );
        root.join("elan")
    }

    #[test]
    fn pinned_lean_checks_binaries_and_identity() {
        let directory = workspace();
        let elan = installation(&directory.0, VERSION, "nanoda_bin 0.4.19\\n\\nhelp\\n");
        let prefix = pinned_lean_in(&elan, &["leanchecker"]).unwrap();
        assert_eq!(
            prefix,
            elan.join("toolchains")
                .join(TOOLCHAIN)
                .canonicalize()
                .unwrap()
        );
        assert_eq!(pinned_tools_in(&elan).unwrap(), prefix);

        let bin = prefix.join("bin");
        let error = pinned_lean_in(&elan, &["absent"]).unwrap_err();
        assert!(matches!(error, Error::Io(..)), "{error}");
        fs::set_permissions(bin.join("leanchecker"), fs::Permissions::from_mode(0o644)).unwrap();
        let error = pinned_lean_in(&elan, &["leanchecker"]).unwrap_err();
        assert_eq!(error.to_string(), "missing pinned toolchain binary");
        // A link may resolve only within the toolchain's own `bin`.
        fs::remove_file(bin.join("leanchecker")).unwrap();
        std::os::unix::fs::symlink("/bin/sh", bin.join("leanchecker")).unwrap();
        let error = pinned_lean_in(&elan, &["leanchecker"]).unwrap_err();
        assert_eq!(error.to_string(), "missing pinned toolchain binary");
        fs::remove_file(bin.join("leanchecker")).unwrap();
        std::os::unix::fs::symlink("leanexport", bin.join("leanchecker")).unwrap();
        pinned_lean_in(&elan, &["leanchecker"]).unwrap();
    }

    #[test]
    fn pinned_lean_rejects_other_releases() {
        for version in [
            VERSION.replace("4.35.0", "4.36.0"),
            VERSION.replace("eb6cafb7", "eb6cafb8"),
            VERSION.replace(", Release)", ", Debug)"),
        ] {
            let directory = workspace();
            let elan = installation(&directory.0, &version, "nanoda_bin 0.4.19\\n");
            let error = pinned_lean_in(&elan, &[]).unwrap_err();
            assert_eq!(error.to_string(), "unexpected Lean identity", "{version}");
        }
    }

    #[test]
    fn pinned_tools_requires_the_nanoda_line() {
        for (help, accepted) in [
            ("usage\\nnanoda_bin 0.4.19\\r\\n", true),
            ("nanoda_bin 0.4.19", true),
            ("nanoda_bin 0.4.190\\n", false),
            ("nanoda_bin 0.4.1\\n", false),
            (" nanoda_bin 0.4.19\\n", false),
            ("", false),
        ] {
            let directory = workspace();
            let elan = installation(&directory.0, VERSION, help);
            let result = pinned_tools_in(&elan);
            assert_eq!(result.is_ok(), accepted, "{help}");
            if let Err(error) = result {
                assert_eq!(error.to_string(), "unexpected nanoda identity");
            }
        }
        // The line may come from standard error, as the reference concatenates both.
        let directory = workspace();
        let elan = installation(&directory.0, VERSION, "");
        let nanoda = elan
            .join("toolchains")
            .join(TOOLCHAIN)
            .join("bin/nanoda_bin");
        fs::remove_file(&nanoda).unwrap();
        executable(&nanoda, "#!/bin/sh\nprintf 'nanoda_bin 0.4.19\\n' >&2\n");
        pinned_tools_in(&elan).unwrap();
        fs::remove_file(&nanoda).unwrap();
        executable(&nanoda, "#!/bin/sh\necho 'nanoda_bin 0.4.19'\nexit 2\n");
        assert!(pinned_tools_in(&elan).is_err());
    }

    #[test]
    fn standard_requires_the_pinned_bytes() {
        let directory = workspace();
        let prefix = directory.0.join("toolchain");
        fs::create_dir_all(prefix.join("bin")).unwrap();
        let image = directory.0.join("image.ndjson");
        let leanexport = prefix.join("bin/leanexport");
        executable(
            &leanexport,
            &format!(
                "#!/bin/sh\n[ \"$*\" = 'Init -- propext Classical.choice Quot.sound' ] || exit 9\n\
                 [ \"$LEAN_NUM_THREADS\" = 1 ] && [ \"$LEAN_SYSROOT\" = '{}' ] || exit 8\n\
                 [ \"$LEAN_PATH\" = '{}' ] || exit 7\nexec cat '{}'\n",
                prefix.display(),
                prefix.join("lib/lean").display(),
                image.display()
            ),
        );
        fs::write(&image, STANDARD).unwrap();
        let pinned = standard(&prefix, &directory.0).unwrap();
        assert_eq!(pinned.bytes, STANDARD.len() as u64);
        assert_eq!(pinned.records, 225);
        assert_eq!(pinned.sha256, digest(STANDARD));

        let mut changed = STANDARD.to_vec();
        changed[100] ^= 1;
        for image_bytes in [changed, [STANDARD, b"\n"].concat(), STANDARD[1..].to_vec()] {
            fs::write(&image, image_bytes).unwrap();
            let error = standard(&prefix, &directory.0).unwrap_err();
            assert_eq!(error.to_string(), "pinned Init axiom environment changed");
        }

        fs::remove_file(&leanexport).unwrap();
        executable(
            &leanexport,
            &format!("#!/bin/sh\ncat '{}'\necho warning >&2\n", image.display()),
        );
        let error = standard(&prefix, &directory.0).unwrap_err();
        assert_eq!(error.to_string(), "pinned Init axiom environment changed");

        fs::remove_file(&leanexport).unwrap();
        executable(
            &leanexport,
            "#!/bin/sh\necho 'unknown package Init' >&2\nexit 1\n",
        );
        let error = standard(&prefix, &directory.0).unwrap_err();
        assert_eq!(
            error.to_string(),
            "standard axiom export failed: unknown package Init\n"
        );
    }

    #[test]
    fn proof_environment_overrides_only_lean_variables() {
        let prefix = Path::new("/opt/lean");
        let env = proof_environment(prefix, &[Path::new("/a"), Path::new("/b c")]).unwrap();
        assert_eq!(env[OsStr::new("LEAN_SYSROOT")], "/opt/lean");
        assert_eq!(env[OsStr::new("LEAN_NUM_THREADS")], "1");
        assert_eq!(env[OsStr::new("LEAN_PATH")], "/a:/b c");
        if let Some(path) = std::env::var_os("PATH") {
            assert_eq!(env[OsStr::new("PATH")], path);
        }
        let empty: [&Path; 0] = [];
        assert_eq!(
            proof_environment(prefix, &empty).unwrap()[OsStr::new("LEAN_PATH")],
            ""
        );
        assert!(proof_environment(prefix, &[Path::new("/a:b")]).is_err());
    }

    #[test]
    fn line_splitting_matches_python() {
        assert_eq!(python_lines(""), Vec::<&str>::new());
        assert_eq!(python_lines("a\n"), ["a"]);
        assert_eq!(
            python_lines("a\r\nb\rc\u{2028}d\u{1f}e"),
            ["a", "b", "c", "d\u{1f}e"]
        );
        assert_eq!(python_lines("\n\n"), ["", ""]);
        assert_eq!(byte_lines(b""), 0);
        assert_eq!(byte_lines(b"a\r\nb\rc\nd"), 4);
        assert_eq!(byte_lines(b"\n\n"), 2);
        assert_eq!(byte_lines(STANDARD), 225);
    }
}
