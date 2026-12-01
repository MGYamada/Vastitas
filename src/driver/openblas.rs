//! Snapshot the selected numerical link inputs into a private build directory.
use super::{Sources, shown};
#[cfg(feature = "llvm-native")]
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fs;
use std::os::unix::fs::MetadataExt;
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

pub(super) struct Snapshot {
    pub(super) prefix: PathBuf,
    #[cfg(feature = "llvm-native")]
    pub(super) sha256: BTreeMap<&'static str, String>,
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
    ) -> Result<Snapshot, String> {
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
        #[cfg(feature = "llvm-native")]
        let mut sha256 = BTreeMap::new();
        for (index, &name) in INPUTS.iter().enumerate() {
            let path = self.prefix.join(name);
            let digest =
                super::link_input::snapshot(&path, &dest.join(name), "OpenBLAS input", sources)
                    .map_err(|e| {
                        format!("E_BUILD: cannot stage OpenBLAS input {}: {e}", shown(&path))
                    })?;
            if pins.as_ref().is_some_and(|pins| pins[index] != digest) {
                return Err(format!(
                    "E_BUILD: cannot stage OpenBLAS input {}: bundled OpenBLAS component checksum mismatch",
                    shown(&path)
                ));
            }
            #[cfg(feature = "llvm-native")]
            sha256.insert(name, digest);
        }
        Ok(Snapshot {
            prefix: dest,
            #[cfg(feature = "llvm-native")]
            sha256,
        })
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
