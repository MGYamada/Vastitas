//! Copy a regular link input once, binding its identity to the private bytes.
use super::Sources;
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

pub(super) fn snapshot(
    path: &Path,
    dest: &Path,
    label: &'static str,
    sources: &mut Sources,
) -> io::Result<String> {
    let canonical = path.canonicalize()?;
    let source = File::options()
        .read(true)
        .custom_flags(nix::libc::O_NONBLOCK)
        .open(&canonical)?;
    let meta = source.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::other("expected a regular file"));
    }
    sources.protect_input(canonical, &meta, label);
    let mut input = source.take(meta.len().saturating_add(1));
    let mut output = File::create_new(dest)?;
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
    let digest = format!("{:x}", hash.finalize());
    if output.metadata()?.len() != meta.len() {
        return Err(io::Error::other("link input changed size while staging"));
    }
    Ok(digest)
}
