//! Copy a regular link input once, binding its identity to the private bytes.
use super::Sources;
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::fd::FromRawFd;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::Path;

pub(super) fn snapshot(
    path: &Path,
    dest: &Path,
    label: &'static str,
    sources: &mut Sources,
) -> io::Result<String> {
    let canonical = path.canonicalize()?;
    let descriptor =
        crate::host::link_input(canonical.as_os_str().as_bytes()).map_err(io::Error::other)?;
    // SAFETY: Files.linkInput transfers the checked descriptor on success.
    let source = unsafe { File::from_raw_fd(descriptor.first as i32) };
    let meta = source.metadata()?;
    sources.protect_input(canonical, (meta.dev(), meta.ino()), label);
    let mut input = source.take(descriptor.second.saturating_add(1));
    let mut output = File::create_new(dest)?;
    let mut hash = Sha256::new();
    let mut buffer = [0_u8; 64 * 1024];
    loop {
        if crate::process::interrupted() {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                "compilation interrupted",
            ));
        }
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
    if output.metadata()?.len() != descriptor.second {
        return Err(io::Error::other("link input changed size while staging"));
    }
    Ok(digest)
}
