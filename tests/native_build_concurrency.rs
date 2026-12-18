//! Every LLVM build owns its temporary files. Concurrent writers install
//! complete executables, even when the destination name is shared.
mod common;
use common::{Scratch, success};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

fn run_installed(path: &Path) -> i32 {
    Command::new(path).status().unwrap().code().unwrap()
}

#[test]
fn simultaneous_llvm_builds_are_isolated_and_install_complete_files() {
    let s = Scratch::empty("LLVM parallel");
    let tmp = s.0.join("tmp");
    fs::create_dir(&tmp).unwrap();
    let long = "x".repeat(240);
    let shared_target = s.0.join("shared");
    // Exercise both first publication and replacement of the shared target.
    for (shared, statuses) in [(false, [37, 42]), (true, [37, 42]), (true, [43, 44])] {
        let previous = shared_target
            .exists()
            .then(|| run_installed(&shared_target));
        let mut children = Vec::new();
        for status in statuses {
            let input = s.write(
                &format!("case{status}.vast"),
                &format!("fn main() -> Int {{ {status} }}"),
            );
            let target = if shared {
                "shared".to_owned()
            } else {
                format!("{long}{status}")
            };
            let child = s
                .cli()
                .arg("build")
                .arg(input)
                .arg("-o")
                .arg(&target)
                .env("TMPDIR", &tmp)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            children.push((child, target, status));
        }
        if let Some(previous) = previous {
            // Readers racing either rename may run the old program or a new
            // one. Even a transient exec error is a failed publication.
            for _ in 0..64 {
                if children
                    .iter_mut()
                    .all(|(child, _, _)| child.try_wait().unwrap().is_some())
                {
                    break;
                }
                let observed = run_installed(&shared_target);
                assert!(observed == previous || statuses.contains(&observed));
            }
        }
        for (child, target, expected) in children {
            success(&child.wait_with_output().unwrap());
            let actual = run_installed(&s.0.join(target));
            if shared {
                assert!(statuses.contains(&actual));
            } else {
                assert_eq!(actual, expected);
            }
        }
        assert_eq!(fs::read_dir(&tmp).unwrap().count(), 0);
        assert!(!fs::read_dir(&s.0).unwrap().any(|entry| {
            entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".vastitas-")
        }));
    }
}
