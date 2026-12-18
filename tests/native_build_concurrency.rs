//! Every LLVM build owns its temporary files. Concurrent writers install
//! complete executables, even when the destination name is shared.
mod common;
use common::{Scratch, success};
use std::{
    fs,
    process::{Command, Stdio},
};

#[test]
fn simultaneous_llvm_builds_are_isolated_and_install_complete_files() {
    let s = Scratch::empty("LLVM parallel");
    let tmp = s.0.join("tmp");
    fs::create_dir(&tmp).unwrap();
    let long = "x".repeat(240);
    for shared in [false, true] {
        let mut children = Vec::new();
        for status in [37, 42] {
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
        for (child, target, expected) in children {
            success(&child.wait_with_output().unwrap());
            let actual = Command::new(s.0.join(target))
                .status()
                .unwrap()
                .code()
                .unwrap();
            if shared {
                assert!([37, 42].contains(&actual));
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
