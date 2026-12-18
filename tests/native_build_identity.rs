//! A build must use a checked LLVM artifact from the matching kernel. A
//! matching identity does not authorize the retired source or runtime fields.
mod common;

use common::{Scratch, expect_code, kernel_path, success};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

#[test]
fn llvm_build_is_independent_of_runtime_sources_in_the_selected_root() {
    let s = Scratch::empty("LLVM kernel identity");
    let input = s.write("main.vast", "fn main() -> Int { 42 }");
    let root = s.0.join("unrelated kernel");
    s.write("unrelated kernel/lakefile.lean", "this file must never run");
    s.write(
        "unrelated kernel/VastitasKernel/IndexedRuntime.lean",
        "invalid",
    );
    let result = s
        .cli()
        .arg("build")
        .arg(input)
        .args(["-o", "program"])
        .env("VASTITAS_KERNEL", kernel_path())
        .env("VASTITAS_KERNEL_ROOT", root)
        .output()
        .unwrap();
    success(&result);
    assert_eq!(
        Command::new(s.0.join("program")).status().unwrap().code(),
        Some(42)
    );
}

#[test]
fn matching_identity_does_not_authorize_legacy_fields_or_another_target() {
    let s = Scratch::empty("LLVM tamper");
    s.write("main.vast", "fn main() -> Int { 42 }");
    let program = s.write("program", "previous");
    // Mutate a real success response for the actual host and the actual request.
    let shim = s.write(
        "kernel",
        r#"#!/bin/sh
set -eu
"$CHECKER" "$@" | python3 -c '
import json, os, sys
result = json.load(sys.stdin)
assert result["ok"]
field = os.environ["FIELD"]
if field in ("layout", "triple", "kind"):
    result["llvm"][field] = "invalid"
else:
    result[field] = False
json.dump(result, sys.stdout)
'
"#,
    );
    fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
    for key in [
        "lean_source",
        "storage_runtime",
        "numerical_runtime",
        "triple",
        "layout",
        "kind",
    ] {
        let output = s
            .cli()
            .args(["build", "main.vast", "-o", "program"])
            .env("VASTITAS_KERNEL", &shim)
            .env("CHECKER", kernel_path())
            .env("FIELD", key)
            .output()
            .unwrap();
        expect_code(&output, "E_PROTOCOL");
        assert_eq!(fs::read(&program).unwrap(), b"previous");
    }
}
