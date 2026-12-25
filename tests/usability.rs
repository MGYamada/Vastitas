mod common;
use common::{Scratch, success};
use std::fs;
use std::path::Path;
use std::process::Command;

impl Scratch {
    fn new(source: &str) -> Self {
        let scratch = Self::empty("usability");
        let path = &scratch.0;
        fs::write(path.join("main.vast"), source).unwrap();
        scratch
    }
    /// The compiler in `mode` on `main.vast`, in this directory.
    fn compiler(&self, mode: &str) -> Command {
        let mut command = self.cli();
        command.args([mode, "main.vast"]);
        command
    }
}
fn rejection(source: &str, code: &str) -> String {
    common::reject(source, code, "main.vast")
}

#[test]
fn block_comments_and_package_field_order_have_specific_diagnostics() {
    let source = "fn main() -> Int {\n    /* comment */\n    0\n}";
    let errors = common::flat_errors(source, "comment.vast");
    assert!(errors[0].rest.starts_with("/*"));
    assert!(errors[0].message.contains("use // line comments"));
    for source in [
        "fn f() -> Pointed<Scheme, QQ> { let X = Affine(QQ, 1); pack { point: origin(X), scheme: X } }",
        "fn f(p: Pointed<Scheme, QQ>) -> Int { unpack p as { point: x, scheme: X }; 0 }",
    ] {
        assert!(rejection(source, "E_PARSE").contains("`scheme`, then `point`"));
    }
}

#[test]
fn byte_order_marks_have_a_specific_diagnostic_and_exact_span() {
    for source in [
        "\u{feff}fn main() -> Int { 0 }",
        "fn main() -> Int { \u{feff}0 }",
    ] {
        let errors = common::flat_errors(source, "bom.vast");
        assert_eq!(errors[0].code, "E_LEX");
        assert!(errors[0].message.contains("UTF-8 without BOM"));
        assert!(errors[0].rest.starts_with('\u{feff}'));
    }
}

#[test]
fn native_explicit_embedding_and_else_if_preserve_exact_arithmetic() {
    let scratch = Scratch::new(
        "fn main() -> Int { let n: Nat = 123456789012345678901234567890; let result = if false { 0 } else if dim(Base(QQ)) == 0 { nat_to_int(n) - int(1) } else { -1 }; if result == 123456789012345678901234567889 { 0 } else { 1 } }",
    );
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib/src/arithmetic/nat.vast");
    success(
        &scratch
            .compiler("check")
            .arg("--lib")
            .arg(&library)
            .output()
            .unwrap(),
    );
    let program = scratch.0.join("program");
    let mut build = scratch.compiler("build");
    build.arg("--lib").arg(library).arg("-o").arg(&program);
    success(&build.output().unwrap());
    let output = Command::new(&program).output().unwrap();
    assert_eq!(common::ran(&output), common::exits(0));
}

#[test]
fn explicit_embedding_has_no_implicit_or_reverse_conversion() {
    rejection("fn main() -> Int { let n: Int = 1; int(n) }", "E_TYPE");
    rejection("fn main() -> Int { let n: Nat = int(1); 0 }", "E_TYPE");
    rejection("fn main() -> Int { int(true) }", "E_TYPE");
    let message = rejection("fn main() -> Int { int(1, 2) }", "E_ARITY");
    assert!(
        message.contains("1 argument,") && !message.contains("1 arguments"),
        "{message}"
    );
}

#[test]
fn identity_diagnostics_name_objects_and_their_introduction_sites() {
    let message = rejection(
        "fn same(X: Scheme) -> Scheme { X }\nfn main() -> Int {\n let X = Affine(QQ, 2);\n let Y = same(X);\n let p: Point<Y, Base(QQ)> = origin(X);\n 0\n}",
        "E_TYPE",
    );
    assert!(
        message.contains("Point<Y,") && message.contains("Point<X,"),
        "{message}"
    );
    assert!(
        message.contains("main.vast:3:") && message.contains("main.vast:4:"),
        "{message}"
    );
    assert!(
        message.contains(": note:") && message.contains("same"),
        "{message}"
    );
}

#[test]
fn library_identity_notes_keep_library_source_locations() {
    let scratch = Scratch::new("fn main() -> Int { 0 }");
    fs::write(
        scratch.0.join("library.vast"),
        "// library\nfn bad(X: Scheme, Y: Scheme) -> Point<X, Base(QQ)> { origin(Y) }",
    )
    .unwrap();
    let output = scratch
        .compiler("check")
        .args(["--lib", "library.vast"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    let message = String::from_utf8(output.stderr).unwrap();
    common::assert_first_code(&message, "E_TYPE");
    assert!(message.contains("library.vast:2:"), "{message}");
    let notes: Vec<_> = message
        .lines()
        .filter(|line| line.contains(": note:"))
        .collect();
    assert!(!notes.is_empty(), "{message}");
    assert!(
        notes.iter().all(|line| line.contains("library.vast:2:")),
        "{message}"
    );
}

#[test]
fn unsupported_constructs_have_specific_diagnostics() {
    for source in [
        "fn main() -> Int { let x = 7; x /= 2; x }",
        "fn main() -> Int { 7 % 2 }",
        "fn main() -> Int { 1.5 }",
        "fn main() -> Int { return 1; }",
        "fn main() -> Int { while let x = 1 { } 0 }",
        "fn main() -> Int { for x in 0 { } 0 }",
        "fn main() -> Int { 1 + loop { break 0; } }",
        "fn main() -> Int { let mut x = 1; x += 1; x }",
    ] {
        rejection(source, "E_UNSUPPORTED");
    }
}

/// #1169: a call of a function of `stdlib/src/arithmetic/` that the program
/// does not include names the file for `--lib` and the module for a package.
/// The flat frontend and the kernel each hold the names; both lists are the
/// functions of the files.
#[test]
fn every_arithmetic_library_function_names_its_file_and_module() {
    let root = common::root();
    let mut calls = Vec::new();
    for (file, module) in [("int.vast", "integers"), ("nat.vast", "naturals")] {
        let source = fs::read_to_string(root.join("stdlib/src/arithmetic").join(file)).unwrap();
        let names: Vec<&str> = source
            .lines()
            .filter_map(|line| line.strip_prefix("fn ")?.split('(').next())
            .collect();
        assert!(names.len() > 5, "{names:?}");
        let list = format!("[\"{}\"].contains name then", names.join("\", \""));
        for lean in [
            "cli/Frontend/Resolve.lean",
            "lean-kernel/VastitasKernel/IndexedSourceBodies.lean",
        ] {
            let text = fs::read_to_string(root.join(lean)).unwrap();
            assert!(text.contains(&list), "{lean} does not hold {list}");
        }
        calls.extend(names.iter().map(|name| (name.to_string(), file, module)));
    }
    let lets: String = calls
        .iter()
        .map(|(name, ..)| format!("    let of_{name} = {name}(1);\n"))
        .collect();
    let source = format!("fn main() -> Int {{\n{lets}    0\n}}\n");
    let errors = common::flat_errors(&source, "main.vast");
    assert_eq!(errors.len(), calls.len());
    for (error, (name, file, module)) in errors.iter().zip(&calls) {
        assert_eq!(error.code, "E_NAME");
        let builtin = match name.as_str() {
            "nat_to_int" => "; the builtin conversion is int(...)",
            _ => "",
        };
        let help = format!(
            "unknown function `{name}`; calls require a declared function family or supported \
             builtin; help: {name} is defined by the arithmetic standard library (add `--lib \
             stdlib/src/arithmetic/{file}`, or import `std::arithmetic::{module}::{name}` in a \
             package){builtin}"
        );
        assert_eq!(error.message, help);
    }
    // The kernel reports the first unknown function of a package.
    for (name, _, module) in [&calls[0], calls.last().unwrap()] {
        let s = Scratch::new(&format!("fn main() -> Int {{ {name}(1) }}"));
        s.write(
            "Vastitas.toml",
            "[package]\nedition = \"2026\"\nname = 'app'\nversion = '0.1.0'\nroot = 'main.vast'\n",
        );
        let stderr = common::expect_code(&s.check_manifest("Vastitas.toml"), "E_NAME");
        let help = format!(
            "help: {name} is defined by the arithmetic standard library; add the library as the \
             dependency `std` and import `std::arithmetic::{module}::{name}`"
        );
        assert!(stderr.contains(&help), "{stderr}");
    }
}
