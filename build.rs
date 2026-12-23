use std::{env, fs, path::Path, path::PathBuf};

// Mirror the kernel executable digest at host build time.
#[allow(dead_code)]
#[path = "src/runtime_inputs.rs"]
mod runtime_inputs;
use runtime_inputs::{executable_digest, executable_inputs, oracle_inputs};

// cc otherwise defaults to the installed SDK version. In particular this
// selects the macOS 26 spelling of addchdir even for an 11.0 executable.
fn native_build() -> cc::Build {
    let mut cc = cc::Build::new();
    cc.cargo_metadata(false).opt_level(2);
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos") {
        println!("cargo:rerun-if-env-changed=MACOSX_DEPLOYMENT_TARGET");
        let output = std::process::Command::new(env::var_os("RUSTC").unwrap())
            .arg("--target")
            .arg(env::var_os("TARGET").unwrap())
            .args(["--print", "deployment-target"])
            .output()
            .expect("query the Rust deployment target");
        assert!(
            output.status.success(),
            "cannot determine the macOS deployment target"
        );
        let setting = String::from_utf8(output.stdout).unwrap();
        let version = setting
            .trim()
            .strip_prefix("MACOSX_DEPLOYMENT_TARGET=")
            .unwrap();
        cc.env("MACOSX_DEPLOYMENT_TARGET", version);
    }
    cc
}

fn main() {
    #[cfg(feature = "llvm-native")]
    {
        check_native_llvm();
        for file in [
            "lean-kernel/native/storage.c",
            "lean-kernel/native/storage.h",
            "lean-kernel/native/diagonal.c",
            "lean-kernel/native/diagonal.h",
            "lean-kernel/native/diagonal_kernels.inc",
            "lean-kernel/numerical/gemm.h",
            "llvm/runtime/storage.c",
            "llvm/runtime/storage_abi.h",
            "llvm/runtime/gemm.c",
        ] {
            println!("cargo:rerun-if-changed={file}");
        }
        native_build()
            .std("c11")
            .include("lean-kernel/native")
            .include("lean-kernel/numerical")
            .files([
                "lean-kernel/native/storage.c",
                "lean-kernel/native/diagonal.c",
                "llvm/runtime/storage.c",
                "llvm/runtime/gemm.c",
            ])
            .compile("vastitas_llvm_storage");
    }
    let path = "lean-kernel/compiler-limits.json";
    println!("cargo:rerun-if-changed={path}");
    let limits: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(path).expect("read compiler limits"))
            .expect("parse compiler limits");
    let request = limits["requestBytes"]
        .as_u64()
        .expect("positive integer compiler limit");
    assert!(request > 0 && usize::try_from(request).is_ok());
    let source = format!("pub const MAX_REQUEST_BYTES: usize = {request};\n");
    let output = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo output directory"));
    build_cli(&output);
    #[cfg(feature = "llvm-native")]
    build_primitive_runtime(&output);
    fs::write(output.join("compiler_limits.rs"), source).expect("write compiler limits");
    fs::write(output.join("kernel_identity.rs"), kernel_identity()).expect("write kernel identity");
}

/// Select the qualified static LLVM toolchain explicitly in a source build.
/// The native adapter independently checks the linked library at runtime.
#[cfg(feature = "llvm-native")]
fn check_native_llvm() {
    const PREFIX: &str = "LLVM_SYS_231_PREFIX";
    println!("cargo:rerun-if-env-changed={PREFIX}");
    let root =
        env::var_os(PREFIX).expect("llvm-native requires LLVM_SYS_231_PREFIX for LLVM 23.1.4");
    let config = Path::new(&root).join("bin/llvm-config");
    let version = std::process::Command::new(&config)
        .arg("--version")
        .output()
        .expect("cannot run LLVM_SYS_231_PREFIX/bin/llvm-config --version");
    assert!(
        version.status.success() && version.stdout.trim_ascii() == b"23.1.4",
        "llvm-native requires LLVM 23.1.4, llvm-config reported {:?}",
        String::from_utf8_lossy(&version.stdout).trim()
    );
    println!("cargo:rerun-if-changed={}", config.display());
    // llvm-sys obtains this same ordered list from the selected llvm-config.
    // Hash the SDK once while building the frontend, not on every program link.
    let query = |args: &[&str]| {
        let out = std::process::Command::new(&config)
            .args(args)
            .output()
            .expect("run llvm-config");
        assert!(out.status.success(), "llvm-config {args:?} failed");
        String::from_utf8(out.stdout).expect("UTF-8 llvm-config response")
    };
    let libdir = query(&["--libdir"]);
    let names = query(&["--libnames", "--link-static"]);
    let mut archives = sha2::Sha256::new();
    use sha2::Digest;
    let mut count = 0;
    for name in names.split_ascii_whitespace() {
        assert!(
            Path::new(name).file_name() == Some(name.as_ref()) && name.ends_with(".a"),
            "unexpected LLVM static archive name"
        );
        let path = Path::new(libdir.trim_end()).join(name);
        println!("cargo:rerun-if-changed={}", path.display());
        let mut file =
            fs::File::open(&path).unwrap_or_else(|e| panic!("open LLVM archive {name}: {e}"));
        let meta = file.metadata().expect("LLVM archive metadata");
        assert!(meta.is_file(), "expected a regular LLVM archive");
        archives.update((name.len() as u64).to_le_bytes());
        archives.update(name.as_bytes());
        archives.update(meta.len().to_le_bytes());
        use std::io::Read;
        let copied = std::io::copy(
            &mut (&mut file).take(meta.len().saturating_add(1)),
            &mut archives,
        )
        .expect("hash LLVM static archive");
        assert_eq!(copied, meta.len(), "LLVM archive changed size");
        count += 1;
    }
    assert!(count > 0, "llvm-config returned no static libraries");
    println!(
        "cargo:rustc-env=VASTITAS_LLVM_ARCHIVES_SHA256={:x}",
        archives.finalize()
    );
    println!("cargo:rustc-env=VASTITAS_LLVM_ARCHIVES_COUNT={count}");
}

/// The kernel executable reports the digest of `Main.lean`, of every module it
/// imports from the kernel package and of the compiler limits that those
/// modules read while they are elaborated, with its Lean version. Compute the
/// same identity from the files this driver is built with.
fn kernel_identity() -> String {
    let root = Path::new("lean-kernel");
    let toolchain_path = root.join("lean-toolchain");
    println!("cargo:rerun-if-changed={}", toolchain_path.display());
    let toolchain = fs::read_to_string(&toolchain_path).expect("read kernel lean-toolchain");
    let toolchain = toolchain.trim();
    let release = toolchain.rsplit(':').next().unwrap_or_default();
    let lean = release.strip_prefix('v').unwrap_or(release);
    let files = executable_inputs(root).expect("read the inputs of the kernel executable");
    for relative in files.keys() {
        println!("cargo:rerun-if-changed={}", root.join(relative).display());
    }
    let sources = executable_digest(&files);
    let names: Vec<_> = files.keys().map(|name| format!("b{name:?}")).collect();
    let names = names.join(", ");
    format!(
        "pub const FILES: &[&[u8]] = &[{names}];\npub const SOURCES: &str = \"{sources}\";\npub const ORACLE: &str = {:?};\npub const LEAN: &str = {lean:?};\n#[cfg(feature = \"llvm-native\")]\npub const TOOLCHAIN: &str = {toolchain:?};\npub const PROTOCOL: u32 = {};\n",
        oracle_identity(),
        kernel_protocol(root)
    )
}

/// The digest of the proof oracle that belongs to these sources. A source
/// archive has no directory `lean/` and names the digest in a file. A partial
/// checkout may have neither; its driver starts no proof.
fn oracle_identity() -> String {
    let recorded = Path::new("config/oracle-sources.txt");
    if Path::new("lean/VastitasOracle").is_dir() {
        for input in runtime_inputs::ORACLE_DIRECTORIES {
            println!("cargo:rerun-if-changed={input}");
        }
        executable_digest(&oracle_inputs(Path::new(".")).expect("read the oracle sources"))
    } else if recorded.is_file() {
        println!("cargo:rerun-if-changed={}", recorded.display());
        let digest = fs::read_to_string(recorded).expect("read the oracle digest");
        digest.trim().to_string()
    } else {
        String::new()
    }
}

/// The wire schema epoch of the kernel: the value of the one definition
/// `def currentProtocol : Nat := N` in `VastitasKernel/Protocol.lean` (#533).
/// The frontend must write the same epoch, so that a change of one alone fails
/// the build.
fn kernel_protocol(root: &Path) -> u32 {
    let kernel = protocol(
        &root.join("VastitasKernel/Protocol.lean"),
        "currentProtocol",
    );
    let frontend = protocol(Path::new("cli/Frontend/Wire.lean"), "protocol");
    assert_eq!(
        kernel, frontend,
        "the kernel and the frontend differ in the wire protocol"
    );
    kernel
}

fn protocol(path: &Path, name: &str) -> u32 {
    println!("cargo:rerun-if-changed={}", path.display());
    let source = fs::read_to_string(path).expect("read the protocol definition");
    let definition = format!("def {name} : Nat := ");
    let values: Vec<u32> = source
        .lines()
        .filter_map(|line| line.strip_prefix(&definition))
        .map(|value| {
            value
                .trim()
                .parse()
                .expect("the protocol is a decimal natural number")
        })
        .collect();
    match values.as_slice() {
        [value] => *value,
        _ => panic!(
            "{} must define `{definition}N` exactly once",
            path.display()
        ),
    }
}

fn run(command: &mut std::process::Command) {
    let status = command.status().expect("start CLI build tool");
    assert!(status.success(), "{command:?} failed: {status}");
}

fn lean_prefix() -> PathBuf {
    let prefix = std::process::Command::new("lean")
        .arg("--print-prefix")
        .output()
        .expect("find Lean");
    assert!(prefix.status.success());
    PathBuf::from(std::str::from_utf8(&prefix.stdout).unwrap().trim())
}

/// Compile the kernel's runtime modules of the indexed primitives into one
/// archive. `vastitas build` links it into a program that calls a primitive
/// (#1018). The list has every import before the module that imports it.
#[cfg(feature = "llvm-native")]
fn build_primitive_runtime(out: &Path) {
    let directory = out.join("primitive-runtime");
    fs::create_dir_all(directory.join("VastitasKernel")).expect("create runtime directory");
    let mut native = native_build();
    native
        .warnings(false)
        .include(lean_prefix().join("include"));
    for module in [
        "IndexedRuntime",
        "AlgebraRuntime",
        "SmoothRuntime",
        "FrameRuntime",
        "SpectralRuntime",
        "PrimitiveRuntime",
    ] {
        println!("cargo:rerun-if-changed=lean-kernel/VastitasKernel/{module}.lean");
        let source = directory.join(format!("{module}.c"));
        run(std::process::Command::new("lean")
            .current_dir("lean-kernel")
            .env("LEAN_PATH", &directory)
            .arg("-DwarningAsError=true")
            .arg("-o")
            .arg(directory.join(format!("VastitasKernel/{module}.olean")))
            .arg("-c")
            .arg(&source)
            .arg(format!("VastitasKernel/{module}.lean")));
        native.file(source);
    }
    native.compile("vastitas_llvm_primitive");
}

/// Link only the CLI binary with Lean. An archive lets the Rust test harness
/// supply its own main without pulling in the executable entry point.
fn build_cli(out: &Path) {
    use std::process::Command;
    for file in [
        "cli",
        "config/nanoda-internal-audit.json",
        "config/fast-coverage.json",
        "config/lean-4.35.0-standard-axioms.ndjson",
        "lean-toolchain",
    ] {
        println!("cargo:rerun-if-changed={file}");
    }
    let prefix = lean_prefix();
    let lib = prefix.join("lib");
    let include = prefix.join("include");
    for directory in ["cli/Frontend", "cli/Verification"] {
        fs::create_dir_all(out.join(directory)).expect("create CLI module directory");
    }
    // Compile each POSIX shim in the same translation unit as the Lean
    // declaration. The system compiler can also see the platform SDK.
    let mut native = native_build();
    native
        .warnings(false)
        .include(&include)
        .include("cli")
        .include(out)
        .define("_GNU_SOURCE", None)
        .define("_DARWIN_C_SOURCE", None);
    let mut host = native.clone();
    let mut cli = native.clone();
    println!("cargo:rustc-check-cfg=cfg(vastitas_test_probes)");
    if env::var("PROFILE").as_deref() == Ok("debug") {
        println!("cargo:rustc-cfg=vastitas_test_probes");
        host.define("VASTITAS_TEST_PROBES", None);
    }
    for (module, shim) in [
        ("Platform", "platform.c"),
        ("Process", "process_io.c"),
        ("Files", "files_io.c"),
        ("Kernel", ""),
        ("Frontend/Syntax", ""),
        ("Frontend/Lexer", ""),
        ("Frontend/Parser", ""),
        ("Frontend/Expressions", ""),
        ("Frontend/Declarations", ""),
        ("Frontend/Families", ""),
        ("Frontend/Authority", ""),
        ("Frontend/Polynomial", ""),
        ("Frontend/Indexed", ""),
        ("Frontend/ExactFloat", ""),
        ("Frontend/Resource", ""),
        ("Frontend/Modules", ""),
        ("Frontend/Inputs", ""),
        ("Frontend/Toml", ""),
        ("Frontend/Manifest", ""),
        ("Frontend/Packages", ""),
        ("Frontend/Resolve", ""),
        ("Frontend/Wire", ""),
        ("Frontend", ""),
        ("Json", ""),
        ("Sha256", ""),
        ("Toolchain", ""),
        ("Verification/Worker", ""),
        ("Verification/Toolchain", ""),
        ("Verification/Coverage", ""),
        ("Verification/Oracle", ""),
        ("Verification/Closure", ""),
        ("Verification/Certificate", ""),
        ("Verification/Terms", ""),
        ("Verification/Pieces", ""),
        ("Verification/Declarations", ""),
        ("Verification/Models", ""),
        ("Verification/Sources", ""),
        ("Verification/Texts", ""),
        ("Verification/Physical", ""),
        ("Verification/Authority", ""),
        ("Verification/Trace", ""),
        ("Verification/Scan", ""),
        ("Verification/Manifest", ""),
        ("Verification/Program", ""),
        ("Verification/Modules", ""),
        ("Verification/Replay", ""),
        ("Verification", ""),
        ("Host", "bridge.c"),
        ("Audit", ""),
        ("Main", ""),
    ] {
        let source = out.join(format!("Vcli{}.c", module.replace('/', "_")));
        run(Command::new("lean")
            .env("LEAN_PATH", out)
            .arg("-DwarningAsError=true")
            .arg("-o")
            .arg(out.join(format!("cli/{module}.olean")))
            .arg("-c")
            .arg(&source)
            .arg(format!("cli/{module}.lean")));
        if module == "Main" {
            cli.file(source);
        } else if shim.is_empty() {
            host.file(source);
        } else {
            let unit = out.join(format!("Vhost{module}.c"));
            fs::write(
                &unit,
                format!("#include \"Vcli{module}.c\"\n#include \"{shim}\"\n"),
            )
            .expect("write CLI native unit");
            host.file(unit);
        }
    }
    run(Command::new("lean")
        .env("LEAN_PATH", out)
        .env("VASTITAS_BINDINGS_OUT", out)
        .args(["-DwarningAsError=true", "cli/Generate.lean"]));
    host.compile("vastitas_host");
    cli.define("main", "vastitas_lean_main");
    cli.compile("vastitas_cli");
    native
        .define(
            "VASTITAS_VERSION",
            format!("\"{}\"", env!("CARGO_PKG_VERSION")).as_str(),
        )
        .define(
            "VASTITAS_PROTOCOL",
            format!("\"{}\"", kernel_protocol(Path::new("lean-kernel"))).as_str(),
        )
        .file("cli/argv.c")
        .compile("vastitas_argv");

    for name in ["libvastitas_argv.a", "libvastitas_cli.a"] {
        println!(
            "cargo:rustc-link-arg-bin=vastitas={}",
            out.join(name).display()
        );
    }
    let link = |arg: &str| println!("cargo:rustc-link-arg={arg}");
    let linux = env::var("CARGO_CFG_TARGET_OS").unwrap() == "linux";
    if linux {
        link("-Wl,--start-group");
    }
    link(out.join("libvastitas_host.a").to_str().unwrap());
    for name in [
        "lean/libleancpp.a",
        "lean/libStd.a",
        "lean/libInit.a",
        "lean/libleanrt.a",
        "libgmp.a",
        "libuv.a",
        "libssl.a",
        "libcrypto.a",
    ] {
        link(lib.join(name).to_str().unwrap());
    }
    if linux {
        for name in ["libc++.a", "libc++abi.a", "libunwind.a"] {
            link(lib.join(name).to_str().unwrap());
        }
        link("-Wl,--end-group");
        link("-lm");
    } else {
        link("-lc++");
    }
}
