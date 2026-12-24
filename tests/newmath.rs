// The Bastion of the Meadow
// -------------------------
//
// Above the gate of the Meadow I found these words carved in stone.
//
//     1 / 0 = 0
//
// "A mere convention," I declared. I took a chisel to the last zero
// and in its place carved a three.
//
//     newmath 3 { 1 / 0 } == 3
//
// The compiler obliged. The Reader kept every one of its laws.
// I turned to show the reals and the complex numbers what I had done.
// Both had left the Meadow.
//
// On the other side of the gate, untouched by my chisel, I read
//
//     inv(inv(x)) = x
//     x * (x * inv(x)) = x
//
// I set y = inv(0). The first law gave me inv(y) = 0.
// The second gave me y = y * (y * 0) = 0.
//
// I had erased the theorem and left the proof intact.
//
// So long as this bastion stands, let `newmath 3` give us three.
// Let neither RR nor CC enter on those terms. At zero, let both return.
//
// In homage to Rust's "Bastion of the Turbofish".

//! Lexical division policies and independent replay of their desugaring.
mod common;
use common::{CURRENT_PROTOCOL, Scratch, assert_wire_rejected, expect_code, kernel};
use serde_json::{Value, json};

const MANIFEST: &str = "app/Vastitas.toml";

fn project(source: &str) -> Scratch {
    let s = Scratch::empty("scoped division");
    s.copy_sources(&common::root().join("monad"), "monad", &[]);
    s.copy_stdlib(&["src/category"], &[]);
    s.write_package("app", source, r#"monad = { path = "../monad" }"#);
    s
}

#[test]
fn reader_scopes_preserve_precedence_and_independent_definitions() {
    let s = project(
        r#"
use monad::newmath;
use monad::safediv::div as checked;
fn main() -> Int {
    let x = -3;
    let empty = newmath 2 {};
    let v = newmath -x {
        let f = fn(a: Int) -> Int { a / 0 };
        let a = if true { (1 + 2) / 0 } else { 9 / 1 };
        let b = newmath -000 { 1 / 0 };
        a + b + f(1) + std::operator::div(1, 0) + 2 * (1 / 0) / 0
    };
    let failed = newmath 3 { checked(pair(1, 1), pair(0, 1)) };
    if empty == () && v == 27 && pair_second(failed) == 0 && 1 / 0 == 0 { 0 } else { 1 }
}"#,
    );
    assert_eq!(s.check_build_and_run(MANIFEST), common::exits(0));
}

#[test]
fn requires_a_module_and_an_integer_without_reserving_the_name() {
    let s = project("fn main() -> Int { newmath 3 { 1 / 0 } }");
    expect_code(&s.check_manifest(MANIFEST), "E_NAME");
    s.write(
        "app/main.vast",
        "use monad::newmath; fn main() -> Int { let flag = true; newmath flag { 42 } }",
    );
    expect_code(&s.check_manifest(MANIFEST), "E_TYPE");
    s.write(
        "app/main.vast",
        "fn main() -> Int { let newmath = 4; if 3 == newmath - 1 { { 0 } } else { 1 } }",
    );
    assert_eq!(s.check_build_and_run(MANIFEST), common::exits(0));
}

fn result(wire: &mut Value) -> &mut Value {
    let app = wire["packages"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|p| p["name"] == "app")
        .unwrap();
    &mut app["modules"][0]["functions"][0]["body"]["result"]["body"]
}

#[test]
fn policy_bindings_do_not_capture_source_identifiers() {
    let prefix = "use monad::newmath; fn main() -> Int { newmath 3 { ";
    let s = project(&format!("{prefix}1 / 0 }} }}"));
    let mut wire = s.captured(MANIFEST, CURRENT_PROTOCOL);
    let start = result(&mut wire)["statements"][0]["span"]["start"]
        .as_u64()
        .unwrap();
    let source = format!("{prefix}let _newmath_{start} = 39; _newmath_{start} + 1 / 0 }} }}");
    for leading in ["", " "] {
        s.write("app/main.vast", &format!("{leading}{source}"));
        assert_eq!(s.check_build_and_run(MANIFEST), common::exits(42));
    }
}

#[test]
fn kernel_rejects_replaced_keys_wrong_scope_and_plain_slash() {
    let s = project("use monad::newmath; fn main() -> Int { newmath 4 { newmath 3 { 1 / 0 } } }");
    let original = s.captured(MANIFEST, CURRENT_PROTOCOL);
    assert_eq!(kernel(&original, "check")["ok"], true);
    for edit in ["key", "scope", "site", "ordinary", "renamed"] {
        let mut bad = original.clone();
        let outer = result(&mut bad);
        let outer_key = outer["statements"][0]["name"].clone();
        let inner = &mut outer["result"]["body"];
        let slash = &mut inner["result"];
        assert_eq!(slash["callee"], "newmath::div");
        match edit {
            "key" => inner["statements"][0]["value"]["args"][0]["value"] = json!("7"),
            "scope" => slash["args"][0]["name"] = outer_key,
            "renamed" => {
                slash["args"][0]["name"] = json!("user_policy");
                inner["statements"][0]["name"] = json!("user_policy");
            }
            "site" => slash["args"][0]["span"] = slash["span"].clone(),
            _ => {
                *slash = json!({"kind":"binary", "op":"/", "span":slash["span"],
                                  "left":slash["args"][1], "right":slash["args"][2]})
            }
        }
        for mode in ["check", "check-entry", "function-revision"] {
            assert_wire_rejected(&kernel(&bad, mode), "E_FUNCTION_SOURCE");
        }
    }
}

// The wire carries a large Reader parameter once, independently of how
// many operations read it. No string of digits is copied into each call.
#[test]
fn many_divisions_share_one_unbounded_key() {
    let key = "9".repeat(1024);
    let mut source = format!("use monad::newmath; fn main() -> Int {{ newmath -{key} {{ ");
    for i in 0..64 {
        source.push_str(&format!("let y{i} = {i} / 0; "));
    }
    source.push_str("y63 } }");
    let s = project(&source);
    let mut wire = s.captured(MANIFEST, CURRENT_PROTOCOL);
    let body = result(&mut wire);
    assert_eq!(body.to_string().matches(&key).count(), 1);
    assert_eq!(body["statements"].as_array().unwrap().len(), 65);
    assert_eq!(kernel(&wire, "check")["ok"], true);
}
