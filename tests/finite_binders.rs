//! Static models and endpoints follow actual Hom arguments across package boundaries.
mod common;

use common::{CURRENT_PROTOCOL, Scratch, assert_wire_rejected, exits, kernel};
use serde_json::{Value, json};

const MANIFEST: &str = "app/Vastitas.toml";
const DEP: &str = "ops={path='../ops'}";
const CHAIN: &str = include_str!("fixtures/finite-chain.vast");
const S3: &str = include_str!("../examples/packages/finite-category/src/main.vast");
const OPS: &str = "pub indexed schema Small = finite_category;
pub fn combine<M: Small, X: Obj<M>, Y: Obj<M>, Z: Obj<M>>(
    g: Hom<M,Y,Z>, f: Hom<M,X,Y>) -> Hom<M,X,Z> {
    let h: Hom<M,X,Z> = finite::lookup::<M::composition>(g, f);
    if g == g { h } else { finite::lookup::<M::composition>(g, f) }
}";

fn chain(main: &str) -> String {
    CHAIN
        .replace("indexed schema Small = finite_category;", "")
        .replace("instance C : Small", "instance C : ops::Small")
        .replace("fn main() -> Int { 0 }", main)
}

fn template<'a>(wire: &'a mut Value, name: &str) -> &'a mut Value {
    wire["packages"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .flat_map(|p| p["modules"].as_array_mut().unwrap())
        .flat_map(|m| m["functions"].as_array_mut().unwrap())
        .find(|f| f["name"] == name)
        .unwrap()
}

#[test]
fn inferred_and_explicit_indices_select_the_same_nominal_specialization() {
    let p = Scratch::empty("finite binder revision");
    p.write_package("ops", OPS, "");
    let app = chain(
        "use ops::combine as after;
        indexed instance D : ops::Small = finite_graph(Obj, Arr, s, t, ids, comp);
        fn main() -> Int {
            let a = after(C::rightId, C::up);
            let b = after::<C, Obj::lo, Obj::hi, Obj::hi>(C::rightId, C::up);
            let d = after(D::rightId, D::up);
            if a == b && a == C::up && d == D::up { 42 } else { 1 }
        }",
    );
    p.write_package("app", &app, DEP);
    let wire = p.captured(MANIFEST, CURRENT_PROTOCOL);
    let response = kernel(&wire, "function-revision");
    assert_eq!(response["ok"], true, "{response}");
    let rev = &response["function_revision"];
    let row = rev["families"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["id"]["name"] == "combine")
        .unwrap();
    assert_eq!(row["finite_binders"][0]["schema"]["package"]["name"], "ops");
    assert_eq!(row["finite_binders"][1], json!({"category_slot": 0}));
    let symbols = rev["pure"]["symbols"].as_array().unwrap();
    let indices = symbols
        .iter()
        .enumerate()
        .filter(|(_, symbol)| symbol["id"] == row["id"])
        .collect::<Vec<_>>();
    assert_eq!(indices.len(), 2, "{symbols:?}");
    let mut models = Vec::new();
    for (_, sym) in &indices {
        let key = sym["specialization"]["finite_indices"].as_array().unwrap();
        assert_eq!(key.len(), 4);
        let cat = &key[0]["category"];
        assert_eq!(cat["package"]["name"], "app");
        models.push(cat["name"].as_str().unwrap());
        for (slot, tag) in key[1..].iter().zip(["lo", "hi", "hi"]) {
            assert_eq!(slot["category"], *cat);
            assert_eq!(slot["object"], tag);
        }
    }
    assert_eq!(p.check_build_and_run(MANIFEST), exits(42));
    models.sort_unstable();
    assert_eq!(models, ["C", "D"]);
    let mut pinned = wire.clone();
    pinned["expected_function_revision"] = rev.clone();
    assert_eq!(kernel(&pinned, "check")["function_revision_matched"], true);
    pinned["expected_function_revision"]["pure"]["symbols"][indices[0].0]["specialization"]["finite_indices"]
        [1]["object"] = json!("hi");
    for mode in ["check", "check-entry"] {
        assert_wire_rejected(&kernel(&pinned, mode), "E_FUNCTION_REVISION");
    }
}

#[test]
fn category_identity_uses_the_named_object_and_opposite_owner() {
    let p = Scratch::empty("category identity");
    p.copy_stdlib(&common::STDLIB_PACKAGES, &[]);
    let base = CHAIN
        .replace(
            "indexed schema Small = finite_category;",
            "use std::category::Category;",
        )
        .replace("instance C : Small", "instance C : Category")
        .replace("fn main() -> Int { 0 }", "");
    let body = "use std::category::identity as identityAt;
        indexed instance R : Category = Opposite<C>;
        fn main() -> Int {
            let left = identityAt::<C, Obj::lo>();
            let right = identityAt::<C, Obj::hi>();
            let reversed = identityAt::<R, Obj::lo>();
            if left == C::leftId && right == C::rightId && reversed == R::leftId &&
                std::category::compose(reversed, R::up) == R::up { 42 } else { 7 }
        }";
    let app = format!("{base}{body}");
    p.write_package("app", &app, "std={path='../stdlib'}");
    assert_eq!(p.check_build_and_run(MANIFEST), exits(42));
    #[cfg(feature = "llvm-native")]
    {
        common::success(
            &p.command("build", MANIFEST)
                .args(["--llvm-preview", "-o", "identities"])
                .output()
                .unwrap(),
        );
        let status = std::process::Command::new(p.0.join("identities"))
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(42));
    }
    let wire = p.captured(MANIFEST, CURRENT_PROTOCOL);
    let checked = kernel(&wire, "function-revision");
    let revision = &checked["function_revision"];
    let symbols = revision["pure"]["symbols"].as_array().unwrap();
    let mut owners = Vec::new();
    for symbol in symbols.iter().filter(|s| s["id"]["name"] == "identity") {
        let key = symbol["specialization"]["finite_indices"]
            .as_array()
            .unwrap();
        assert_eq!(key[0]["category"], key[1]["category"]);
        owners.push((
            key[0]["category"]["name"].as_str().unwrap(),
            key[1]["object"].as_str().unwrap(),
        ));
    }
    owners.sort_unstable();
    assert_eq!(owners, [("C", "hi"), ("C", "lo"), ("R", "lo")]);
    p.write(
        "app/main.vast",
        &common::checked_replace(
            &app,
            "let left = identityAt::<C, Obj::lo>()",
            "let left: Hom<C, Obj::lo, Obj::lo> = identityAt()",
        ),
    );
    common::expect_code(&p.check_manifest(MANIFEST), "E_TYPE");
    p.write(
        "app/main.vast",
        &app.replace("reversed == R::leftId", "reversed == C::leftId"),
    );
    common::expect_code(&p.check_manifest(MANIFEST), "E_TYPE");
    p.write(
        "app/main.vast",
        &format!(
            "{app}
        fn foreign<M: Category, N: Category, X: Obj<N>>() -> Hom<N,X,X> {{
            finite::lookup::<M::identities>(X)
        }}"
        ),
    );
    common::expect_code(&p.check_manifest(MANIFEST), "E_TYPE");
}

#[test]
fn symbolic_composition_preserves_noncommuting_order() {
    let p = Scratch::empty("S3 finite template");
    p.write_package("ops", OPS, "");
    let decls = S3
        .split_once("fn composeArrow")
        .unwrap()
        .0
        .replace("indexed schema GroupCategory = finite_category;", "")
        .replace("instance S3 : GroupCategory", "instance S3 : ops::Small");
    let app = format!(
        "{decls}
        fn main() -> Int {{
            let a = ops::combine(S3::p021, S3::p102);
            let b = ops::combine(S3::p102, S3::p021);
            if a == S3::p201 && b == S3::p120 {{ 0 }} else {{ 1 }}
        }}"
    );
    p.write_package("app", &app, DEP);
    let emitted = kernel(p.captured(MANIFEST, CURRENT_PROTOCOL), "check-entry");
    assert_eq!(emitted["ok"], true, "{emitted}");
    assert_eq!(p.check_build_and_run(MANIFEST), exits(0));
}

#[test]
fn unused_finite_functions_bind_their_schema_signature_and_body_to_the_original_file() {
    let p = Scratch::empty("physical finite function");
    p.write_package("app", "mod definitions; fn main() -> Int { 7 }", "");
    let source = "// λ\r\nindexed schema Shape = finite_category;\nindexed schema Other = finite_category;\n\
        pub fn flag<M: Shape, X: Obj<M>,>(b: Bool, q: Bool,) -> Bool { b }";
    p.write("app/definitions.vast", source);
    let original = p.captured(MANIFEST, CURRENT_PROTOCOL);
    assert_eq!(kernel(&original, "check")["ok"], true);
    for (from, to) in [
        ("M: Shape", "M: Other"),
        ("pub fn", "    fn"),
        ("{ b }", "{ q }"),
    ] {
        p.write(
            "app/definitions.vast",
            &common::checked_replace(source, from, to),
        );
        let other = p.captured(MANIFEST, CURRENT_PROTOCOL);
        assert_eq!(kernel(&other, "check")["ok"], true);
        let mut forged = original.clone();
        forged["root_source"] = other["root_source"].clone();
        for mode in ["check", "function-revision", "check-entry"] {
            let error = kernel(&forged, mode);
            assert_wire_rejected(&error, "E_FINITE_SOURCE");
            assert_eq!(error["diagnostics"][0]["span"]["line"], 4);
            if from == "{ b }" {
                let column = source.lines().last().unwrap().find("b }").unwrap() + 1;
                assert_eq!(error["diagnostics"][0]["span"]["column"], column);
            }
        }
    }
    let mut shifted = original.clone();
    template(&mut shifted, "flag")["finite_binders"][0]["span"]["column"] = json!(1);
    assert_wire_rejected(&kernel(shifted, "check-entry"), "E_FINITE_SOURCE");
    let mut erased = original.clone();
    template(&mut erased, "flag")
        .as_object_mut()
        .unwrap()
        .remove("finite_binders");
    assert_wire_rejected(&kernel(erased, "check"), "E_FINITE_SOURCE");
    let mut omitted = original;
    let module = omitted["packages"][0]["modules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|m| m["path"] == json!(["definitions"]))
        .unwrap();
    module["functions"] = json!([]);
    assert_wire_rejected(&kernel(omitted, "check-entry"), "E_FINITE_SOURCE");

    let flat_source = "fn main() -> Int { 7 }";
    let mut flat = common::request(flat_source, "main.vast");
    flat["root_source"]["text"] = json!(format!(
        "{flat_source}\nfn ghost<M: Gone>() -> Bool {{ true }}"
    ));
    let error = kernel(flat, "check");
    assert_wire_rejected(&error, "E_FINITE_SOURCE");
    assert_eq!(error["diagnostics"][0]["span"]["line"], 2);
}

#[test]
fn changing_a_finite_function_result_changes_its_ssa_operand_and_revision() {
    let p = Scratch::empty("finite function LLVM");
    let source = include_str!("../llvm/fixtures/FiniteProjection.vast");
    p.write_package("app", source, "");
    let saved = p.0.join("revision.json");
    #[cfg(feature = "llvm-native")]
    let binary = p.0.join("finite-native");
    #[cfg(feature = "llvm-native")]
    let build = || {
        p.command("build", MANIFEST)
            .args(["--llvm-preview", "--expect-function-revision"])
            .arg(&saved)
            .arg("-o")
            .arg(&binary)
            .output()
            .unwrap()
    };
    let mut modules = Vec::new();
    for (selected, status) in [("b", 42), ("q", 7)] {
        p.write(
            "app/main.vast",
            &common::checked_replace(source, "{ b }", &format!("{{ {selected} }}")),
        );
        let preview = || {
            let mut cmd = p.command("check", MANIFEST);
            cmd.args([
                "--llvm-preview",
                "--target-triple",
                "x86_64-unknown-linux-gnu",
                "--data-layout",
                "e-m:e-i64:64-n8:16:32:64-S128",
                "--expect-function-revision",
            ])
            .arg(&saved);
            cmd.output().unwrap()
        };
        if selected == "q" {
            let stale = preview();
            common::expect_code(&stale, "E_FUNCTION_REVISION");
            assert!(stale.stdout.is_empty());
            #[cfg(feature = "llvm-native")]
            {
                let installed = std::fs::read(&binary).unwrap();
                common::expect_code(&build(), "E_FUNCTION_REVISION");
                assert_eq!(std::fs::read(&binary).unwrap(), installed);
            }
        }
        let revision = p
            .command("check", MANIFEST)
            .arg("--print-function-revision")
            .output()
            .unwrap();
        common::success(&revision);
        std::fs::write(&saved, revision.stdout).unwrap();
        let llvm = preview();
        common::success(&llvm);
        modules.push(String::from_utf8(llvm.stdout).unwrap());
        assert_eq!(p.check_build_and_run(MANIFEST), exits(status));
        #[cfg(feature = "llvm-native")]
        {
            common::success(&build());
            assert_eq!(
                std::process::Command::new(&binary).status().unwrap().code(),
                Some(status)
            );
        }
    }
    let ret = "ret i32 %b0v0\n";
    assert_eq!(modules[0].matches(ret).count(), 1);
    assert_eq!(modules[0].replace(ret, "ret i32 %b0v1\n"), modules[1]);
}

#[test]
fn an_unused_template_is_checked_without_any_inhabited_model() {
    let p = Scratch::empty("symbolic body without models");
    p.write_package("ops", OPS, "");
    p.write_package("app", "fn main() -> Int { 0 }", DEP);
    let wire = p.captured(MANIFEST, CURRENT_PROTOCOL);
    assert_eq!(kernel(&wire, "check")["ok"], true);
    for (bad, code) in [
        (
            OPS.replace("composition>(g, f)", "composition>(f, g)"),
            "E_TYPE",
        ),
        (OPS.replace("-> Hom<M,X,Z>", "-> Hom<M,Z,X>"), "E_TYPE"),
        (OPS.replace("Z: Obj<M>", "Z: Obj<X>"), "E_CATEGORY"),
        (OPS.replace("Z: Obj<M>", "X: Obj<M>"), "E_DUPLICATE"),
    ] {
        p.write_package("ops", &bad, "");
        for mode in ["check", "check-entry"] {
            assert_wire_rejected(&kernel(p.captured(MANIFEST, CURRENT_PROTOCOL), mode), code);
        }
    }
    let mut forged = wire.clone();
    template(&mut forged, "combine")["finite_binders"][0]["schema"]["path"] = json!(["combine"]);
    assert_wire_rejected(&kernel(&forged, "check"), "E_CATEGORY");
}

#[test]
fn inference_rejects_foreign_models_ambiguous_indices_and_conflicting_endpoints() {
    let p = Scratch::empty("nominal static argument inference");
    p.write_package(
        "ops",
        &format!(
            "{OPS}
        pub fn flag<M: Small, X: Obj<M>>(b: Bool) -> Bool {{ b }}"
        ),
        "",
    );
    for call in [
        "ops::combine(C::up, C::rightId) == C::up",
        "ops::combine(C::rightId, D::up) == C::up",
        "ops::combine(D::rightId, D::up) == D::up",
        "ops::combine::<C, Obj::hi, Obj::hi, Obj::hi>(C::rightId, C::up) == C::up",
        "ops::flag(true)",
    ] {
        let app = chain(&format!(
            "indexed schema Other = finite_category;
            indexed instance D : Other = finite_graph(Obj, Arr, s, t, ids, comp);
            fn main() -> Int {{ if {call} {{ 0 }} else {{ 1 }} }}"
        ));
        p.write_package("app", &app, DEP);
        let wire = p.captured(MANIFEST, CURRENT_PROTOCOL);
        for mode in ["check", "check-entry"] {
            assert_wire_rejected(&kernel(&wire, mode), "E_TYPE");
        }
    }
}

#[test]
fn discovering_repeated_static_calls_keeps_each_functions_own_let_budget() {
    let p = Scratch::empty("finite function call budget");
    // Both functions are small. Inlining the callee at every site during key
    // discovery would incorrectly charge more than 4,096 generated lets to main.
    let locals = (0..65)
        .map(|i| format!("let saved{i} = arrow;"))
        .collect::<Vec<_>>()
        .join("\n");
    p.write_package(
        "ops",
        &format!(
            "pub indexed schema Small = finite_category;
            pub fn keep<M: Small, X: Obj<M>, Y: Obj<M>>(arrow: Hom<M,X,Y>) -> Hom<M,X,Y> {{
                {locals} saved64
            }}"
        ),
        "",
    );
    let calls = (0..65)
        .map(|i| format!("let result{i} = ops::keep(C::up);"))
        .collect::<Vec<_>>()
        .join("\n");
    p.write_package(
        "app",
        &chain(&format!(
            "fn main() -> Int {{ {calls} if result64 == C::up {{ 0 }} else {{ 1 }} }}"
        )),
        DEP,
    );
    common::success(&p.check_manifest(MANIFEST));
}

/// The first `finite_call` of `name` in `value`, in source order.
fn finite_call<'a>(value: &'a mut Value, name: &str) -> Option<&'a mut Value> {
    let found = value.get("kind").is_some_and(|k| k == "finite_call")
        && value
            .pointer("/callee/path")
            .and_then(|p| p.as_array()?.last())
            == Some(&json!(name));
    if found {
        return Some(value);
    }
    match value {
        Value::Object(fields) => fields.values_mut().find_map(|v| finite_call(v, name)),
        Value::Array(items) => items.iter_mut().find_map(|v| finite_call(v, name)),
        _ => None,
    }
}

/// Replaces `slot`, keeping its source span on every new node.
fn forge(slot: &mut Value, mut with: Value) {
    fn spanned(value: &mut Value, span: &Value) {
        match value {
            Value::Object(fields) => {
                fields.entry("span").or_insert_with(|| span.clone());
                fields
                    .iter_mut()
                    .filter(|(key, _)| *key != "span")
                    .for_each(|(_, v)| spanned(v, span));
            }
            Value::Array(items) => items.iter_mut().for_each(|v| spanned(v, span)),
            _ => {}
        }
    }
    spanned(&mut with, &slot["span"]);
    *slot = with;
}

#[test]
fn the_finite_profile_rejects_type_const_higher_rank_and_runtime_model_binders() {
    let p = Scratch::empty("finite binder profile");
    let ops = |extra: &str| {
        format!(
            "{OPS}
            pub indexed finite Tag {{ a; }}
            pub fn pick<M: Small>(b: Bool) -> Bool {{ b }}
            pub fn plain(b: Bool) -> Bool {{ b }}
            pub fn run(g: Fn<Bool, Bool>, b: Bool) -> Bool {{ g(b) }}
            {extra}"
        )
    };
    let combine = |indices: &str| {
        format!(
            "fn main() -> Int {{ if ops::combine::<{indices}>(C::rightId, C::up) == C::up {{ 0 }} else {{ 1 }} }}"
        )
    };
    // Each excluded form fails public checking: general type parameters,
    // computed static arguments, binder-quantified or template function values,
    // and models chosen by runtime values or by an expected result.
    for (extra, main, code) in [
        (
            "pub fn ident<T: Type>(x: Int) -> Int { x }",
            String::new(),
            "E_TYPE",
        ),
        ("pub fn ident<T>(x: T) -> T { x }", String::new(), "E_PARSE"),
        (
            "pub fn ident<M: Tag>(b: Bool) -> Bool { b }",
            String::new(),
            "E_CATEGORY",
        ),
        (
            "pub fn width<const N: Nat>(x: Int) -> Int { x }",
            String::new(),
            "E_PARSE",
        ),
        (
            "",
            combine("C, Obj::lo, Obj::hi, Obj::hi + Obj::lo"),
            "E_PARSE",
        ),
        ("", combine("C, Obj::lo, Obj::hi, ids(Obj::hi)"), "E_PARSE"),
        (
            "pub fn twice(g: Fn<M: Small>(Bool) -> Bool, b: Bool) -> Bool { b }",
            String::new(),
            "E_UNSUPPORTED",
        ),
        (
            "pub fn twice(g: fn<M: Small>(Bool) -> Bool, b: Bool) -> Bool { b }",
            String::new(),
            "E_PARSE",
        ),
        (
            "",
            "fn main() -> Int { if ops::run(ops::pick, true) { 0 } else { 1 } }".into(),
            "E_TYPE",
        ),
        (
            "",
            "fn main() -> Int { let f = ops::combine; 0 }".into(),
            "E_TYPE",
        ),
        (
            "",
            combine("if true { C } else { C }, Obj::lo, Obj::hi, Obj::hi"),
            "E_PARSE",
        ),
        ("", "fn main() -> Int { let m = C; 0 }".into(), "E_TYPE"),
        (
            "pub fn named<M: Small>(b: Bool) -> Bool { let m = M; b }",
            String::new(),
            "E_NAME",
        ),
        (
            "",
            "fn main() -> Int { let b: Bool = ops::pick(true); if b { 0 } else { 1 } }".into(),
            "E_TYPE",
        ),
    ] {
        p.write_package("ops", &ops(extra), "");
        let main = if main.is_empty() {
            "fn main() -> Int { 0 }".into()
        } else {
            main
        };
        p.write_package("app", &chain(&main), DEP);
        let stderr = common::expect_code(&p.check_manifest(MANIFEST), code);
        assert!(!stderr.contains("panicked"), "{extra} {main}: {stderr}");
    }

    // The kernel rejects the same forms in a frontend-independent request.
    p.write_package("ops", &ops(""), "");
    p.write_package(
        "app",
        &chain(
            "fn main() -> Int {
                let b = true;
                let f: Fn<Bool, Bool> = ops::plain;
                let picked = f(b) && ops::pick::<C>(b);
                if picked && ops::combine::<C, Obj::lo, Obj::hi, Obj::hi>(C::rightId, C::up) == C::up { 42 } else { 1 }
            }",
        ),
        DEP,
    );
    let wire = p.captured(MANIFEST, CURRENT_PROTOCOL);
    for mode in ["check", "check-entry"] {
        assert_eq!(kernel(&wire, mode)["ok"], true, "{mode}");
    }
    type Edit = fn(&mut Value);
    let cases: [(&str, Edit, &str); 14] = [
        (
            "type binder",
            |w| template(w, "pick")["finite_binders"][0] = json!({"kind": "type", "name": "M"}),
            "E_PROTOCOL",
        ),
        (
            "Type schema",
            |w| {
                forge(
                    &mut template(w, "pick")["finite_binders"][0]["schema"],
                    json!({"path": ["Type"]}),
                )
            },
            "E_NAME",
        ),
        (
            "carrier schema",
            |w| {
                forge(
                    &mut template(w, "pick")["finite_binders"][0]["schema"],
                    json!({"path": ["Tag"]}),
                )
            },
            "E_CATEGORY",
        ),
        (
            "binder as a value type",
            |w| template(w, "pick")["params"][0]["ty"]["name"] = json!("M"),
            "E_PROTOCOL",
        ),
        (
            "literal index",
            |w| {
                forge(
                    &mut finite_call(w, "pick").unwrap()["indices"][0],
                    json!({"kind": "integer", "value": "1"}),
                )
            },
            "E_PROTOCOL",
        ),
        (
            "table as model",
            |w| {
                forge(
                    &mut finite_call(w, "pick").unwrap()["indices"][0],
                    json!({"path": ["ids"]}),
                )
            },
            "E_TYPE",
        ),
        (
            "table as object",
            |w| {
                forge(
                    &mut finite_call(w, "combine").unwrap()["indices"][3],
                    json!({"path": ["ids"]}),
                )
            },
            "E_TYPE",
        ),
        (
            "arrow as object",
            |w| {
                forge(
                    &mut finite_call(w, "combine").unwrap()["indices"][3],
                    json!({"path": ["Arr", "up"]}),
                )
            },
            "E_TYPE",
        ),
        (
            "runtime model",
            |w| {
                forge(
                    &mut finite_call(w, "pick").unwrap()["indices"][0],
                    json!({"path": ["b"]}),
                )
            },
            "E_NAME",
        ),
        (
            "runtime object",
            |w| {
                forge(
                    &mut finite_call(w, "combine").unwrap()["indices"][3],
                    json!({"path": ["b"]}),
                )
            },
            "E_TYPE",
        ),
        (
            "branch model",
            |w| {
                forge(
                    &mut finite_call(w, "pick").unwrap()["indices"][0],
                    json!({
            "kind": "if", "condition": {"kind": "variable", "name": "b"},
            "then_branch": {"statements": [], "result": {"kind": "variable", "name": "C"}},
            "else_branch": {"statements": [], "result": {"kind": "variable", "name": "C"}}}),
                )
            },
            "E_PROTOCOL",
        ),
        (
            "template as Fn value",
            |w| {
                let main = template(w, "main");
                main["body"]["statements"][1]["value"]["name"] = json!("ops::pick");
            },
            "E_TYPE",
        ),
        (
            "Fn value gains a binder",
            |w| {
                let binders = template(w, "pick")["finite_binders"].clone();
                template(w, "plain")["finite_binders"] = binders;
            },
            "E_TYPE",
        ),
        (
            "extra index",
            |w| {
                let call = finite_call(w, "pick").unwrap();
                let first = call["indices"][0].clone();
                call["indices"].as_array_mut().unwrap().push(first);
            },
            "E_ARITY",
        ),
    ];
    for (name, edit, code) in cases {
        let mut forged = wire.clone();
        edit(&mut forged);
        for mode in ["check", "check-entry"] {
            let response = kernel(&forged, mode);
            assert_eq!(
                response["diagnostics"][0]["code"], code,
                "{name} {mode}: {response}"
            );
            assert_wire_rejected(&response, code);
        }
    }
}

#[test]
fn finite_fn_specializations_admit_the_limit_and_reject_the_next_call_site() {
    let p = Scratch::empty("finite specialization limit");
    // Each template has one call site, so the program has exactly `count`
    // finite specializations. Helpers keep every body under its let budget.
    let program = |count: usize| {
        let templates = (0..count)
            .map(|i| format!("fn p{i}<M: Small>(b: Bool) -> Bool {{ b }}"))
            .collect::<Vec<_>>()
            .join("\n");
        let helpers = (0..count.div_ceil(64))
            .map(|h| {
                let lets = (h * 64..count.min(h * 64 + 64))
                    .map(|i| format!("let r{i} = p{i}::<C>(b);"))
                    .collect::<String>();
                format!("fn h{h}(b: Bool) -> Bool {{ {lets} b }}")
            })
            .collect::<Vec<_>>()
            .join("\n");
        let calls = (0..count.div_ceil(64))
            .map(|h| format!("h{h}(true)"))
            .collect::<Vec<_>>()
            .join(" && ");
        CHAIN.replace(
            "fn main() -> Int { 0 }",
            &format!(
                "{templates}\n{helpers}\nfn main() -> Int {{ if {calls} {{ 0 }} else {{ 1 }} }}"
            ),
        )
    };
    p.write_package("app", &program(4096), "");
    common::success(&p.check_manifest(MANIFEST));
    p.write_package("app", &program(4097), "");
    let stderr = common::expect_code(&p.check_manifest(MANIFEST), "E_LIMIT");
    assert!(
        stderr.contains("finite fn specialization limit exceeded"),
        "{stderr}"
    );
}
