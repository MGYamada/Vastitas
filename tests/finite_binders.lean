import tests.common

/-! Static models and endpoints follow actual Hom arguments across package boundaries. -/
namespace Vastitas.Test.FiniteBinders

open Lean (Json toJson)
open System (FilePath)

def MANIFEST : String := "app/Vastitas.toml"

def DEP : String := "ops={path='../ops'}"

def CHAIN : IO String := read "tests/fixtures/finite-chain.vast"

def S3 : IO String := read "examples/packages/finite-category/src/main.vast"

def OPS : String := "pub indexed schema Small = finite_category;
pub fn combine<M: Small, X: Obj<M>, Y: Obj<M>, Z: Obj<M>>(
    g: Hom<M,Y,Z>, f: Hom<M,X,Y>) -> Hom<M,X,Z> {
    let h: Hom<M,X,Z> = finite::lookup::<M::composition>(g, f);
    if g == g { h } else { finite::lookup::<M::composition>(g, f) }
}"

def chain (main : String) : IO String := do
  return (((← CHAIN).replace "indexed schema Small = finite_category;" "").replace
              "instance C : Small" "instance C : ops::Small").replace "fn main() -> Int { 0 }" main

def template (wire : Place) (name : String) : IO Place := do
  (← (← (← (← wire["packages"].items).flatMapM (fun p => p["modules"].items)).flatMapM
          (fun m => m["functions"].items)).findM?
      (fun f => do return (← f["name"].get) == Json.str name)).must

@[test] def inferred_and_explicit_indices_select_the_same_nominal_specialization : IO Unit := do
  let p ← Scratch.empty "finite binder revision"
  p.writePackage "ops" OPS ""
  let app ← chain "use ops::combine as after;
        indexed instance D : ops::Small = finite_graph(Obj, Arr, s, t, ids, comp);
        fn main() -> Int {
            let a = after(C::rightId, C::up);
            let b = after::<C, Obj::lo, Obj::hi, Obj::hi>(C::rightId, C::up);
            let d = after(D::rightId, D::up);
            if a == b && a == C::up && d == D::up { 42 } else { 1 }
        }"
  p.writePackage "app" app DEP
  let wire ← p.captured MANIFEST currentProtocol
  let response ← kernel wire "function-revision"
  expect! response["ok"] == true, s!"{response.compress}"
  let rev := response["function_revision"]
  let row ← ((← rev["families"].items).find? (fun (r : Json) => r["id"]["name"] == "combine")).must
  expect! row["finite_binders"][0]["schema"]["package"]["name"] == "ops"
  expect! row["finite_binders"][1] == json% {"category_slot": 0}
  let symbols ← rev["pure"]["symbols"].items
  let indices := symbols.enumerated.filter (fun (_, symbol) => symbol["id"] == row["id"])
  expect! indices.size == 2, s!"{repr symbols}"
  let mut models := #[]
  for (_, sym) in indices do
    let key ← sym["specialization"]["finite_indices"].items
    expect! key.size == 4
    let cat := (← key[0]?.must)["category"]
    expect! cat["package"]["name"] == "app"
    models := models.push (← cat["name"].text)
    for (slot, tag) in (key.drop 1).zip #["lo", "hi", "hi"] do
      expect! slot["category"] == cat
      expect! slot["object"] == tag
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  models := models.sorted
  expect! models == #["C", "D"]
  let pinned ← Place.of wire
  pinned["expected_function_revision"].set rev
  expect! (← kernel (← pinned.get) "check")["function_revision_matched"] == true
  pinned["expected_function_revision"]["pure"]["symbols"][(← indices[0]?.must).1]["specialization"]["finite_indices"][1]["object"].set
      (json% "hi")
  for mode in #["check", "check-entry"] do
    assertWireRejected (← kernel (← pinned.get) mode) "E_FUNCTION_REVISION"

@[test] def category_identity_uses_the_named_object_and_opposite_owner : IO Unit := do
  let p ← Scratch.empty "category identity"
  p.copyStdlib stdlibPackages #[]
  let base :=
      (((← CHAIN).replace "indexed schema Small = finite_category;"
                  "use std::category::Category;").replace "instance C : Small"
              "instance C : Category").replace "fn main() -> Int { 0 }" ""
  let body := "use std::category::identity as identityAt;
        indexed instance R : Category = Opposite<C>;
        fn main() -> Int {
            let left = identityAt::<C, Obj::lo>();
            let right = identityAt::<C, Obj::hi>();
            let reversed = identityAt::<R, Obj::lo>();
            if left == C::leftId && right == C::rightId && reversed == R::leftId &&
                std::category::compose(reversed, R::up) == R::up { 42 } else { 7 }
        }"
  let app := s!"{base}{body}"
  p.writePackage "app" app "std={path='../stdlib'}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  do
    success
        (← (← p.command "build" MANIFEST).args #["--llvm-preview", "-o", "identities"] |>.output)
    let status ← (Command.new (p.path / "identities")).output
    expect! status.code == some 42
  let wire ← p.captured MANIFEST currentProtocol
  let checked ← kernel wire "function-revision"
  let revision := checked["function_revision"]
  let symbols ← revision["pure"]["symbols"].items
  let mut owners := #[]
  for symbol in symbols.filter (fun (s : Json) => s["id"]["name"] == "identity") do
    let key ← symbol["specialization"]["finite_indices"].items
    expect! (← key[0]?.must)["category"] == (← key[1]?.must)["category"]
    owners :=
        owners.push
            ((← (← key[0]?.must)["category"]["name"].text), (← (← key[1]?.must)["object"].text))
  owners := owners.sorted
  expect! owners == #[("C", "hi"), ("C", "lo"), ("R", "lo")]
  discard <| p.write "app/main.vast"
      (← checkedReplace app "let left = identityAt::<C, Obj::lo>()"
          "let left: Hom<C, Obj::lo, Obj::lo> = identityAt()")
  discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"
  discard <| p.write "app/main.vast" (app.replace "reversed == R::leftId" "reversed == C::leftId")
  discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"
  discard <| p.write "app/main.vast" s!"{app}
        fn foreign<M: Category, N: Category, X: Obj<N>>() -> Hom<N,X,X> \{
            finite::lookup::<M::identities>(X)
        }"
  discard <| expectCode (← p.checkManifest MANIFEST) "E_TYPE"

@[test] def symbolic_composition_preserves_noncommuting_order : IO Unit := do
  let p ← Scratch.empty "S3 finite template"
  p.writePackage "ops" OPS ""
  let decls :=
      ((← ((← S3).splitOnce? "fn composeArrow").must).1.replace
              "indexed schema GroupCategory = finite_category;" "").replace
          "instance S3 : GroupCategory" "instance S3 : ops::Small"
  let app := s!"{decls}
        fn main() -> Int \{
            let a = ops::combine(S3::p021, S3::p102);
            let b = ops::combine(S3::p102, S3::p021);
            if a == S3::p201 && b == S3::p120 \{ 0 } else \{ 1 }
        }"
  p.writePackage "app" app DEP
  let emitted ← kernel (← p.captured MANIFEST currentProtocol) "check-entry"
  expect! emitted["ok"] == true, s!"{emitted.compress}"
  expect! (← p.checkBuildAndRun MANIFEST) == exits 0

@[test] def unused_finite_functions_bind_their_schema_signature_and_body_to_the_original_file : IO Unit := do
  let p ← Scratch.empty "physical finite function"
  p.writePackage "app" "mod definitions; fn main() -> Int { 7 }" ""
  let source :=
      "// λ\r\nindexed schema Shape = finite_category;\nindexed schema Other = finite_category;\n\
        pub fn flag<M: Shape, X: Obj<M>,>(b: Bool, q: Bool,) -> Bool { b }"
  discard <| p.write "app/definitions.vast" source
  let original ← p.captured MANIFEST currentProtocol
  expect! (← kernel original "check")["ok"] == true
  for (from', to) in #[("M: Shape", "M: Other"), ("pub fn", "    fn"), ("{ b }", "{ q }")] do
    discard <| p.write "app/definitions.vast" (← checkedReplace source from' to)
    let other ← p.captured MANIFEST currentProtocol
    expect! (← kernel other "check")["ok"] == true
    let forged ← Place.of original
    forged["root_source"].set other["root_source"]
    for mode in #["check", "function-revision", "check-entry"] do
      let error ← kernel (← forged.get) mode
      assertWireRejected error "E_FINITE_SOURCE"
      expect! error["diagnostics"][0]["span"]["line"] == 4
      if from' == "{ b }" then
        let column := (← ((← source.textLines.back?.must).offset? "b }").must) + 1
        expect! error["diagnostics"][0]["span"]["column"] == column
  let shifted ← Place.of original
  (← template shifted "flag")["finite_binders"][0]["span"]["column"].set (json% 1)
  assertWireRejected (← kernel (← shifted.get) "check-entry") "E_FINITE_SOURCE"
  let erased ← Place.of original
  discard <| (← template erased "flag").erase "finite_binders"
  assertWireRejected (← kernel (← erased.get) "check") "E_FINITE_SOURCE"
  let omitted ← Place.of original
  let module ← (← (← omitted["packages"][0]["modules"].items).findM?
      (fun m => do return (← m["path"].get) == json% ["definitions"])).must
  module["functions"].set (json% [])
  assertWireRejected (← kernel (← omitted.get) "check-entry") "E_FINITE_SOURCE"
  let flatSource := "fn main() -> Int { 7 }"
  let flat ← Place.of (← request flatSource "main.vast")
  flat["root_source"]["text"].set (toJson s!"{flatSource}\nfn ghost<M: Gone>() -> Bool \{ true }")
  let error ← kernel (← flat.get) "check"
  assertWireRejected error "E_FINITE_SOURCE"
  expect! error["diagnostics"][0]["span"]["line"] == 2

@[test] def changing_a_finite_function_result_changes_its_ssa_operand_and_revision : IO Unit := do
  let p ← Scratch.empty "finite function LLVM"
  let source ← read "llvm/fixtures/FiniteProjection.vast"
  p.writePackage "app" source ""
  let saved := p.path / "revision.json"
  let binary := p.path / "finite-native"
  let build := fun () => do
    (← p.command
                "build" MANIFEST).args #["--llvm-preview", "--expect-function-revision"]
        |>.arg saved
        |>.arg "-o"
        |>.arg binary
        |>.output
  let mut modules := #[]
  for (selected, status) in #[("b", 42), ("q", 7)] do
    discard <| p.write "app/main.vast" (← checkedReplace source "{ b }" s!"\{ {selected} }")
    let preview := fun () => do
      let mut cmd ← p.command "check" MANIFEST
      cmd := cmd.args
              #[
                "--llvm-preview",
                "--target-triple",
                "x86_64-unknown-linux-gnu",
                "--data-layout",
                "e-m:e-i64:64-n8:16:32:64-S128",
                "--expect-function-revision"]
          |>.arg saved
      cmd.output
    if selected == "q" then
      let stale ← preview ()
      discard <| expectCode stale "E_FUNCTION_REVISION"
      expect! stale.stdout.isEmpty
      do
        let installed ← IO.FS.readBinFile binary
        discard <| expectCode (← build ()) "E_FUNCTION_REVISION"
        expect! (← IO.FS.readBinFile binary) == installed
    let revision ← (← p.command "check" MANIFEST).arg "--print-function-revision" |>.output
    success revision
    IO.FS.writeBinFile saved revision.stdout
    let llvm ← preview ()
    success llvm
    modules := modules.push (← utf8 llvm.stdout)
    expect! (← p.checkBuildAndRun MANIFEST) == exits status
    do
      success (← build ())
      expect! (← (Command.new binary).output).code == some status
  let ret := "ret i32 %b0v0\n"
  expect! (← modules[0]?.must).count ret == 1
  expect! (← modules[0]?.must).replace ret "ret i32 %b0v1\n" == (← modules[1]?.must)

@[test] def an_unused_template_is_checked_without_any_inhabited_model : IO Unit := do
  let p ← Scratch.empty "symbolic body without models"
  p.writePackage "ops" OPS ""
  p.writePackage "app" "fn main() -> Int { 0 }" DEP
  let wire ← p.captured MANIFEST currentProtocol
  expect! (← kernel wire "check")["ok"] == true
  for (bad, code) in #[
    (OPS.replace "composition>(g, f)" "composition>(f, g)", "E_TYPE"),
    (OPS.replace "-> Hom<M,X,Z>" "-> Hom<M,Z,X>", "E_TYPE"),
    (OPS.replace "Z: Obj<M>" "Z: Obj<X>", "E_CATEGORY"),
    (OPS.replace "Z: Obj<M>" "X: Obj<M>", "E_DUPLICATE")] do
    p.writePackage "ops" bad ""
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel (← p.captured MANIFEST currentProtocol) mode) code
  let forged ← Place.of wire
  (← template forged "combine")["finite_binders"][0]["schema"]["path"].set (json% ["combine"])
  assertWireRejected (← kernel (← forged.get) "check") "E_CATEGORY"

@[test] def inference_rejects_foreign_models_ambiguous_indices_and_conflicting_endpoints : IO Unit := do
  let p ← Scratch.empty "nominal static argument inference"
  p.writePackage "ops" s!"{OPS}
        pub fn flag<M: Small, X: Obj<M>>(b: Bool) -> Bool \{ b }" ""
  for call in #[
    "ops::combine(C::up, C::rightId) == C::up",
    "ops::combine(C::rightId, D::up) == C::up",
    "ops::combine(D::rightId, D::up) == D::up",
    "ops::combine::<C, Obj::hi, Obj::hi, Obj::hi>(C::rightId, C::up) == C::up",
    "ops::flag(true)"] do
    let app ← chain s!"indexed schema Other = finite_category;
            indexed instance D : Other = finite_graph(Obj, Arr, s, t, ids, comp);
            fn main() -> Int \{ if {call} \{ 0 } else \{ 1 } }"
    p.writePackage "app" app DEP
    let wire ← p.captured MANIFEST currentProtocol
    for mode in #["check", "check-entry"] do
      assertWireRejected (← kernel wire mode) "E_TYPE"

@[test] def discovering_repeated_static_calls_keeps_each_functions_own_let_budget : IO Unit := do
  let p ← Scratch.empty "finite function call budget"
  -- Both functions are small. Inlining the callee at every site during key
  -- discovery would incorrectly charge more than 4,096 generated lets to main.
  let locals := ((Array.range 65).map (fun i => s!"let saved{i} = arrow;")).joined "\n"
  p.writePackage "ops" s!"pub indexed schema Small = finite_category;
            pub fn keep<M: Small, X: Obj<M>, Y: Obj<M>>(arrow: Hom<M,X,Y>) -> Hom<M,X,Y> \{
                {locals} saved64
            }" ""
  let calls := ((Array.range 65).map (fun i => s!"let result{i} = ops::keep(C::up);")).joined "\n"
  p.writePackage "app"
      (← chain s!"fn main() -> Int \{ {calls} if result64 == C::up \{ 0 } else \{ 1 } }") DEP
  success (← p.checkManifest MANIFEST)

/-- The first `finite_call` of `name` in `value`, in source order. -/
def finiteCall (value : Place) (name : String) : IO (Option Place) :=
  value.first? fun part =>
    part["kind"] == "finite_call" && (part["callee"]["path"].items?.bind (·.back?)) == some (toJson name)

/-- `value` with `span` on every node that has none. -/
partial def spanned (span : Json) : Json → Json
  | .obj fields =>
    let parts := fields.toList.map fun (key, part) => (key, if key == "span" then part else spanned span part)
    .mkObj (if fields.contains "span" then parts else ("span", span) :: parts)
  | .arr items => .arr (items.map (spanned span))
  | value => value

/-- #1282. `let _` binds nothing in a body with finite binders, too. The names
after it keep their slots. -/
@[test] def discarded_values_take_no_name_in_a_finite_template : IO Unit := do
  let p ← Scratch.empty "finite binder discards"
  p.writePackage "ops" (OPS.replace "let h: Hom<M,X,Z>" "let _ = g; let _ = f == f; let h: Hom<M,X,Z>") ""
  let app ← chain "use ops::combine as after;
        fn main() -> Int { if after(C::rightId, C::up) == C::up { 42 } else { 1 } }"
  p.writePackage "app" app DEP
  expect! (← p.checkBuildAndRun MANIFEST) == exits 42
  p.writePackage "ops" (OPS.replace "if g == g" "let _ = g; if _ == g") ""
  discard <| expectCode (← p.checkManifest MANIFEST) "E_NAME"

/-- Replaces `slot`, keeping its source span on every new node. -/
def forge (slot : Place) (with' : Json) : IO Unit := do
  slot.set (spanned (← slot["span"].get) with')

@[test] def the_finite_profile_rejects_type_const_higher_rank_and_runtime_model_binders : IO Unit := do
  let p ← Scratch.empty "finite binder profile"
  let ops := fun (extra : String) =>
    s!"{OPS}
            pub indexed finite Tag \{ a; }
            pub fn pick<M: Small>(b: Bool) -> Bool \{ b }
            pub fn plain(b: Bool) -> Bool \{ b }
            pub fn run(g: Fn<Bool, Bool>, b: Bool) -> Bool \{ g(b) }
            {extra}"
  let combine := fun (indices : String) =>
    s!"fn main() -> Int \{ if ops::combine::<{indices}>(C::rightId, C::up) == C::up \{ 0 } else \{ 1 } }"
  -- Each excluded form fails public checking: general type parameters,
  -- computed static arguments, binder-quantified or template function values,
  -- and models chosen by runtime values or by an expected result.
  for (extra, main, code) in #[
    ("pub fn ident<T: Type>(x: Int) -> Int { x }", "", "E_TYPE"),
    ("pub fn ident<T>(x: T) -> T { x }", "", "E_PARSE"),
    ("pub fn ident<M: Tag>(b: Bool) -> Bool { b }", "", "E_CATEGORY"),
    ("pub fn width<const N: Nat>(x: Int) -> Int { x }", "", "E_PARSE"),
    ("", combine "C, Obj::lo, Obj::hi, Obj::hi + Obj::lo", "E_PARSE"),
    ("", combine "C, Obj::lo, Obj::hi, ids(Obj::hi)", "E_PARSE"),
    ("pub fn twice(g: Fn<M: Small>(Bool) -> Bool, b: Bool) -> Bool { b }", "", "E_UNSUPPORTED"),
    ("pub fn twice(g: fn<M: Small>(Bool) -> Bool, b: Bool) -> Bool { b }", "", "E_PARSE"),
    ("", "fn main() -> Int { if ops::run(ops::pick, true) { 0 } else { 1 } }", "E_TYPE"),
    ("", "fn main() -> Int { let f = ops::combine; 0 }", "E_TYPE"),
    ("", combine "if true { C } else { C }, Obj::lo, Obj::hi, Obj::hi", "E_PARSE"),
    ("", "fn main() -> Int { let m = C; 0 }", "E_TYPE"),
    ("pub fn named<M: Small>(b: Bool) -> Bool { let m = M; b }", "", "E_NAME"),
    ("", "fn main() -> Int { let b: Bool = ops::pick(true); if b { 0 } else { 1 } }", "E_TYPE")] do
    p.writePackage "ops" (ops extra) ""
    let main := if main.isEmpty then "fn main() -> Int { 0 }" else main
    p.writePackage "app" (← chain main) DEP
    let stderr ← expectCode (← p.checkManifest MANIFEST) code
    expect! !stderr.contains "panicked", s!"{extra} {main}: {stderr}"
  -- The kernel rejects the same forms in a frontend-independent request.
  p.writePackage "ops" (ops "") ""
  p.writePackage "app" (← chain "fn main() -> Int {
                let b = true;
                let f: Fn<Bool, Bool> = ops::plain;
                let picked = f(b) && ops::pick::<C>(b);
                if picked && ops::combine::<C, Obj::lo, Obj::hi, Obj::hi>(C::rightId, C::up) == C::up { 42 } else { 1 }
            }") DEP
  let wire ← p.captured MANIFEST currentProtocol
  for mode in #["check", "check-entry"] do
    expect! (← kernel wire mode)["ok"] == true, mode
  let cases : Array (String × (Place → IO Unit) × String) :=
      #[
        ("type binder",
         fun w => do
           (← template w "pick")["finite_binders"][0].set (json% {"kind": "type", "name": "M"}),
         "E_PROTOCOL"),
        ("Type schema", fun w => do
           forge (← template w "pick")["finite_binders"][0]["schema"] (json% {"path": ["Type"]}), "E_NAME"),
        ("carrier schema", fun w => do
           forge (← template w "pick")["finite_binders"][0]["schema"] (json% {"path": ["Tag"]}), "E_CATEGORY"),
        ("binder as a value type",
         fun w => do (← template w "pick")["params"][0]["ty"]["name"].set (json% "M"),
         "E_PROTOCOL"),
        ("literal index", fun w => do
           forge (← (← finiteCall w "pick").must)["indices"][0] (json% {"kind": "integer", "value": "1"}), "E_PROTOCOL"),
        ("table as model", fun w => do
           forge (← (← finiteCall w "pick").must)["indices"][0] (json% {"path": ["ids"]}), "E_TYPE"),
        ("table as object", fun w => do
           forge (← (← finiteCall w "combine").must)["indices"][3] (json% {"path": ["ids"]}), "E_TYPE"),
        ("arrow as object", fun w => do
           forge (← (← finiteCall w "combine").must)["indices"][3] (json% {"path": ["Arr", "up"]}), "E_TYPE"),
        ("runtime model", fun w => do
           forge (← (← finiteCall w "pick").must)["indices"][0] (json% {"path": ["b"]}), "E_NAME"),
        ("runtime object", fun w => do
           forge (← (← finiteCall w "combine").must)["indices"][3] (json% {"path": ["b"]}), "E_TYPE"),
        ("branch model", fun w => do
           forge (← (← finiteCall w "pick").must)["indices"][0] (json% {"kind": "if", "condition": {"kind": "variable", "name": "b"}, "then_branch": {"statements": [], "result": {"kind": "variable", "name": "C"}}, "else_branch": {"statements": [], "result": {"kind": "variable", "name": "C"}}}), "E_PROTOCOL"),
        ("template as Fn value", fun w => do
           let main ← template w "main"
           main["body"]["statements"][1]["value"]["name"].set (json% "ops::pick"), "E_TYPE"),
        ("Fn value gains a binder", fun w => do
           let binders ← (← template w "pick")["finite_binders"].get
           (← template w "plain")["finite_binders"].set binders, "E_TYPE"),
        ("extra index", fun w => do
           let call ← (← finiteCall w "pick").must
           let first ← call["indices"][0].get
           call["indices"].push first, "E_ARITY")]
  for (name, edit, code) in cases do
    let forged ← Place.of wire
    edit forged
    for mode in #["check", "check-entry"] do
      let response ← kernel (← forged.get) mode
      expect! response["diagnostics"][0]["code"] == code, s!"{name} {mode}: {response.compress}"
      assertWireRejected response code

@[test] def finite_fn_specializations_admit_the_limit_and_reject_the_next_call_site : IO Unit := do
  let p ← Scratch.empty "finite specialization limit"
  -- Each template has one call site, so the program has exactly `count`
  -- finite specializations. Helpers keep every body under its let budget.
  let program := fun (count : Nat) => do
    let templates :=
        ((Array.range count).map (fun i => s!"fn p{i}<M: Small>(b: Bool) -> Bool \{ b }")).joined
            "\n"
    let helpers := ((Array.range ((count + 63) / 64)).map (fun h =>
                  let lets := String.join ((Array.range' (h * 64) (min count (h * 64 + 64) - h * 64)).map (fun i => s!"let r{i} = p{i}::<C>(b);")).toList
                  s!"fn h{h}(b: Bool) -> Bool \{ {lets} b }")).joined "\n"
    let calls :=
        ((Array.range ((count + 63) / 64)).map (fun h => s!"h{h}(true)")).joined " && "
    return (← CHAIN).replace "fn main() -> Int { 0 }"
            s!"{templates}\n{helpers}\nfn main() -> Int \{ if {calls} \{ 0 } else \{ 1 } }"
  p.writePackage "app" (← program 4096) ""
  success (← p.checkManifest MANIFEST)
  p.writePackage "app" (← program 4097) ""
  let stderr ← expectCode (← p.checkManifest MANIFEST) "E_LIMIT"
  expect! stderr.contains "finite fn specialization limit exceeded", stderr

end Vastitas.Test.FiniteBinders
