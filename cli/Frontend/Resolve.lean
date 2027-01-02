import cli.Frontend.Families

/-! Lexical resolution before kernel checking. A single undo log covers
blocks, branches and lambdas. Lambda frames distinguish capture from a
missing name. Only direct calls between concrete functions add graph edges. -/
namespace Vastitas.Frontend.Resolve

private structure Globals where
  functions : Std.HashMap String Nat := {}
  generics : Std.HashMap String Span := {}
  abstracts : Std.HashMap String Span := {}

private structure Local where
  first : Nat
  last : Nat

private structure Scope where
  frame : Nat := 0
  locals : Std.HashMap String Local := {}
  log : Array (String × Option Local) := #[]

private def Scope.contains (s : Scope) (name : String) : Bool :=
  s.locals[name]?.any (·.last == s.frame)

private def Scope.enclosing (s : Scope) (name : String) : Bool :=
  s.locals[name]?.any (·.first < s.frame)

private def Scope.push (s : Scope) (name : String) : Scope :=
  let old := s.locals[name]?
  let first := old.map (·.first) |>.getD s.frame
  { s with locals := s.locals.insert name ⟨first, s.frame⟩, log := s.log.push (name, old) }

/-- Also restore shadowed names after an error, so later diagnostics in
the enclosing scope do not depend on the failed binding. -/
private def Scope.truncate (s : Scope) (mark : Nat) : Scope := Id.run do
  let mut { frame, locals, log } := s
  while log.size > mark do
    let (name, old) := log.back!
    log := log.pop
    locals := match old with
      | some value => locals.insert name value
      | none => locals.erase name
  return ⟨frame, locals, log⟩

private structure State where
  scope : Scope := {}
  calls : Array Nat := #[]
  errors : Array Diagnostic := #[]

private abbrev M := StateM State

-- Materialize the size *before* the nested computation. A deferred
-- `scope.log.size` keeps the old array alive across every inner push,
-- forcing a copy of the entire enclosing log on each lambda parameter.
@[noinline] private def markScope : M Nat := return (← get).scope.log.size

private def report (e : Diagnostic) : M Unit :=
  modify fun s => { s with errors := s.errors.push e }

private def bindName (g : Globals) (name : String) (span : Span) : M Unit := do
  if g.functions.contains name || g.generics.contains name || g.abstracts.contains name then
    report ⟨"E_SHADOW", s!"binding `{name}` shadows a callable; use a distinct name", span⟩
  if (← get).scope.enclosing name then
    report ⟨"E_SHADOW", s!"binding `{name}` shadows an enclosing binding; use a distinct name", span⟩
  if (← get).scope.contains name then
    report ⟨"E_DUPLICATE", s!"binding `{name}` already exists in this scope; shadowing is not supported", span⟩
  modify fun s => { s with scope := s.scope.push name }

private def capture (name : String) (span : Span) (endpoint := false) : Diagnostic :=
  let what := if endpoint then "endpoint " else ""
  ⟨"E_CAPTURE", s!"independent lambda cannot capture {what}`{name}`; pass it as an explicit parameter", span⟩

private def index (i : Index) (span : Span) : M Unit := do
  let .name name := i | return
  if name.startsWith "__vastitas_" then report (privateName span)
  else unless (← get).scope.contains name do
    if (← get).scope.enclosing name then report (capture name span true)
    else report ⟨"E_NAME", s!"unknown endpoint object `{name}`; dependent types can refer only to earlier bindings", span⟩

private partial def ty (t : Ty) (span : Span) : M Unit := do
  match t with
  | .function params result =>
    for p in params do ty p span
    ty result span
  | .point target source | .morphism source target =>
    index target span
    index source span
  | _ => pure ()

private def parameters (g : Globals) (params : Array Param) (result : Ty) (span : Span) : M Unit := do
  for param in params do
    ty param.ty param.span
    bindName g param.name param.span
  ty result span

private def strip (name pre : String) : String :=
  match name.dropPrefix? pre with
  | some rest => rest.toString
  | none => name

/-- The variable of an assignment is a local binding. The kernel checks that
it is mutable. -/
private def assigned (g : Globals) (name : String) (span : Span) : M Unit := do
  if (← get).scope.contains name then return
  if (← get).scope.enclosing name then report (capture name span)
  else if g.functions.contains name || g.generics.contains name then
    report ⟨"E_TYPE", s!"cannot assign to the function `{name}`", span⟩
  else report ⟨"E_NAME", s!"unknown variable `{name}`; declare it with `let mut {name} = …;`", span⟩

private def exactOp (name : String) := exactOperators.contains (strip name "std::operator::")

private def variableName (g : Globals) (name : String) (span : Span) (ringPosition : Bool) : M Unit := do
  let declared := strip name "self::"
  if name.startsWith "__vastitas_" then report (privateName span)
  else if ringPosition && !(← get).scope.enclosing name then
    -- The kernel selects the marker of the checked compatibility profile.
    return
  else if ring name then
    report ⟨"E_RING", s!"`{name}` is a coefficient-ring marker, usable only in Affine or Base", span⟩
  else unless (← get).scope.contains name || g.functions.contains declared ||
      g.generics.contains declared || exactOp name do
    if (← get).scope.enclosing name then report (capture name span)
    -- `None` is the option without a value where nothing declares the name,
    -- `ErrorKind::Name` is the kind of an IO error and `IOError::Name` a
    -- constructor of one. The kernel reads the name after the `::`.
    else unless name == "None" || name.startsWith "ErrorKind::" || name.startsWith "IOError::" do
      report ⟨"E_NAME", s!"unknown value `{name}`", span⟩

/-- The file of `stdlib/src/arithmetic/` and the module of `std::arithmetic`
that define a function. `IndexedFunctionBodies.lean` has the same names for the
packages; `tests/usability.lean` compares both with the files. -/
def arithmeticLibrary (name : String) : Option (String × String) :=
  if ["int_add", "int_sub", "int_mul", "int_neg", "int_abs", "int_min", "int_max"].contains name then
    some ("int.vast", "integers")
  else if ["nat_add", "nat_sub", "nat_mul", "nat_min", "nat_max", "nat_to_int"].contains name then
    some ("nat.vast", "naturals")
  else none

private def arithmeticHelp (name : String) : String :=
  match arithmeticLibrary name with
  | none => ""
  | some (file, module) =>
    let builtin := if name == "nat_to_int" then "; the builtin conversion is int(...)" else ""
    s!"; help: {name} is defined by the arithmetic standard library (add `--lib stdlib/src/arithmetic/{file}`, or import `std::arithmetic::{module}::{name}` in a package){builtin}"

private def call (g : Globals) (name : String) (span : Span) (edges : Bool) : M Unit := do
  let declared := strip name "self::"
  if name.startsWith "__vastitas_" then report (privateName span)
  else if let some target := g.functions[declared]? then
    if edges then modify fun s => { s with calls := s.calls.push target }
  else if (← get).scope.contains name then return
  else if (← get).scope.enclosing name then report (capture name span)
  -- `Some` makes an option, `Ok` and `Err` make a result, and `len` and `get`
  -- read a vector, where nothing declares the name. `IOError::Name(e)` makes
  -- an IO error, and the kernel reads the name of the constructor.
  else unless g.generics.contains declared || builtins.contains name || exactOp name ||
      ["Some", "Ok", "Err", "len", "get"].contains name || name.startsWith "IOError::" do
    let hint := match name with
      | "dimension" => "; note: the dimension of a vector or affine space is `dim(…)`, and physical dimensions are `nature::dimension`"
      | _ => arithmeticHelp name
    report ⟨"E_NAME", s!"unknown function `{name}`; calls require a declared function family or supported builtin{hint}", span⟩

mutual
  private partial def block (g : Globals) (b : Block) (edges : Bool) : M Unit := do
    let mark ← markScope
    for stmt in b.statements do
      match stmt.kind with
      | .bind (.localName name annotation isMutable) value =>
        if let some t := annotation then ty t stmt.span
        expr g value edges false
        -- `let _` binds nothing.
        unless name == "_" && !isMutable do bindName g name stmt.span
      | .bind (.unpack scheme point) value =>
        expr g value edges false
        bindName g scheme stmt.span
        bindName g point stmt.span
      | .bind (.unpackFields ..) _ => pure () -- only in packages
      | .assign name value =>
        assigned g name { stmt.span with stop := stmt.span.start + name.utf8ByteSize }
        expr g value edges false
      | .choose condition yes no =>
        expr g condition edges false
        block g yes edges
        if let some no := no then block g no edges
      | .range name first last _ body =>
        expr g first edges false
        expr g last edges false
        let mark ← markScope
        -- `_` binds nothing.
        unless name == "_" do bindName g name stmt.span
        block g body edges
        modify fun s => { s with scope := s.scope.truncate mark }
      | .whileLoop condition body =>
        expr g condition edges false
        block g body edges
      | .loop body => block g body edges
      | .leave value => if let some value := value then expr g value edges false
      | .next => pure ()
    expr g b.result edges false
    modify fun s => { s with scope := s.scope.truncate mark }

  private partial def expr (g : Globals) (e : Expr) (edges ringPosition : Bool) : M Unit := do
    match e.kind with
    | .integer .. | .floating .. | .text .. | .boolean .. | .unit => pure ()
    -- The kernel reads the names of a macro call.
    | .macroCall _ => pure ()
    | .finiteLookup .. | .indexedPack .. => pure () -- only in packages
    | .variable name => variableName g name e.span ringPosition
    | .call name args =>
      call g name e.span edges
      for arg in args, i in [:args.size] do
        expr g arg edges (i == 0 && (name == "Affine" || name == "Base"))
    | .invoke callee args =>
      expr g callee edges false
      for arg in args do expr g arg edges false
    | .finiteCall _ _ args => for arg in args do expr g arg edges false
    | .lambda params result body =>
      let mark ← markScope
      modify fun s => { s with scope.frame := s.scope.frame + 1 }
      parameters g params result e.span
      block g body false
      modify fun s => { s with scope := { s.scope.truncate mark with frame := s.scope.frame - 1 } }
    | .unary _ operand | .propagate operand => expr g operand edges false
    | .binary _ left right | .pack left right =>
      expr g left edges false
      expr g right edges false
    | .conditional condition yes no =>
      expr g condition edges false
      block g yes edges
      block g no edges
    | .block body | .loop body => block g body edges
    | .choice subject patterns values =>
      expr g subject edges false
      for pattern in patterns, value in values do
        let mark ← markScope
        for (name, span) in pattern.bindings do bindName g name span
        expr g value edges false
        modify fun s => { s with scope := s.scope.truncate mark }
    | .vector items => for item in items do expr g item edges false
    | .index value index =>
      expr g value edges false
      expr g index edges false
    | .method _ receiver args =>
      expr g receiver edges false
      for arg in args do expr g arg edges false
end

/-- DFS on explicit frames. A call chain may be much deeper than an
expression. Only a back edge to the current path denotes a cycle. -/
private def recursion (fs : Array Function) (calls : Array (Array Nat)) : Option Diagnostic := Id.run do
  let mut marks := Array.replicate fs.size 0
  let mut pending : Array (Nat × Nat) := #[]
  for root in [:fs.size] do
    if marks[root]! != 0 then continue
    marks := marks.set! root 1
    pending := pending.push (root, 0)
    while !pending.isEmpty do
      let (current, edge) := pending.back!
      if let some target := calls[current]![edge]? then
        pending := pending.set! (pending.size-1) (current, edge+1)
        if marks[target]! == 1 then
          let mut path := ""
          for (id, _) in pending do
            if id == target || !path.isEmpty then path := path ++ s!"`{fs[id]!.name}` → "
          let fn := fs[target]!
          return some ⟨"E_RECURSION", s!"recursive call cycle {path}`{fn.name}` is not supported", fn.span⟩
        if marks[target]! == 0 then
          marks := marks.set! target 1
          pending := pending.push (target, 0)
      else
        marks := marks.set! current 2
        pending := pending.pop
  return none

private def duplicate (earlier : Option Span) (span : Span) (message : String) : M Unit := do
  if let some first := earlier then
    report ⟨"E_DUPLICATE", message, if first.start > span.start then first else span⟩

private def globals (m : Module) : M Globals := do
  let mut fs : Std.HashMap String Nat := {}
  let mut gs : Std.HashMap String Span := {}
  let mut ts : Std.HashMap String Span := {}
  for f in m.functions, i in [:m.functions.size] do
    if !f.binders.isEmpty && f.params.any (fun p => p.ty matches .function ..) then continue
    if fs.contains f.name then
      report ⟨"E_DUPLICATE", s!"function `{f.name}` is defined more than once", f.span⟩
    fs := fs.insert f.name i
  for header in m.generics do
    let name := header.name
    let earlier := gs[name]? <|> fs[name]?.map (fun i => m.functions[i]!.span)
    duplicate earlier header.span s!"callable `{name}` is defined more than once"
    gs := gs.insertIfNew name header.span
    if name == "main" then
      report ⟨"E_MAIN", "the entrypoint requires a single concrete `fn main() -> Int` body", header.span⟩
  for decl in m.abstracts do
    let name := decl.name
    let earlier := ts[name]? <|> gs[name]? <|> fs[name]?.map (fun i => m.functions[i]!.span)
    duplicate earlier decl.span s!"declaration `{name}` is defined more than once"
    ts := ts.insertIfNew name decl.span
  return ⟨fs, gs, ts⟩

private def resetScope : M Unit := modify fun s => { s with scope := {} }

private def resolve (m : Module) : M Unit := do
  let g ← globals m
  let mut inferred : Std.HashMap String Nat := {}
  for header in m.generics do
    if header.domain.isNone then inferred := inferred.insert header.name header.params.size
    for (name, span) in header.params do bindName g name span
    resetScope
  let mut calls := #[]
  for f in m.functions do
    parameters g f.params f.result f.span
    match f.entry with
    | .fromFn out err | .callback out err =>
      -- An inline callback is a closed function. Its builder parameters
      -- remain visible for capture and shadowing diagnostics only.
      let outer := (← get).scope
      if f.entry matches .fromFn .. then
        modify fun s => { s with scope.frame := s.scope.frame + 1 }
      for name in [out, err].filterMap id do bindName g name f.span
      block g f.body true
      modify fun s => { s with scope := outer }
    | _ => block g f.body true
    for group in f.plan.groups do
      for k in group.continuations do
        if k.parts != #["pure"] && k.parts != #["StdIO", "pure"] then
          call g (joined k.parts) k.span true
    calls := calls.push (← get).calls
    modify fun s => { s with calls := #[], scope := {} }
  let mut signatures : Std.HashSet (String × Array String × Array String) := {}
  for f in m.methods do
    if let some arity := inferred[f.name]? then
      if arity != f.params.size then
        report ⟨"E_ARITY", s!"methods of `{f.name}` must have the same arity", f.span⟩
      let selectors := f.params.filterMap fun p =>
        match p.ty with
        | .named name => some name
        | _ => none
      let key := (f.name, selectors, f.requires.mergeSort)
      if signatures.contains key then
        report ⟨"E_DUPLICATE", s!"duplicate method signature for `{f.name}`", f.span⟩
      signatures := signatures.insert key
    unless g.generics.contains f.name do
      report ⟨"E_NAME", s!"method `{f.name}` requires a declared function family of the same name", f.span⟩
    for p in f.params do bindName g p.name p.span
    -- Only the kernel can determine edges between specialized instances.
    block g f.body false
    resetScope
  for c in m.contracts do
    unless g.generics.contains c.name do
      report ⟨"E_NAME", s!"contract `{c.name}` requires a declared function family", c.span⟩
    for p in c.params do bindName g p.name p.span
    resetScope
  if let some cycle := recursion m.functions calls then report cycle

def diagnostics (m : Module) : Array Diagnostic := ((resolve m).run {}).2.errors

end Vastitas.Frontend.Resolve

namespace Vastitas.Frontend

def parse (limits : Limits) (sources : Array Source) : Except (Array Diagnostic) Module := do
  let some first := sources[0]?
    | throw #[⟨"E_INPUT", "a compilation unit needs at least one source file", {}⟩]
  let mut declarations := {}
  for file in sources do
    declarations ← (Parser.parseFile limits file declarations).mapError fun e => #[e]
  let m ← (do
    uniqueMain declarations.functions
    let m ← group declarations.functions {} (Std.HashSet.ofArray (declarations.abstracts.map (·.name)))
    return { m with abstracts := declarations.abstracts, subtypes := declarations.subtypes }
    : Except Diagnostic Module).mapError fun e => #[e]
  let errors := Resolve.diagnostics m
  unless errors.isEmpty do throw errors
  for f in m.functions do
    if f.name == "main" && f.span.start > first.offset + first.text.utf8ByteSize then
      throw #[⟨"E_LIBRARY", "a --lib file cannot provide main; define the entrypoint in the input file", f.span⟩]
  return m

end Vastitas.Frontend
