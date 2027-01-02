import cli.Frontend.Modules
import cli.Frontend.Surface

/-! The items of a file with macros or IO that the ordinary grammar reads
too. The kernel checks a function of such a file on one of two routes: from
its tokens, with the macros and the IO forms, or from the ordinary table of
the module, like a function of an ordinary module. This file proposes the
functions for the table: each function without a macro invocation and
without an IO form that the ordinary parser reads. The kernel takes from the
proposal each function that names a declaration of the token route, and reads
it from its tokens. -/
namespace Vastitas.Frontend.Surface

/-- An item of a file with macros or IO. -/
private structure Item where
  /-- The first token: `pub` or the keyword. -/
  first : Nat
  keyword : Nat
  /-- The index after the last token. -/
  stop : Nat
  /-- The name that the item declares or binds. -/
  name : String
  /-- A function with an effect contract `!{…}`. -/
  contract : Bool := false

/-- The items of a file, with the bounds that the kernel finds for them. An
item that is no `fn`, `macro`, `use` or `mod name;` ends the reading: the
kernel refuses the file. -/
private def items (t : Array Macro.Entry) : Option (Array Item) := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < t.size do
    let j := if t[i]!.token.value == "pub" then i+1 else i
    let some head := t[j]? | return none
    match head.token.value with
    | "mod" =>
      unless j+2 < t.size && t[j+2]!.token.value == ";" do return none
      out := out.push { first := i, keyword := j, stop := j+3, name := t[j+1]!.token.value }
      i := j+3
    | "use" =>
      let mut k := j+1
      while k < t.size && t[k]!.token.value != ";" do k := k+1
      if k ≥ t.size then return none
      out := out.push { first := i, keyword := j, stop := k+1, name := t[k-1]!.token.value }
      i := k+1
    | "fn" | "macro" =>
      let mut k := j+1
      while k < t.size && t[k]!.token.value != "{" do k := k+1
      if k ≥ t.size then return none
      let contract := head.token.value == "fn" && t[k-1]!.token.value == "!"
      if contract then
        k := t[k]!.next
        unless k < t.size && t[k]!.token.value == "{" do return none
      let stop := t[k]!.next
      unless j+1 < t.size && stop ≤ t.size && stop > k do return none
      out := out.push { first := i, keyword := j, stop, name := t[j+1]!.token.value, contract }
      i := stop
    | _ => return none
  return some out

/-- What the ordinary grammar reads of a file with macros or IO. -/
structure Shared where
  /-- The text of the file with blanks for every other item: the `mod name;`
  items, the proposed functions and the `use` items, each at its place. -/
  source : Source
  /-- The number of proposed functions. -/
  functions : Nat := 0
  /-- The number of `use` items in the text. -/
  imports : Nat := 0
  /-- The proposed functions that the kernel keeps for sure: no name in such
  a function can mean a declaration of the token route. -/
  sure : Std.HashSet String := {}

/-- Names that mean an operation of the token route where the module does
not declare them: the operations without an import, and the names of the
library modules with IO inside those modules. -/
private def operations : List String :=
  ["pure", "bind", "Ok", "Err", "Some", "None", "get", "len",
   "show", "println", "read", "read_vec", "read_token", "next_token", "read_token_into",
   "next_token_into", "flush", "StdIO", "StdIn", "StdOut", "StdErr", "IOError", "ErrorKind", "from_fn",
   "Read", "Write", "Seek", "SeekFrom", "BufRead", "BufReader", "BufWriter", "IntoInnerError", "copy",
   "File", "OpenOptions", "recover", "unwrap_or", "Result", "Path", "PathBuf", "OsStr", "OsString",
   "OsStrExt", "OsStringExt", "byte_len", "scalar_len", "is_boundary", "slice", "from_bytes", "as_bytes",
   "UTF8Error", "String", "Vec", "Option"]

/-- A function with a form that the ordinary grammar alone has, which that
grammar cannot read in a program without a manifest: the checker of macros
and IO does not have the form, and its error would not name the cause. -/
private def needsManifest (subject form : String) (place : Token) : Diagnostic :=
  ⟨"E_UNSUPPORTED", s!"a function with {form} {subject} requires manifest mode; " ++
    "put the source in a package and run `vastitas check --manifest-path Vastitas.toml`", place.span⟩

/-- The form of a function that the checker of macros and IO does not have,
with its place: a loop, a finite binder or a type `Fn<…>`. `inner` holds the
tokens of the function from `fn`. -/
private def ordinaryForm (tokens : Array Token) : Option (String × Token) := Id.run do
  -- The tokens between the parentheses of a macro call are tokens of the
  -- grammar of macros and IO: a word `while` there is no loop of the function.
  let mut inner : Array Token := #[]
  let mut depth := 0
  for x in tokens, i in [:tokens.size] do
    if depth > 0 then
      if x.kind == .symbol then
        if ["(", "[", "{"].contains x.value then depth := depth + 1
        if [")", "]", "}"].contains x.value then depth := depth - 1
      if depth > 0 then continue
    else if x.kind == .symbol && x.value == "(" && i ≥ 2 && tokens[i - 1]!.value == "!" &&
        tokens[i - 2]!.kind == .name && !reserved tokens[i - 2]!.value then
      depth := 1
    inner := inner.push x
  let mut previous := ""
  for x in inner do
    if x.kind == .name && ["while", "loop"].contains x.value && !["::", "."].contains previous then
      return some (s!"`{x.value}`", x)
    previous := x.value
  if let some t := inner[2]? then
    if t.value == "<" then return some ("a finite binder", t)
  for x in inner, i in [:inner.size] do
    if x.kind == .name && x.value == "Fn" && i > 0 && [":", "->"].contains inner[i - 1]!.value &&
        inner[i + 1]?.any (·.value == "<") then
      return some ("an `Fn` type", x)
  return none

/-- The names whose paths of one more name both grammars have:
`ErrorKind::Name`, the kind of an IO error, and `IOError::Name`, a
constructor of one. -/
private def errorOwners : List String := ["ErrorKind", "IOError"]

/-- Whether `inner` has a path other than `ErrorKind::Name` and
`IOError::Name`, which both grammars have. -/
private def foreignPath (inner : Array Token) : Bool :=
  (List.range inner.size).any fun i =>
    inner[i]!.value == "::" &&
      !(i > 0 && errorOwners.contains inner[i - 1]!.value && !(i > 1 && inner[i - 2]!.value == "::") &&
        inner[i + 1]?.any (·.kind == .name) && !inner[i + 2]?.any (·.value == "::"))

/-- Whether `inner` has a path that begins with one of `heads`. -/
private def pathFrom (heads : List String) (inner : Array Token) : Bool :=
  (List.range inner.size).any fun i =>
    inner[i]!.kind == .name && heads.contains inner[i]!.value && inner[i + 1]?.any (·.value == "::") &&
      !(i > 0 && inner[i - 1]!.value == "::")

/-- The names of a function with the tokens `inner` that can mean a
declaration of its module, and whether the function has a path that can lead
elsewhere. `self::name` is the declaration `name` of the module. A name that
the function binds as a parameter, with `let` or with `for` means that
binding. Nothing of the module has a name of `owners`, which are among
`ErrorKind` and `IOError`: `ErrorKind::Name` is then the kind of an IO error
and `IOError::Name` a constructor of one, and such a path leads nowhere. -/
private def moduleNames (inner : Array Token) (owners : List String := []) : Array String × Bool := Id.run do
  let mut bound : Std.HashSet String := {}
  for x in inner, i in [:inner.size] do
    if x.kind != .name || i == 0 then continue
    let previous := inner[i - 1]!.value
    if ["let", "mut", "for"].contains previous ||
        (["(", ","].contains previous && inner[i + 1]?.any (·.value == ":")) then
      bound := bound.insert x.value
  let mut names := #[]
  let mut path := false
  -- Whether the token `i` is the `::` of `ErrorKind::Name` or of
  -- `IOError::Name`.
  let kind := fun (i : Nat) => i > 0 && inner[i]!.value == "::" && owners.contains inner[i - 1]!.value &&
    !(i > 1 && inner[i - 2]!.value == "::") && inner[i + 1]?.any (·.kind == .name) &&
    !inner[i + 2]?.any (·.value == "::")
  for x in inner, i in [:inner.size] do
    if x.value == "::" then
      let own := i > 0 && inner[i - 1]!.value == "self" && !(i > 1 && inner[i - 2]!.value == "::") &&
        inner[i + 1]?.any (·.kind == .name) && !inner[i + 2]?.any (·.value == "::")
      unless own || kind i do path := true
    else if x.kind == .name then
      let member := i > 1 && inner[i - 1]!.value == "::" && inner[i - 2]!.value == "self"
      -- The name of a kind or of a constructor is no name of the module.
      if i > 0 && kind (i - 1) then continue
      if member || !bound.contains x.value then names := names.push x.value
  return (names, path)

/-- Whether a file has an item that the grammar of a unit without a manifest
and without dependencies does not read: a `use` or a `mod`. -/
def foreignItems (file : File) : Bool :=
  match file.surface with
  | some part => match items part.tokens with
    | some all => all.any fun item => ["use", "mod"].contains part.tokens[item.keyword]!.token.value
    | none => false
  | none => false

/-- The proposal of a file. `package` is the grammar of the module: a unit
without a manifest and without dependencies has neither `use` nor `pub`, and
`foreign` tells that a file of that unit has a `use` or a `mod`. The files
of a unit without a manifest share one scope and are modules of their own in
the tables. So `single` leaves out a function with a path from the root or
from a parent there, and `parts`, for a unit of several files, leaves out
every function.

A function is proposed when it has no effect contract, no macro invocation
and no IO form, and the ordinary parser reads it as one function with a
body. A function with a loop, a finite binder or an `Fn` type has no other
reading, so the error of the ordinary parser is the error of the file, and
so is a form of the program that keeps the function from the ordinary
grammar. The entry `main`
is a function like the others. A `use` item is in the text when a proposed
function can use it or when it is `pub`: a module of the ordinary grammar
can then name it.

The kernel keeps a proposed function unless one of its paths means a
declaration of the token route. `sure` holds the functions where no name can:
each name is neither a macro nor a function outside the proposal, nor a name
that a `use` item binds, nor an operation of the token route that the
function does not bind, nor part of a path other than `self::name`; and the
same holds for the proposed functions that it names. -/
def shared (limits : Limits) (file : File) (names : Names) (package : Bool) (single := false)
    (parts := false) (foreign := false) : Except Diagnostic Shared := do
  let plain : Shared := { source := headers file }
  let some part := file.surface | return plain
  let t := part.tokens
  let some all := items t | return plain
  let keyword := fun (item : Item) => t[item.keyword]!.token.value
  let mut counts : Std.HashMap String Nat := {}
  for item in all do counts := counts.insert item.name (counts.getD item.name 0 + 1)
  let choice := chooser file.toSource names
  let raw := file.text.toUTF8
  let mut bytes := ByteArray.mk <| raw.data.map fun b => if b == 10 then 10 else 32
  let copy := fun (bytes : ByteArray) (item : Item) =>
    let start := t[item.first]!.token.span.start - file.offset
    let stop := t[item.stop - 1]!.token.span.stop - file.offset
    raw.copySlice start bytes start (stop - start)
  let mut functions := 0
  -- The proposed functions, by name, with the names in each.
  let mut proposed : Std.HashMap String (Array String × Bool) := {}
  for item in all do
    if keyword item == "mod" && !foreign then bytes := copy bytes item
    unless keyword item == "fn" do continue
    let isPublic := item.first != item.keyword
    if item.contract then continue
    let head := t[item.keyword]!.token
    let last := t[item.stop - 1]!.token
    let inner := (t.extract item.keyword item.stop).map (·.token)
    -- A function with macros or IO has no loop, no finite binder and no
    -- `Fn` type. The ordinary parser alone reads a function with one of
    -- these forms, with the options, the vectors of integers and the `match`
    -- that both grammars have.
    let only := ordinaryForm inner
    if choice head last.span.stop only.isNone != .indexed then continue
    -- The forms of a program without a manifest that keep a function from
    -- the ordinary grammar.
    let kept : Option String :=
      if parts then some "in a program with `--lib`, `--dep` and macros or IO"
      else if foreign then some "beside a `use` or `mod` item and macros or IO"
      else if !package && isPublic then some "and `pub` visibility beside macros or IO"
      else if !package && foreignPath inner then some "and a path beside macros or IO"
      else if single && pathFrom ["package", "super"] inner then
        some "and a path from `package` or `super` beside macros or IO"
      else none
    if let some subject := kept then
      if let some (form, place) := only then throw (needsManifest subject form place)
      continue
    let parsed : Except Diagnostic Function := do
      let (token, next) ← lex file.toSource ⟨head.span.start - file.offset, head.span.line, head.span.column⟩
      let cursor : Cursor := { file := file.toSource, token, next, limits, package, entry := false,
                               macros := only.isSome }
      match (Parser.functionDecl isPublic).run cursor with
      | .error d _ => throw d
      | .ok (.body f _) _ =>
        unless f.span.stop == last.span.stop do
          throw ⟨"E_PARSE", "expected the end of the function", f.span⟩
        return f
      | .ok _ _ => throw ⟨"E_PARSE", "expected a function with a body", head.span⟩
    match parsed with
    -- The diagnostic of the only parser that can read the function is the
    -- error of the file.
    | .error d => if only.isSome then throw d
    | .ok f =>
      if f.entry == .direct && f.observations.isEmpty && f.requires.isEmpty && !f.name.contains "::" then
        bytes := copy bytes item
        functions := functions + 1
        -- Nothing of the module has the name: no item of the file and no
        -- dependency.
        let free := fun (name : String) => !counts.contains name && !names.dependencies.contains name
        let (inside, path) := moduleNames inner (if only.isSome then errorOwners.filter free else [])
        -- The kernel keeps such a function with the constructors of an option
        -- and of a result, the reads of a vector and the methods of a string,
        -- and with the error types and the string type where nothing of the
        -- module has their names.
        let inside := if only.isSome then
            inside.filter fun x =>
              !["Some", "None", "Option", "Ok", "Err", "Result", "Vec", "len", "get", "byte_len", "scalar_len",
                "is_boundary"].contains x &&
              !(["ErrorKind", "UTF8Error", "IOError", "String"].contains x && free x)
          else inside
        proposed := proposed.insert item.name (inside, path)
  if foreign then return plain
  -- A function is not sure when a name in it can mean a declaration of the
  -- token route, and then no function that names it is sure.
  let mut sure : Std.HashSet String := {}
  let mut users : Std.HashMap String (Array String) := {}
  let mut work : Array String := #[]
  for (name, (inside, path)) in proposed do
    let direct := path || inside.any fun x => x.startsWith "__" || operations.contains x ||
      (counts.contains x && !proposed.contains x && !all.any fun item => keyword item == "mod" && item.name == x)
    if direct || name == "main" then work := work.push name else sure := sure.insert name
    for x in inside do
      if x != name && proposed.contains x then users := users.insert x ((users.getD x #[]).push name)
  let mut next := 0
  while next < work.size do
    for user in users.getD work[next]! #[] do
      if sure.contains user then
        sure := sure.erase user
        work := work.push user
    next := next + 1
  let mut imports := 0
  for item in all do
    if keyword item == "use" && (functions > 0 || item.first != item.keyword) then
      bytes := copy bytes item
      imports := imports + 1
  return { source := { file.toSource with text := String.fromUTF8! bytes }, functions, imports, sure }

/-- A module of a file with macros or IO has imports and functions in its
table, and no other declaration. -/
private def plainModule (m : Module) (functions : Nat) : Bool :=
  m.functions.size == functions && m.resources.isEmpty && m.generics.isEmpty && m.methods.isEmpty &&
    m.indexed.isEmpty && m.abstracts.isEmpty && m.subtypes.isEmpty && m.contracts.isEmpty &&
    m.grants.isEmpty && m.delegations.isEmpty && m.transfers.isEmpty && m.contributions.isEmpty &&
    m.assembly.isNone && m.functions.all fun f => f.entry == .direct && f.observations.isEmpty

/-- Parse one file with macros or IO as a module of a package: its `mod
name;` items, and the functions and imports of its proposal. When the
ordinary grammar does not read the proposal as such a module, the module has
its `mod name;` items alone, and the kernel reads every function from the
tokens. -/
def parseShared (limits : Limits) (file : File) (names : Names) (path : Array String) (isPublic : Bool)
    (declaration : Option Span) (remaining : Nat) (single := false) : Except Diagnostic Parsed := do
  let proposal ← shared limits file names true single
  let plain := parseModule limits (headers file) path isPublic declaration remaining
  if proposal.functions == 0 && proposal.imports == 0 then return ← plain
  match parseModule limits proposal.source path isPublic declaration remaining (proposal := true) with
  | .error _ => plain
  | .ok parsed =>
    match parsed.modules with
    | #[m] =>
      if plainModule m proposal.functions && m.imports.size == proposal.imports then
        return { parsed with modules := #[{ m with tokens := true }] }
      plain
    | _ => plain

/-- The one module of a unit without a manifest and without dependencies,
whose files have macros or IO: the functions of their proposals. -/
def parseFlatShared (limits : Limits) (files : Array File) (names : Names) : Except Diagnostic Module := do
  let empty : Module := { span := {}, tokens := true }
  let mut declarations : Declarations := {}
  let mut functions := 0
  -- The files share their imports, which the grammar of the unit does not
  -- read: a function of any file could use one.
  let foreign := files.any foreignItems
  let proposals ← files.mapM fun file => shared limits file names false (foreign := foreign)
  if foreign then return empty
  for proposal in proposals do
    functions := functions + proposal.functions
    if proposal.functions == 0 then continue
    match Parser.parseFile limits proposal.source declarations (macros := true) with
    | .ok next => declarations := next
    | .error _ => return empty
  if functions == 0 then return empty
  match group declarations.functions (proposal := true) with
  | .ok m =>
    if plainModule m functions && declarations.abstracts.isEmpty && declarations.subtypes.isEmpty then
      return { m with tokens := true }
    return empty
  | .error _ => return empty

end Vastitas.Frontend.Surface
