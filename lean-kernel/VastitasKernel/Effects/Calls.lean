import VastitasKernel.Effects.Audit

set_option autoImplicit false

namespace VastitasKernel.Effects.Audit

def arity (args : Array Expr) (n : Nat) (name : Tok) : Check Unit :=
  requireAt (args.size == n) name.span s!"{name.text} expects {n} arguments" "E_ARITY"

private def continuation (ctx : Context) (expr : Expr) (arg : Ty) : Check (Nat × Procedure × Ty) := do
  let name := expr.head
  let some index := name.callee | throw (problem "E_FUNCTION" "expected a named continuation" name.span)
  let (decl, proc) ← signature ctx index name.span
  requireAt (decl.params.size == 1 && decl.params[0]!.ty == arg && !arg.capability)
    name.span s!"continuation must take exactly one {arg.display}" "E_FUNCTION"
  return (index, proc, decl.result)

/-- Streams are explicit call operands, checked against both declarations.
Only ordinary data and mutable destination cells survive at the ABI. -/
def call (ctx : Context) (infer : Infer) (site : Span) (n : Nat) (args : Array Expr) : M Value := do
  let (decl, proc) ← signature ctx n site
  arity args decl.params.size decl.name
  if decl.contract.fs then requireFs ctx site
  let mut operands := #[]
  let mut data : Array (Nat × Value) := #[]
  let mut cells := #[]
  let mut edited := #[]
  let before ← get
  for arg in args, p in decl.params, i in [:args.size] do
    match p.ty with
    | .stream kind =>
      streamArg ctx arg kind
      modify fun s => { s with streams := kind :: s.streams }
    | .handle k true =>
      let (kind, origin, term) ← fileReceiver ctx arg true
      requireAt (k == kind) arg.head.span s!"expected {p.ty.display}" "E_TYPE"
      operands := operands.push term
      data := data.push (i, {ty := p.ty, term, loan := some (← loan origin)})
    | .mutBytes =>
      let v ← byteDestination ctx infer arg
      let some source := v.loan | throw (problem "E_BORROW" "missing slice owner" site)
      requireAt (!(← get).reserved.contains source.origin) site "overlapping mutable slices" "E_BORROW"
      modify fun s => {s with reserved := source.origin :: s.reserved}
      edited := edited.push source.origin
      operands := operands.push v.term
      data := data.push (i,v)
    | .mutString | .mutVec =>
      let l ← destination ctx arg (decl.contract.writes.contains p.name.text) p.ty
      requireAt (!cells.contains l.slot) arg.head.span "aliased mutable destinations" "E_BORROW"
      modify fun s => { s with reserved := .cell l.slot :: s.reserved }
      cells := cells.push l.slot
      operands := operands.push (Term.localVar l.slot)
    | ty =>
      let fsPath := ctx.program.bodies[n]!.fsPath
      let v ← if ty == .path then pathArg infer arg fsPath
        else if ty == .bytes && fsPath && decl.name.text == "write" then contentsArg infer arg
        else infer arg ty
      operands := operands.push (if ty.ownsFile then .op (.box 0) #[v.term] else v.term)
      data := data.push (i, v)
      if ty.obligation then modify fun s => { s with pending := some ty }
  modify fun s => { s with pending := before.pending, reserved := before.reserved, streams := before.streams }
  -- Substitute caller bounds before leaving the callee's parameter scope.
  let mut effects : EffectBound := { streams := proc.effects.streams, fs := proc.effects.fs }
  for (i, v) in data do
    if proc.effects.sources.testBit i then effects := effects.union v.effects
    valid v site
    if proc.independent.contains i then independentOfInput v.loan site
    if let some l := v.loan then
      requireAt (v.ty == .mutBytes || !edited.contains l.origin) site
        "overlapping shared and mutable slices" "E_BORROW"
      if l.origin == .stdin && decl.contract.streams.contains .input then
        throw (problem "E_BORROW" "a live input token conflicts with the mutable input" site)
      if let .cell slot := l.origin then
        requireAt (!cells.contains slot) site "shared and mutable arguments overlap" "E_BORROW"
  if decl.contract.streams.contains .input then invalidate .stdin
  for slot in cells do invalidate (.cell slot)
  let source ← match proc.origin with
    | some (.parameter i) =>
      let some (_, value) := data.find? (·.1 == i)
        | throw (problem "E_BORROW" "missing owner of a returned borrow" site)
      pure value.loan
    | some .stdin => some <$> loan .stdin
    | some (.cell _) => throw (problem "E_BORROW" "a callee's local owner would escape" site)
    | none => pure none
  -- An action parameter may close over a loan even when its eventual
  -- result is owned. Keep it until the returned action is consumed.
  let mut sourceLoan := source
  for (_, v) in data do
    if v.ty.computation && decl.result.computation then
      if let some held := v.loan then
        requireAt (sourceLoan.all (·.origin == held.origin)) site
          "an action would combine unrelated loan lifetimes" "E_BORROW"
        sourceLoan := some held
  return { ty := decl.result, term := .op (.invoke n) operands, effects, loan := sourceLoan }

private def fromFn (ctx : Context) (infer : Infer) (name : Tok) (args : Array Expr) : M Value := do
  let some first := args[0]? | throw (problem "E_ARITY" "StdIO::from_fn needs a named function" name.span)
  let some i := first.head.callee | throw (problem "E_FUNCTION" "expected a named callback" first.head.span)
  let (fn, proc) ← signature ctx i name.span
  let data := fn.params.filter (fun p => !p.ty.capability)
  requireAt (!fn.params.any (fun p => p.ty.capability && !(p.ty matches .stream _)) && data.size ≤ 1 &&
    (data.isEmpty || fn.params.back?.map (·.name.text) == data.back?.map (·.name.text)))
    name.span "a callback takes zero or more streams and at most one final data parameter" "E_FUNCTION"
  arity args (data.size+1) name
  let mut captured := #[]
  let mut source := none
  if let some p := data[0]? then
    let v ← infer args[1]! p.ty
    requireAt (!p.ty.computation) p.name.span "an action cannot be stored in a callback" "E_EFFECT"
    if fn.contract.streams.contains .input || proc.independent.contains (fn.params.size-1) then
      independentOfInput v.loan name.span
    source := v.loan
    captured := #[if p.ty.ownsFile then .op (.box 0) #[v.term] else v.term]
  if proc.origin == some .stdin then source := some (← loan .stdin)
  -- The callback cannot receive an action as its data argument.
  let effects : EffectBound := { streams := merge fn.contract.streams proc.effects.streams,
                                 fs := fn.contract.fs || proc.effects.fs }
  return { ty := .action fn.result, term := .op (.fromFn i) captured, effects, loan := source }

private def bindAction (ctx : Context) (infer : Infer) (name : Tok) (args : Array Expr) : M Value := do
  arity args 2 name
  let input ← infer args[0]! none
  let .action t := input.ty | throw (problem "E_TYPE" "bind expects StdIO as its first argument" name.span)
  let cont := args[1]!
  if cont.head.callee.isNone && cont.head.text == "pure" then return input
  let (i, proc, result) ← continuation ctx cont t
  let .action _ := result | throw (problem "E_FUNCTION" "a bind continuation must return StdIO" cont.head.span)
  if proc.independent.contains 0 then independentOfInput input.loan cont.head.span
  let held ← match proc.origin with
    | some .stdin => some <$> loan .stdin
    | some (.parameter _) => pure input.loan
    | some (.cell _) => throw (problem "E_BORROW" "a continuation's owner would escape" name.span)
    | none => pure input.loan
  -- The sole continuation argument comes from the input. Its bound
  -- already includes the effects of any nested action passed on to it.
  let contract := ctx.program.bodies[i]!.decl.contract
  let effects := input.effects.union { streams := merge contract.streams proc.effects.streams,
                                       fs := contract.fs || proc.effects.fs }
  return { ty := result, term := .op (.bind i) #[input.term], effects, loan := held }

private def readInput (ctx : Context) (infer : Infer) (name : Tok) (args : Array Expr)
    (types : Array Ty) : M Value := do
  let s := name.text
  let batch := s == "read_vec"
  let into := s.endsWith "_into"
  let optional := s.startsWith "next_"
  let numeric := s == "read" || batch
  arity args (if batch || into then 2 else 1) name
  streamArg ctx args[0]! .input
  let mut operands := #[]
  let mut skip := false
  if batch then
    let streams := (← get).streams
    modify fun s => { s with streams := .input :: streams }
    let n ← infer args[1]! none
    modify fun s => { s with streams }
    requireAt (n.ty == .int || n.ty == .nat) name.span "expected an Int or Nat element count" "E_TYPE"
    operands := #[if n.ty == .nat then Term.op .cast #[n.term] else n.term]
    skip := args[1]!.head.text == "0"
  if into then
    let dst ← destination ctx args[1]! true
    invalidate (.cell dst.slot)
    operands := #[Term.localVar dst.slot]
  if !skip then invalidate .stdin
  if numeric then
    requireAt (types.size == 1 && (types[0]! == .int || types[0]! == .i64)) name.span
      "use read::<Int> or read::<I64> and the same types with read_vec" "E_TYPE"
    let t := types[0]!
    let result := if batch then Ty.vec t else t
    return emit (.result result .ioError) (.read (t == .i64) batch) operands
  let payload := if into then Ty.unit else Ty.token
  let result := if optional then Ty.option payload else payload
  let source ← if into then pure none else some <$> loan .stdin
  return { ty := .result result .ioError, term := .op (.token optional) operands, loan := source }

def output (ctx : Context) (infer : Infer) (name : Tok) (pieces : Array Piece)
    (args : Array Expr) : M Value := do
  discard (receiver ctx .output name.span)
  let values ← args.mapM (infer · none)
  let mut tags := #[]
  for v in values, arg in args do
    valid v arg.head.span
    let some tag := v.ty.formatTag
      | throw (problem "E_FORMAT" s!"cannot format {v.ty.display}" arg.head.span)
    tags := tags.push tag
  for p in pieces do
    if let .field i width binary site := p then
      let some v := values[i]? | throw (problem "E_FORMAT" "missing value" site)
      requireAt (v.ty.integer || (!binary && width == 0)) site
        "only integers support zero padding and binary" "E_FORMAT"
  return emit (.result .unit .ioError) (.line pieces tags) (values.map (·.term))

def io (ctx : Context) (infer : Infer) (name : Tok) (args : Array Expr) (types : Array Ty)
    (expected : Option Ty) : M (Option Value) := do
  match name.text with
  | "pure" =>
    arity args 1 name
    let v ← infer args[0]! (expected.bind Ty.element?)
    requireAt (!v.ty.capability) name.span "an action cannot capture a mutable reference" "E_EFFECT"
    return some { v with ty := .action v.ty, term := .op .pure #[v.term] }
  | "bind" => some <$> bindAction ctx infer name args
  | "from_fn" => some <$> fromFn ctx infer name args
  | "read" | "read_vec" | "read_token" | "next_token" | "read_token_into" | "next_token_into" =>
    some <$> readInput ctx infer name args types
  | "flush" =>
    arity args 1 name
    streamArg ctx args[0]! .output
    return some (emit (.result .unit .ioError) .flush)
  | "@show" =>
    arity args 3 name
    streamArg ctx args[0]! .err
    let v ← infer args[1]! none
    let label ← infer args[2]! (some .token)
    let some tag := v.ty.formatTag
      | throw (problem "E_FORMAT" s!"cannot display {v.ty.display}" name.span)
    return some { v with ty := .result v.ty .ioError, term := .op (.showValue tag) #[v.term, label.term] }
  | _ => return none

end VastitasKernel.Effects.Audit
