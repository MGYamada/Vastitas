import VastitasKernel.Effects.Paths

set_option autoImplicit false

namespace VastitasKernel.Effects.Audit

private def fileOp (ty : Ty) (code : FileOp) (args : Array Term) :=
  emit ty (.file code) args

private def fallible (ty : Ty) := Ty.result ty .ioError
private def number (n : Nat) : Term := .op (.scalar n) #[]
private def rawFile := Ty.handle .file false

private def flags : List String := [".read", ".write", ".append", ".truncate", ".create", ".create_new"]

private def options (bits : Nat) := fileOp .options .options #[number bits]

private def builder (infer : Infer) (e : Expr) (edit : Bool) : M Value := do
  if let .atom name := e then
    let l ← find name
    requireAt (!edit || l.mutable) name.span "OpenOptions must be mutable" "E_BORROW"
  let v ← inspectValue infer e
  requireAt (v.ty == .options || v.ty == .optionsRef) e.head.span "expected OpenOptions" "E_TYPE"
  return {v with loan := ← sourceLoan e v}

private def changeFlag (infer : Infer) (t : Tok) (args : Array Expr) (temp : Option Value := none) : M Value := do
  arity args 2 t
  let v ← match temp with | some v => pure v | none => builder infer args[0]! true
  let before := (← get).reserved
  let held ← sourceLoan args[0]! v
  if let some h := held then modify fun s => {s with reserved := h.origin :: before}
  let b ← infer args[1]! (some .bool)
  modify fun s => {s with reserved := before}
  let bit := 1 <<< flags.idxOf t.text
  let next ← held.mapM fun h => do
    invalidate h.origin
    loan h.origin
  return {fileOp .optionsRef .option #[v.term,number bit,b.term] with loan := next}

private def openPath (ctx : Context) (infer : Infer) (t : Tok) (args : Array Expr) : M Value := do
  requireFs ctx t.span
  let named := t.text == ".open"
  arity args (if named then 2 else 1) t
  let opts ← if named then builder infer args[0]! false else
    pure (options (if t.text == "File::open" then 1 else if t.text == "File::create" then 26 else 35))
  let path ← pathArg infer args.back! true
  valid opts t.span
  return fileOp (fallible rawFile) .open #[opts.term,path.term]

private def wholeFile (ctx : Context) (infer : Infer) (t : Tok) (args : Array Expr) : M Value := do
  requireFs ctx t.span
  arity args (if t.text == "_fs_write" then 2 else 1) t
  let path ← pathArg infer args[0]!
  if t.text == "_fs_read" then return fileOp (fallible (.vec .u8)) .fsRead #[path.term]
  if t.text == "_fs_read_to_string" then return fileOp (fallible .string) .fsReadToString #[path.term]
  let bytes ← infer args[1]! (some .bytes)
  valid path t.span
  return fileOp (fallible .unit) .fsWrite #[path.term,bytes.term]

private def makeBuffer (infer : Infer) (t : Tok) (args : Array Expr) : M Value := do
  let explicit := t.text.endsWith "::with_capacity"
  arity args (if explicit then 2 else 1) t
  let capacity ← if explicit then do pure (← infer args[0]! (some .usize)).term
                 else pure (number 8192)
  let file ← infer args.back! (some rawFile)
  if t.text.startsWith "BufReader" then
    return fileOp (.handle .reader false) .reader #[capacity,file.term]
  return fileOp (.handle .writer false) .writer #[capacity,file.term]

private def inner (infer : Infer) (t : Tok) (args : Array Expr) : M Value := do
  arity args 1 t
  let v ← if t.text == ".error" then inspectValue infer args[0]! else infer args[0]! none
  match t.text, v.ty with
  | ".into_inner", .handle .reader false => return fileOp rawFile .innerReader #[v.term]
  | ".into_inner", .handle .writer false =>
    return fileOp (.result rawFile .intoInnerError) .innerWriter #[v.term]
  | ".into_inner", .intoInnerError => return fileOp (.handle .writer false) .recoverWriter #[v.term]
  | ".error", .intoInnerError =>
    return {fileOp .ioErrorRef .innerError #[v.term] with loan := ← sourceLoan args[0]! v}
  | ".into_error", .intoInnerError => return fileOp .ioError .innerError #[v.term]
  | _, _ => throw (problem "E_TYPE" s!"{t.text} does not accept {v.ty.display}" t.span)

private def copyFiles (ctx : Context) (t : Tok) (args : Array Expr) : M Value := do
  arity args 2 t
  let before := (← get).reserved
  let (src, _, a) ← fileReceiver ctx args[0]! true
  let (dst, _, b) ← fileReceiver ctx args[1]! true
  requireAt (src != .writer && dst != .reader) t.span "copy expects a reader and a writer" "E_TYPE"
  modify fun s => {s with reserved := before}
  return fileOp (fallible .u64) .copy #[a,b]

private def method (ctx : Context) (infer : Infer) (t : Tok) (args : Array Expr)
    (temp : Option Value := none) : M Value := do
  let name := t.text
  let nullary := [".flush",".stream_position",".rewind",".fill_buf",".buffer",".capacity"].contains name
  arity args (if nullary then 1 else if name == ".read_until" then 3 else 2) t
  let before := (← get).reserved
  let shared := name == ".buffer" || name == ".capacity"
  let (kind, origin, file) ← if args[0]! matches .atom _ | .call {text := "&mut", ..} .. then do
      let (kind, origin, term) ← fileReceiver ctx args[0]! false shared
      pure (kind, some origin, term)
    else do
      let value ← match temp with | some v => pure v | none => infer args[0]! none
      let .handle kind false := value.ty | throw (problem "E_TYPE" "expected a file or file buffer" t.span)
      pure (kind, none, value.term)
  let bad := problem "E_TYPE" s!"{kind.display} does not support {name}" t.span
  if [".write",".write_all",".flush"].contains name && kind == .reader then throw bad
  if name.startsWith ".read" && kind == .writer then throw bad
  if [".read_line",".read_until",".fill_buf",".consume"].contains name && kind != .reader then throw bad
  if [".capacity",".buffer"].contains name && kind == .file then throw bad
  let op := fun ty code => fileOp (fallible ty) code
  let v ← match name with
    | ".read" | ".read_exact" => do
      let b ← byteDestination ctx infer args[1]!
      if name == ".read" then pure (op .usize .read #[file,b.term])
      else pure (op .unit .readExact #[file,b.term])
    | ".write" | ".write_all" => do
      let b ← infer args[1]! (some .bytes)
      if name == ".write" then pure (op .usize .write #[file,b.term])
      else pure (op .unit .writeAll #[file,b.term])
    | ".read_to_end" | ".read_to_string" | ".read_line" | ".read_until" => do
      let text := name == ".read_to_string" || name == ".read_line"
      let mut operands := #[file]
      if name == ".read_until" then operands := operands.push (← infer args[1]! (some .u8)).term
      let dst ← destination ctx args.back! true (if text then .mutString else .mutVec)
      invalidate (.cell dst.slot)
      let code := if name == ".read_until" then FileOp.readUntil else if name == ".read_line" then .readLine
        else if text then .readToString else .readToEnd
      pure (op .usize code (operands.push (.localVar dst.slot)))
    | ".seek" => do pure (op .u64 .seek #[file,(← infer args[1]! (some .seekFrom)).term])
    | ".seek_relative" => do pure (op .unit .seekRelative #[file,(← infer args[1]! (some .i64)).term])
    | ".rewind" => pure (op .unit .rewind #[file])
    | ".stream_position" => pure (op .u64 .position #[file])
    | ".flush" => pure (op .unit .flush #[file])
    | ".capacity" => pure (fileOp .usize .capacity #[file])
    | ".consume" => do pure (fileOp .unit .consume #[file,(← infer args[1]! (some .usize)).term])
    | ".fill_buf" | ".buffer" => do
      let v := if name == ".buffer" then fileOp .bytes .buffer #[file] else op .bytes .fillBuf #[file]
      let some owner := origin | throw (problem "E_BORROW" "name the owner of this buffer" t.span)
      pure {v with loan := some (← loan owner)}
    | _ => throw bad
  modify fun s => {s with reserved := before}
  return v

def fileOperation (ctx : Context) (infer : Infer) (t : Tok) (args : Array Expr) : M (Option Value) := do
  match t.text with
  | "_fs_read" | "_fs_read_to_string" | "_fs_write" => some <$> wholeFile ctx infer t args
  | "File::open" | "File::create" | "File::create_new" | ".open" => some <$> openPath ctx infer t args
  | "File::options" | "OpenOptions::new" =>
    arity args 0 t
    return some (options 0)
  | "BufReader::new" | "BufReader::with_capacity" | "BufWriter::new" | "BufWriter::with_capacity" =>
    some <$> makeBuffer infer t args
  | "SeekFrom::Start" | "SeekFrom::Current" | "SeekFrom::End" =>
    arity args 1 t
    let (tag,ty) ← Ty.seekFrom.variant t
    return some (emit .seekFrom (.box tag) #[(← infer args[0]! ty).term])
  | ".append" | ".truncate" | ".create" | ".create_new" => some <$> changeFlag infer t args
  | ".read" | ".write" =>
    arity args 2 t
    if let .atom n := args[0]! then
      if (← find n).ty.handleKind?.isSome then return some (← method ctx infer t args)
      return some (← changeFlag infer t args)
    if args[0]!.head.text == "&mut" then return some (← method ctx infer t args)
    let temp ← infer args[0]! none
    if temp.ty == .options || temp.ty == .optionsRef then
      return some (← changeFlag infer t args temp)
    some <$> method ctx infer t args temp
  | ".read_exact" | ".write_all" | ".read_to_end" | ".read_to_string" | ".read_line" | ".read_until"
  | ".flush" | ".seek" | ".stream_position" | ".rewind" | ".seek_relative"
  | ".fill_buf" | ".consume" | ".buffer" | ".capacity" => some <$> method ctx infer t args
  | ".into_inner" | ".error" | ".into_error" => some <$> inner infer t args
  | "copy" => some <$> copyFiles ctx t args
  | _ => return none

end VastitasKernel.Effects.Audit
