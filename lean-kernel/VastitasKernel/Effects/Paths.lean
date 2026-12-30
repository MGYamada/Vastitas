import VastitasKernel.Effects.Bytes

set_option autoImplicit false

namespace VastitasKernel.Effects.Audit

def pathOperation (infer : Infer) (t : Tok) (args : Array Expr) : M Value := do
  let name := t.text
  if name == "PathBuf::new" || name == "OsString::new" then
    arity args 0 t
    return emit (if name == "PathBuf::new" then .pathBuf else .osString) (.vector .u8)
  arity args 1 t
  let e := args[0]!
  if name == "OsStr::from_bytes" then
    let v ← infer e (some .bytes)
    return {v with ty := .osStr}
  if name == "OsString::from_vec" then
    let v ← infer e (some (.vec .u8))
    return {v with ty := .osString}
  if name == ".into_vec" || name == ".into_os_string" then
    let v ← infer e (some (if name == ".into_vec" then .osString else .pathBuf))
    return {v with ty := if name == ".into_vec" then .vec .u8 else .osString}
  let v ← if name == "PathBuf::from" || name == "OsString::from" then infer e none
    else inspectValue infer e
  let bad := problem "E_TYPE" s!"{name} does not accept {v.ty.display}" t.span
  unless v.ty.pathLike do throw bad
  let view := fun ty => do
    let origin ← sourceLoan e v
    pure {v with ty, loan := origin}
  let owned := fun ty => emit ty (.text .copyBytes) #[v.term]
  match name with
  | "Path::new" => view .path
  | "OsStr::new" => view .osStr
  | "PathBuf::from" =>
    if v.ty == .osString || v.ty == .pathBuf then return value .pathBuf v.term
    return owned .pathBuf
  | "OsString::from" =>
    if v.ty == .osString || v.ty == .pathBuf then return value .osString v.term
    return owned .osString
  | ".as_path" =>
    unless v.ty == .pathBuf do throw bad
    view .path
  | ".as_os_str" =>
    if v.ty.text then throw bad
    view .osStr
  | ".to_path_buf" =>
    unless v.ty == .path || v.ty == .pathBuf do throw bad
    return owned .pathBuf
  | ".to_os_string" =>
    unless v.ty == .osStr || v.ty == .osString do throw bad
    return owned .osString
  | ".to_str" =>
    if v.ty.text then throw bad
    return {ty := .option .token, loan := ← sourceLoan e v, term := .op (.text .asText) #[v.term]}
  | _ => throw bad

end VastitasKernel.Effects.Audit
