import VastitasKernel.MidIR.StorageEntry
import VastitasKernel.MidIR.Dump
import VastitasKernel.ResourceProtocol
import VastitasKernel.RegressionSupport
import VastitasKernel.LLVM.Census

set_option autoImplicit false

/-! Bounded, versioned MidIR dumps (#750).

The checked lowering of `tests/fixtures/reverse-midir.wire.json` holds
pullbacks, primitive operations and the declarations of a smooth program; a
storage entry holds the effects of a plan, and another one a nominal product.
Each module of either phase prints to one canonical document that reads back as
the same module. A reader rejects another phase, format or version, any text
that is not the canonical print, an operation of the other phase, a module that
fails its check, a rational that is not reduced, a
word beyond 32 bits, an option type beyond the nesting of types, a nesting beyond the bound and a number with a
nonnegative exponent, before the parser multiplies it out. `tests/midir_dump.lean`
round-trips the modules of every program that the LLVM preview accepts through
the kernel action `midir-dump`. The constructor census of that action reads
names only from printed constructors, never from string or character literals
or quoted names. This is an executable regression, not a proof. -/
namespace VastitasAlgebraTest.MidIRDumpRegression

open Lean VastitasKernel VastitasKernel.MidIR VastitasKernel.Indexed

private def json : Json :=
  (Json.parse (include_str "../../tests/fixtures/reverse-midir.wire.json")).toOption.getD .null

private def check := RegressionSupport.check "MidIR dump regression failed"

/-- Replace the first occurrence of `old` in `text`; `none` if there is none. -/
private def replaceOnce (text old new : String) : Option String :=
  match text.splitOn old with
  | before :: after@(_ :: _) => some (before ++ new ++ old.intercalate after)
  | _ => none

/-- Replace the header field that ends the canonical print: its version. -/
private def replaceVersion (text new : String) : Option String :=
  let suffix := "\"version\":2}"
  if text.endsWith suffix then some (String.ofList (text.toList.take (text.length - suffix.length)) ++ new)
  else none

/-- The text reads as no module of phase `p`. -/
private def rejected (p : Phase) (text : Option String) : Bool :=
  match text with
  | some text => (Dump.parse p text).isNone
  | none => false

/-- The text reads back as exactly `m`. -/
private def readsBack {p : Phase} (m : Module p) (text : String) : Bool :=
  (Dump.parse p text).any (Dump.same m)

#eval do
  let .ok accepted := ResourceSource.Wire.check json true
    | throw (IO.userError "reverse MidIR regression fixture was rejected")
  let some linked := PackageLink.link accepted | throw (IO.userError "the fixture has no MidIR module")
  let m := linked.opt
  let some exe := m.execute | throw (IO.userError "the fixture has no execution module")
  let (some opt, some exeText) := (Dump.print m, Dump.print exe)
    | throw (IO.userError "the fixture has no dump")
  check "both phases read back as the same program module" (readsBack m opt && readsBack exe exeText)
  check "the dump is deterministic" (Dump.print m == some opt && Dump.roundTrips m == some opt)
  check "the dump keeps the pullbacks and primitives" ((opt.splitOn "\"pullback\"").length > 5 &&
    (opt.splitOn "\"primitives\":[]").length == 1)
  check "another phase" (rejected .execution opt && rejected .optimization exeText)
  check "another version" (rejected .optimization (replaceVersion opt "\"version\":3}"))
  check "another format" (rejected .optimization (replaceOnce opt "vastitas-midir" "vastitas-core"))
  check "a text that is not the canonical print" (rejected .optimization (some (" " ++ opt)) &&
    rejected .optimization ((Json.parse opt).toOption.map Json.pretty))
  check "a truncated text" (rejected .optimization (some (String.ofList (opt.toList.dropLast))))
  check "a missing field" (rejected .optimization (replaceOnce opt "\"entry\":" "\"start\":"))
  let invalid (n : Module .optimization) := rejected .optimization (Dump.print n)
  check "a module that fails its check" (invalid { m with entry := some m.functions.size } &&
    invalid { m with functions := m.functions.reverse } && invalid { m with primitives := [] })
  check "a dump is no request" ((ResourceSource.Wire.check ((Json.parse opt).toOption.getD .null) true).toOption.isNone)

/-! An entry with the storage effects of a plan, and one with a nominal product. -/

private def owner (n : String) : DeclId := ⟨⟨⟨"/dump", "dump", "1"⟩, []⟩, n⟩
private def plan : List Storage.Statement :=
  [.action (.allocate 17 .f32 2), .action (.fill 17 (.f32 1)), .action (.drop 17)]
private def basis (brand dimension : Nat) : Storage.Numerical.Basis :=
  ⟨{ (default : Storage.Numerical.Space) with brand, dimension }, brand + 100, none⟩
private def mapView (name : Nat) (source target : Storage.Numerical.Basis) : Storage.Numerical.MapView :=
  { source, target, loan := { (default : Storage.Loan) with name }, precision := .binary64 }
private def maps : Storage.Numerical.Product :=
  { left := mapView 31 (basis 2 3) (basis 3 2), right := mapView 32 (basis 1 2) (basis 2 3),
    output := mapView 33 (basis 1 2) (basis 3 2) }
private def storageEntry (effects : List (Opcode .optimization)) : Function .optimization :=
  ⟨⟨owner "main"⟩, 0, ⟨0, []⟩, #[], .int,
    #[⟨#[], (effects.map (⟨·, []⟩)).toArray.push ⟨.integer 42, []⟩, .ret ⟨0⟩ ⟨0, effects.length⟩⟩]⟩
private def storageModule {p : Phase} (f : Function p) : Module p := ⟨.null, [], #[f], some 0, [], []⟩
private def effects : List (Opcode .optimization) :=
  [.storage [.allocate 17 .f32 2] none, .storage [.drop 17] none]
private def calls : List (StorageEffects.Site Storage.Symbol) :=
  [StorageEffects.Call.site ⟨.allocate, [0, 0, 2], []⟩, StorageEffects.Call.site ⟨.drop, [0], []⟩]

#eval do
  let planned := storageModule (storageEntry effects)
  let some performed := StorageEntry.Function.perform [] (storageEntry effects) calls
    | throw (IO.userError "the entry has no execution phase")
  let executed := storageModule performed
  let product := storageModule (storageEntry
    [.storage [.gemm (maps.request .overwrite .nativeFast)] (some (.product maps .overwrite .nativeFast))])
  let (some opt, some exe, some productText) := (Dump.print planned, Dump.print executed, Dump.print product)
    | throw (IO.userError "the storage entry has no dump")
  check "both phases of a storage entry read back as the same module"
    (readsBack planned opt && readsBack executed exe)
  check "a nominal product reads back with its bases" (readsBack product productText &&
    (productText.splitOn "\"product\"").length > 1)
  check "a storage operation in the execution phase" (rejected .execution
    (replaceOnce opt "\"phase\":\"optimization\"" "\"phase\":\"execution\""))
  check "an invoke in the optimization phase" (rejected .optimization
    (replaceOnce exe "\"phase\":\"execution\"" "\"phase\":\"optimization\""))
  check "each operation reads back only in its own phase"
    (Dump.opcode .execution (.storage [.drop 17] none) |>.isNone)

#eval do
  let rat (num : Int) (den : Nat) : Except String Rat := fromJson? (Json.mkObj [("num", num), ("den", den)])
  check "a reduced rational" (rat (-3) 4 |>.toOption |>.any (· == -3 / 4))
  check "a rational that is not reduced, or has no denominator" (!(rat 2 4).isOk && !(rat 1 0).isOk)
  check "a 32-bit word" ((fromJson? (toJson (UInt32.size - 1)) : Except String UInt32).isOk &&
    !(fromJson? (toJson UInt32.size) : Except String UInt32).isOk)
  let option (n : Nat) : MidIR.Ty := n.fold (fun _ _ type => .option type) (.pair .int)
  let reads (type : MidIR.Ty) := (fromJson? (toJson type) : Except String MidIR.Ty).toOption == some type
  let ty (text : String) : Except String MidIR.Ty := do fromJson? (← Json.parse text)
  check "an option type reads back to the limit of types"
    ([MidIR.Ty.unit, .bool, .nat, .int, .pair .nat, option 1, option 2, option (Limits.typeNesting - 1)].all reads &&
      !reads (option Limits.typeNesting))
  check "a vector type and an option of a vector read back"
    ([MidIR.Ty.vec .int, .option (.vec .int)].all reads &&
      (ty "{\"vec\":{\"element\":\"int\"}}").toOption == some (MidIR.Ty.vec .int) &&
      ["{\"vec\":{}}", "{\"vec\":\"int\"}", "{\"vec\":{\"element\":\"nat\"}}",
        "{\"vec\":{\"element\":\"int\"},\"pair\":{\"element\":\"nat\"}}", "\"vec\""].all
        fun text => !(ty text).isOk)
  check "a result type reads back with its two parts, to the limit of types"
    ([MidIR.Ty.result .int .nat, .result (.option (.vec .int)) (.pair .int),
        .result (option (Limits.typeNesting - 2)) .int, .result .nat (option (Limits.typeNesting - 2))].all reads &&
      !reads (.result (option (Limits.typeNesting - 1)) .int) &&
      !reads (.result .nat (option (Limits.typeNesting - 1))) &&
      (ty "{\"result\":{\"value\":\"int\",\"error\":\"nat\"}}").toOption == some (MidIR.Ty.result .int .nat) &&
      ["{\"result\":{}}", "{\"result\":{\"value\":\"int\"}}", "{\"result\":{\"error\":\"nat\"}}",
        "{\"result\":\"int\"}", "{\"result\":{\"value\":\"int\",\"error\":\"word\"}}",
        "{\"result\":{\"value\":\"int\",\"error\":\"nat\"},\"pair\":{\"element\":\"nat\"}}", "\"result\""].all
        fun text => !(ty text).isOk)
  check "the type of an IO error and the steps on one read back"
    ([MidIR.Ty.ioError, .option .ioError, .result .int .ioError, .result .ioError .ioError].all reads &&
      (ty "\"ioError\"").toOption == some MidIR.Ty.ioError &&
      ["\"IOError\"", "\"io_error\"", "\"fault\"", "{\"fault\":{\"tag\":\"os\"}}"].all
        (fun text => !(ty text).isOk) &&
      ((IOFault.all.map MidIR.ExactOp.fault ++ [MidIR.ExactOp.faultTag] ++
          IOPart.all.map MidIR.ExactOp.faultPart).all fun op =>
        (fromJson? (toJson op) : Except String MidIR.ExactOp).toOption == some op))
  check "the type of a string and the steps on one read back"
    ([MidIR.Ty.string, .option .string, .result .string .ioError, .result .int .string].all reads &&
      (ty "\"string\"").toOption == some MidIR.Ty.string &&
      ["\"String\"", "\"text\"", "\"str\"", "{\"text\":{\"value\":\"a\"}}"].all (fun text => !(ty text).isOk) &&
      ([MidIR.TextOp.bytes, .scalars, .boundary].all fun op =>
        (fromJson? (toJson op) : Except String MidIR.TextOp).toOption == some op) &&
      !(fromJson? (toJson "equal") : Except String MidIR.TextOp).isOk)
  check "a type has one tag and each field of its constructor"
    ((ty "{\"option\":{\"payload\":\"nat\"}}").toOption == some (MidIR.Ty.option .nat) &&
      ["{\"option\":{\"payload\":\"nat\"},\"pair\":{\"element\":\"nat\"}}", "{\"option\":{}}",
        "{\"option\":\"nat\"}", "{\"option\":{\"payload\":\"word\"}}", "\"option\"", "\"word\"", "3"].all
        fun text => !(ty text).isOk)
  let nested (n : Nat) := String.ofList (List.replicate n '[') ++ String.ofList (List.replicate n ']')
  check "the nesting bound" (Dump.depthWithin (nested Dump.maxDepth) Dump.maxDepth &&
    !Dump.depthWithin (nested (Dump.maxDepth + 1)) Dump.maxDepth)
  check "brackets in strings do not nest" (Dump.depthWithin ("[\"" ++ nested 600 ++ "\\\"\"]") 1)
  check "a nesting beyond the bound is not parsed" (rejected .optimization
    (some ("{\"module\":" ++ nested (Dump.maxDepth + 1) ++ "}")))
  check "a nonnegative exponent is not parsed" (["1e1000000000", "1E5", "1e+5", "2.5e0"].all fun n =>
    !Dump.exponentsWithin s!"\{\"version\":{n}}" && rejected .optimization (some s!"\{\"version\":{n}}"))
  check "a negative exponent within the bound" (Dump.exponentsWithin "[1.5e-3,7e-1234]" &&
    !Dump.exponentsWithin "[7e-12345]" && !Dump.exponentsWithin "[7e-]" && !Dump.exponentsWithin "[7e]")
  check "letters of literals and strings are no exponent" (Dump.exponentsWithin "[true,false,null,\"1e9\",\"9E\\\"1\"]")

#eval do
  let gemm := "VastitasKernel.Storage.Action.gemm"
  let fill := "VastitasKernel.Storage.Action.fill"
  check "the census reads printed constructors"
    (LLVM.Census.names s!"[{fill} 3, ({gemm} x)]" == [fill, gemm])
  check "a string literal is data" (LLVM.Census.names s!"\"{gemm}\" {fill}" == [fill])
  check "escapes stay inside the string"
    (LLVM.Census.names s!"\"a\\\" {gemm}\" {fill} \"\\\\\" {fill}" == [fill, fill])
  check "an escaped character literal opens no string"
    (LLVM.Census.names s!"'\\\"' {fill} \"{gemm}\"" == [fill])
  check "a quoted name is data" (LLVM.Census.names s!"`{gemm} {fill}" == [fill])
  check "a census reads the printed text of a value"
    (LLVM.Census.names (LLVM.Census.flat (some "VastitasKernel.Storage.Action.gemm", 'x')) == [])

end VastitasAlgebraTest.MidIRDumpRegression
