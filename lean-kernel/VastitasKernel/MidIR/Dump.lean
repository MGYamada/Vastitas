import VastitasKernel.MidIR.PackageLink

set_option autoImplicit false

/-! A bounded, versioned dump of a MidIR module in either phase (#750).

`print` writes one canonical JSON document: its format, version and phase, and
the complete module with its revision, declarations, primitives, packages and
functions. `parse` reads a document of the expected phase back, rejects any
text that is not exactly the canonical print of the module it reads, and
validates that module again. The text and its nesting are bounded before the
parser runs. A dump has no acceptance
authority: no emitter takes a parsed module, and only the checked lowering of
a request produces the modules that the LLVM preview uses. -/
namespace VastitasKernel.MidIR.Dump

open Lean VastitasKernel.Indexed

/-- The format name and version that every dump carries. -/
def format : String := "vastitas-midir"
def version : Nat := 2

/-- The largest dump, in UTF-8 bytes, and its deepest nesting of arrays and
objects. A larger module has no dump. -/
def maxBytes : Nat := 64 * 1024 * 1024
def maxDepth : Nat := 512

/-- The most digits of the exponent of a number in a dump. -/
def maxExponentDigits : Nat := 4

/-- A rational is its reduced numerator and positive denominator. -/
instance : ToJson Rat := ⟨fun q => Json.mkObj [("num", toJson q.num), ("den", toJson q.den)]⟩
instance : FromJson Rat := ⟨fun json => do
  let num ← json.getObjValAs? Int "num"
  let den ← json.getObjValAs? Nat "den"
  let q := mkRat num den
  unless den != 0 && q.num == num && q.den == den do throw "a rational must be reduced"
  return q⟩

/-- A 32-bit word is its natural number below 2^32. -/
instance : ToJson UInt32 := ⟨fun n => toJson n.toNat⟩
instance : FromJson UInt32 := ⟨fun json => do
  let n ← json.getNat?
  unless n < UInt32.size do throw "a 32-bit word must be below 2^32"
  return n.toUInt32⟩

deriving instance ToJson, FromJson for VastitasKernel.BinaryFloat.Format
deriving instance ToJson, FromJson for VastitasKernel.Namespace.PackageId
deriving instance ToJson, FromJson for VastitasKernel.Namespace.Scope
deriving instance ToJson, FromJson for VastitasKernel.Namespace.Owner
deriving instance ToJson, FromJson for VastitasKernel.Indexed.ObjectType
deriving instance ToJson, FromJson for VastitasKernel.Indexed.GeometricSetting
deriving instance ToJson, FromJson for VastitasKernel.Indexed.CoefficientKind
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.SpaceOrigin
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Space
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Basis
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Capability
deriving instance ToJson, FromJson for VastitasKernel.AlgebraRuntime.Term
deriving instance ToJson, FromJson for VastitasKernel.AlgebraDeclarations.Construction
deriving instance ToJson, FromJson for VastitasKernel.AlgebraDeclarations.AffineData
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Phase
deriving instance ToJson, FromJson for VastitasKernel.Storage.Layout
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Verdict
deriving instance ToJson, FromJson for VastitasKernel.Storage.NumericalPolicy
deriving instance ToJson, FromJson for VastitasKernel.Storage.Diagonal
deriving instance ToJson, FromJson for VastitasKernel.Storage.DiagonalPair
deriving instance ToJson, FromJson for VastitasKernel.Storage.Scalar
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.MapOrigin
deriving instance ToJson, FromJson for VastitasKernel.AlgebraDeclarations.ExactField
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Representation
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Convention
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FunctorFields
deriving instance ToJson, FromJson for VastitasKernel.Indexed.SpectralCertificate
deriving instance ToJson, FromJson for VastitasKernel.Indexed.KleisliKind
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Measured
deriving instance ToJson, FromJson for VastitasKernel.Indexed.ExactConstruction
deriving instance ToJson, FromJson for VastitasKernel.GluingDeclarations.ProjectiveChart
deriving instance ToJson, FromJson for VastitasKernel.Indexed.MetricEvidence
deriving instance ToJson, FromJson for VastitasKernel.Indexed.GraphFields
deriving instance ToJson, FromJson for VastitasKernel.Indexed.MonadFields
deriving instance ToJson, FromJson for VastitasKernel.Indexed.IsoFields
deriving instance ToJson, FromJson for VastitasKernel.Indexed.AverageCertificate
deriving instance ToJson, FromJson for VastitasKernel.Indexed.DataPoint
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Parameter
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Constraint
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Variance
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FamilyRepresentation
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Family
deriving instance ToJson, FromJson for VastitasKernel.Indexed.CalibrationMethod
deriving instance ToJson, FromJson for VastitasKernel.Indexed.NatTransFields
deriving instance ToJson, FromJson for VastitasKernel.Indexed.ScaleMonomial
deriving instance ToJson, FromJson for VastitasKernel.Indexed.PhysicalGram
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Declaration
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Entry
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FunctionSource.Compiler.TargetName
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FunctionSource.Compiler.Key
deriving instance ToJson, FromJson for VastitasKernel.Indexed.EndoRef
deriving instance ToJson, FromJson for VastitasKernel.Indexed.SpectrumRef
deriving instance ToJson, FromJson for VastitasKernel.Indexed.SpectralInvariant
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Ref
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Comparison
deriving instance ToJson, FromJson for VastitasKernel.Storage.Access
deriving instance ToJson, FromJson for VastitasKernel.Storage.DiagonalAdjoint
deriving instance ToJson, FromJson for VastitasKernel.Storage.Source
deriving instance ToJson, FromJson for VastitasKernel.Storage.DiagonalScale
deriving instance ToJson, FromJson for VastitasKernel.Storage.Literal
deriving instance ToJson, FromJson for VastitasKernel.Storage.GemmMode
deriving instance ToJson, FromJson for VastitasKernel.Storage.Coefficient
deriving instance ToJson, FromJson for VastitasKernel.Storage.Gemm
deriving instance ToJson, FromJson for VastitasKernel.Storage.Tensor.Grouping
deriving instance ToJson, FromJson for VastitasKernel.Storage.CellAccess
deriving instance ToJson, FromJson for VastitasKernel.Storage.Action
deriving instance ToJson, FromJson for VastitasKernel.SmoothRuntime.PullbackMode
deriving instance ToJson, FromJson for VastitasKernel.AlgebraRuntime.Map
deriving instance ToJson, FromJson for VastitasKernel.Indexed.ObjectRef
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Index
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Application
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Core.Reverse.StepKind
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Core.Reverse.Step
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Core.Reverse.Site
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Core.Reverse.Seed
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Core.Reverse.Entry
deriving instance ToJson, FromJson for VastitasKernel.PairElem
deriving instance ToJson, FromJson for VastitasKernel.VecElem
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FiniteSort
deriving instance ToJson for VastitasKernel.MidIR.Ty

/-- The reader of a type. For a type that contains itself Lean derives a
`partial` reader, whose compiled code is not its definition. This reader has
the format and the answers of the derived one, and follows the options of a
type with the bound on the nesting of types, which the checker keeps for every
option type. -/
private def readTy : Nat → Json → Except String Ty
  | 0, _ => throw "type nesting exceeds the supported limit"
  | fuel + 1, json =>
    let fields (tag : String) (names : Array Name) : Except String (Array Json) :=
      Json.parseCtorFields json tag names.size (some names)
    match Json.getTag? json with
    | some "unit" => return .unit
    | some "bool" => return .bool
    | some "nat" => return .nat
    | some "int" => return .int
    | some "pair" => do return .pair (← fromJson? (← fields "pair" #[`element])[0]!)
    | some "real" => do return .real (← fromJson? (← fields "real" #[`format])[0]!)
    | some "complex" => do return .complex (← fromJson? (← fields "complex" #[`format])[0]!)
    | some "option" => do return .option (← readTy fuel (← fields "option" #[`payload])[0]!)
    | some "vec" => do return .vec (← fromJson? (← fields "vec" #[`element])[0]!)
    | some "result" => do
      let jsons ← fields "result" #[`value, `error]
      return .result (← readTy fuel jsons[0]!) (← readTy fuel jsons[1]!)
    | some "ioError" => return .ioError
    | some "string" => return .string
    | some "finite" => do return .finite (← fromJson? (← fields "finite" #[`carrier])[0]!)
    | some "indexed" => do return .indexed (← fromJson? (← fields "indexed" #[`application])[0]!)
    | some "object" => do
      let jsons ← fields "object" #[`type, `reference]
      return .object (← fromJson? jsons[0]!) (← fromJson? jsons[1]!)
    | some "package" => do return .package (← fromJson? (← fields "package" #[`application])[0]!)
    | some _ => throw "no inductive constructor matched"
    | none => throw "no inductive tag found"

instance : FromJson Ty := ⟨readTy Limits.typeNesting⟩
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Arithmetic
deriving instance ToJson, FromJson for VastitasKernel.IOFault
deriving instance ToJson, FromJson for VastitasKernel.IOPart
deriving instance ToJson, FromJson for VastitasKernel.MidIR.ExactOp
deriving instance ToJson, FromJson for VastitasKernel.ScalarMap
deriving instance ToJson, FromJson for VastitasKernel.MidIR.RealOp
deriving instance ToJson, FromJson for VastitasKernel.MidIR.OptionOp
deriving instance ToJson, FromJson for VastitasKernel.MidIR.VecOp
deriving instance ToJson, FromJson for VastitasKernel.MidIR.ResultOp
deriving instance ToJson, FromJson for VastitasKernel.MidIR.TextOp
deriving instance ToJson, FromJson for VastitasKernel.Storage.Loan
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.VectorOrigin
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Precision
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.VectorView
deriving instance ToJson, FromJson for VastitasKernel.Storage.Realization.Representation
deriving instance ToJson, FromJson for VastitasKernel.Storage.Realization.Descriptor
deriving instance ToJson, FromJson for VastitasKernel.Storage.Realization.Plan
deriving instance ToJson, FromJson for VastitasKernel.Storage.Tensor.View
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Evaluation
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.MapView
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Product
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Gram
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Involution
deriving instance ToJson, FromJson for VastitasKernel.Storage.Numerical.Metric
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Extent
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Layout
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Action
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Loan
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Numerical.Space
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Numerical.Basis
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Numerical.Map
deriving instance ToJson, FromJson for VastitasKernel.Storage.Shapes.Numerical.Product
deriving instance ToJson, FromJson for VastitasKernel.MidIR.StorageShaped.Effect
deriving instance ToJson, FromJson for VastitasKernel.MidIR.StorageNominal.TreeStep
deriving instance ToJson, FromJson for VastitasKernel.MidIR.StorageNominal.Meaning
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FiniteLookup
deriving instance ToJson, FromJson for VastitasKernel.Namespace.FunctionId
deriving instance ToJson, FromJson for VastitasKernel.MidIR.CallTarget

/-- The operations of both phases in one type. The phase of a dump decides
which of them may occur. -/
inductive OpcodeData where
  | unit
  | boolean (value : Bool)
  | natural (value : Nat)
  | exactOp (op : ExactOp)
  | integer (value : Int)
  | finiteTag (carrier : FiniteSort) (tag : String)
  | finiteOrdinal (carrier : FiniteSort) (ordinal : Nat)
  | lookupTag (site : FiniteLookup)
  | lookupOrdinal (site : FiniteLookup)
  | boolAnd
  | boolOr
  | boolNot
  | compare (kind : Comparison) (type : Ty)
  | call (target : CallTarget)
  | storage (actions : List Storage.Action) (meaning : Option StorageNominal.Meaning)
  | shaped (effect : StorageShaped.Effect)
  | transfer (scalar : Storage.Scalar) (slot : Nat) (reading : Bool)
  | primitive (declaration : DeclId) (operands : List Ty) (result : Ty)
  | pullback (entry : Core.Reverse.Entry) (target : CallTarget)
  | real (format : BinaryFloat.Format) (bits : Nat)
  | realOp (format : BinaryFloat.Format) (op : RealOp)
  | optionOp (payload : Ty) (op : OptionOp)
  | vecOp (element : VecElem) (op : VecOp)
  | resultOp (value error : Ty) (op : ResultOp)
  | text (value : String)
  | textOp (op : TextOp)
  | view (source : ObjectType) (before : Option Indexed.ObjectRef) (type : ObjectType) (after : Option Indexed.ObjectRef)
  | callWith (target : CallTarget) (substitution : List (Indexed.ObjectRef × Indexed.ObjectRef))
  | pack (application : Application) (type : ObjectType) (witness : Indexed.ObjectRef) (fields : List Application)
  | packageWitness (application : Application) (type : ObjectType) (brand : Nat)
  | packageField (application : Application) (type : ObjectType) (brand index : Nat) (field : Application)
  deriving ToJson, FromJson

def data {p : Phase} : Opcode p → OpcodeData
  | .unit => .unit
  | .boolean b => .boolean b
  | .natural n => .natural n
  | .exactOp op => .exactOp op
  | .integer n => .integer n
  | .finiteTag c t => .finiteTag c t
  | .finiteOrdinal c n => .finiteOrdinal c n
  | .lookupTag s => .lookupTag s
  | .lookupOrdinal s => .lookupOrdinal s
  | .boolAnd => .boolAnd
  | .boolOr => .boolOr
  | .boolNot => .boolNot
  | .compare k t => .compare k t
  | .call t => .call t
  | .storage s m => .storage s m
  | .shaped e => .shaped e
  | .transfer s i reading => .transfer s i reading
  | .primitive d o r => .primitive d o r
  | .pullback e t => .pullback e t
  | .real f bits => .real f bits
  | .realOp f op => .realOp f op
  | .optionOp t op => .optionOp t op
  | .vecOp e op => .vecOp e op
  | .resultOp v e op => .resultOp v e op
  | .text value => .text value
  | .textOp op => .textOp op
  | .view s b t a => .view s b t a
  | .callWith t s => .callWith t s
  | .pack a t w f => .pack a t w f
  | .packageWitness a t b => .packageWitness a t b
  | .packageField a t b i f => .packageField a t b i f

/-- The operation of a phase, if the phase admits it. -/
def opcode : (p : Phase) → OpcodeData → Option (Opcode p)
  | _, .unit => some .unit
  | _, .boolean b => some (.boolean b)
  | _, .natural n => some (.natural n)
  | _, .exactOp op => some (.exactOp op)
  | _, .integer n => some (.integer n)
  | .optimization, .finiteTag c t => some (.finiteTag c t)
  | .execution, .finiteOrdinal c n => some (.finiteOrdinal c n)
  | .optimization, .lookupTag s => some (.lookupTag s)
  | .execution, .lookupOrdinal s => some (.lookupOrdinal s)
  | _, .boolAnd => some .boolAnd
  | _, .boolOr => some .boolOr
  | _, .boolNot => some .boolNot
  | _, .compare k t => some (.compare k t)
  | _, .call t => some (.call t)
  | .optimization, .storage s m => some (.storage s m)
  | .optimization, .shaped e => some (.shaped e)
  | _, .transfer s i reading => some (.transfer s i reading)
  | _, .primitive d o r => some (.primitive d o r)
  | _, .pullback e t => some (.pullback e t)
  | _, .real f bits => some (.real f bits)
  | _, .realOp f op => some (.realOp f op)
  | _, .optionOp t op => some (.optionOp t op)
  | _, .vecOp e op => some (.vecOp e op)
  | _, .resultOp v e op => some (.resultOp v e op)
  | _, .text value => some (.text value)
  | _, .textOp op => some (.textOp op)
  | _, .view s b t a => some (.view s b t a)
  | _, .callWith t s => some (.callWith t s)
  | _, .pack a t w f => some (.pack a t w f)
  | _, .packageWitness a t b => some (.packageWitness a t b)
  | _, .packageField a t b i f => some (.packageField a t b i f)
  | _, _ => none

/-- Every operation reads back as itself in its own phase. -/
theorem opcode_data {p : Phase} (op : Opcode p) : opcode p (data op) = some op := by
  cases op <;> rfl

instance {p : Phase} : ToJson (Opcode p) := ⟨fun op => toJson (data op)⟩
instance {p : Phase} : FromJson (Opcode p) := ⟨fun json => do
  match opcode p (← fromJson? json) with
  | some op => return op
  | none => throw "the operation does not belong to this phase"⟩

deriving instance ToJson, FromJson for VastitasKernel.MidIR.Op
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Token
deriving instance ToJson, FromJson for VastitasKernel.MidIR.StorageEffects.Callee

/-- A constant word is a plain number. -/
instance {α : Type} [ToJson α] : ToJson (StorageEffects.Argument α) := ⟨fun
  | .constant n => toJson n
  | .extent x => Json.mkObj [("extent", toJson x)]⟩
instance {α : Type} [FromJson α] : FromJson (StorageEffects.Argument α) := ⟨fun json =>
  match json with
  | .num _ => return .constant (← fromJson? json)
  | _ => return .extent (← json.getObjValAs? α "extent")⟩

deriving instance ToJson, FromJson for VastitasKernel.MidIR.StorageEffects.SourcePlace
deriving instance ToJson, FromJson for VastitasKernel.MidIR.StorageEffects.Site
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Refusal
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Edge
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Terminator
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Block
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Function
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FrameRef
deriving instance ToJson, FromJson for VastitasKernel.Indexed.BranchRef
deriving instance ToJson, FromJson for VastitasKernel.Indexed.AverageRef
deriving instance ToJson, FromJson for VastitasKernel.Indexed.RelativeRef
deriving instance ToJson, FromJson for VastitasKernel.Indexed.PrimitiveBinding
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Core.NamedPrimitive
deriving instance ToJson, FromJson for VastitasKernel.Indexed.BoundIndex
deriving instance ToJson, FromJson for VastitasKernel.Indexed.BoundApplication
deriving instance ToJson, FromJson for VastitasKernel.Indexed.PackageShape
deriving instance ToJson, FromJson for VastitasKernel.Indexed.Core.NamedPackage
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Module

def phaseName : Phase → String
  | .optimization => "optimization"
  | .execution => "execution"

/-- The deepest nesting of arrays and objects in a JSON text stays within
`limit`. Brackets inside strings do not count. -/
def depthWithin (text : String) (limit : Nat) : Bool := Id.run do
  let mut depth := 0
  let mut inString := false
  let mut escaped := false
  for b in text.toUTF8 do
    if inString then
      if escaped then escaped := false
      else if b == 92 then escaped := true
      else if b == 34 then inString := false
    else if b == 34 then inString := true
    else if b == 91 || b == 123 then
      depth := depth + 1
      if depth > limit then return false
    else if b == 93 || b == 125 then depth := depth - 1
  return true

/-- Every number of a JSON text has at most a negative exponent of at most
`maxExponentDigits` digits. The JSON parser multiplies a mantissa out by a
nonnegative exponent before any later check could reject the text, as
`WireScan` explains. A canonical dump writes only integers and the negative
exponents of the decimal fractions of its revision. An exponent follows a
digit, so the letters of `true` and `false` and the text of strings are no
exponent. -/
def exponentsWithin (text : String) : Bool := Id.run do
  let bytes := text.toUTF8
  let isDigit (b : UInt8) := 48 ≤ b && b ≤ 57
  let mut inString := false
  let mut escaped := false
  let mut previous : UInt8 := 0
  for i in [0:bytes.size] do
    let b := bytes[i]!
    if inString then
      if escaped then escaped := false
      else if b == 92 then escaped := true
      else if b == 34 then inString := false
    else if b == 34 then inString := true
    else if (b == 101 || b == 69) && isDigit previous then
      unless bytes[i + 1]? == some 45 do return false
      let mut digits := 0
      for j in [i + 2:i + 3 + maxExponentDigits] do
        match bytes[j]? with
        | some d => if isDigit d then digits := digits + 1 else break
        | none => break
      unless 0 < digits && digits ≤ maxExponentDigits do return false
    previous := b
  return true

/-- The canonical dump of a module, or `none` beyond the bounds. -/
def print {p : Phase} (m : Module p) : Option String :=
  let text := (Json.mkObj [("format", format), ("version", version), ("phase", phaseName p),
    ("module", toJson m)]).compress
  if text.utf8ByteSize ≤ maxBytes && depthWithin text maxDepth then some text else none

/-- Read a dump of phase `p`. The text must be within the bounds of size,
nesting and exponents before it is parsed. It must name this format, version
and phase, decode to a module that passes its check again, and be exactly the
canonical print of that module. -/
def parse (p : Phase) (text : String) : Option (Module p) := do
  guard (text.utf8ByteSize ≤ maxBytes && depthWithin text maxDepth && exponentsWithin text)
  let json ← (Json.parse text).toOption
  guard (json.getObjValD "format" == toJson format && json.getObjValD "version" == toJson version &&
    json.getObjValD "phase" == toJson (phaseName p))
  let m : Module p ← (fromJson? (json.getObjValD "module")).toOption
  guard m.valid
  guard (print m == some text)
  return m

/-- Two modules agree on every field. -/
def same {p : Phase} (a b : Module p) : Bool :=
  a.revision == b.revision && decide (a.env = b.env) && decide (a.functions = b.functions) &&
    a.entry == b.entry && decide (a.primitives = b.primitives) &&
    decide (a.packages = b.packages)

/-- The dump of a valid module reads back as the same module. -/
def roundTrips {p : Phase} (m : Module p) : Option String := do
  let text ← print m
  let back ← parse p text
  guard (same m back)
  return text

end VastitasKernel.MidIR.Dump
