import VastitasKernel.MidIR.StorageFunction

set_option autoImplicit false

/-! A bounded, versioned dump of a MidIR module in either phase (#750).

`print` writes one canonical JSON document: its format, version, phase and
kind, and the complete module with its revision, declarations, primitives,
packages and functions. `parse` reads a document of the expected phase back, rejects any
text that is not exactly the canonical print of the module it reads, and
validates that module again with the check of its kind. The text and its
nesting are bounded before the parser runs. A dump has no acceptance
authority: no emitter takes a parsed module, and only the checked lowering of
a request produces the modules that the LLVM preview uses. -/
namespace VastitasKernel.MidIR.Dump

open Lean VastitasKernel.Indexed

/-- The format name and version that every dump carries. -/
def format : String := "vastitas-midir"
def version : Nat := 1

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
deriving instance ToJson, FromJson for VastitasKernel.Storage.Action
/-! Lean derives the codecs of the nested type `Storage.Statement` as
`partial` functions, so they are written here. Encoding recurses structurally;
decoding recurses on fuel, and `maxDepth` levels of fuel decode every
statement of a dump within the nesting bound. -/

mutual
  def statementJson : Storage.Statement → Json
    | .action action => Json.mkObj [("action", Json.mkObj [("action", toJson action)])]
    | .branch condition yes no => Json.mkObj [("branch", Json.mkObj [("condition", toJson condition),
        ("yes", Json.arr (statementsJson yes).toArray), ("no", Json.arr (statementsJson no).toArray)])]
  def statementsJson : List Storage.Statement → List Json
    | [] => []
    | statement :: rest => statementJson statement :: statementsJson rest
end

def statementOfJson : Nat → Json → Except String Storage.Statement
  | 0, _ => throw "a storage statement nests beyond the bound"
  | fuel + 1, json =>
    match json.getObjVal? "action" with
    | .ok body => return .action (← body.getObjValAs? Storage.Action "action")
    | .error _ => do
      let body ← json.getObjVal? "branch"
      let arm (name : String) : Except String (List Storage.Statement) := do
        (← body.getObjValAs? (Array Json) name).toList.mapM (statementOfJson fuel)
      return .branch (← body.getObjValAs? Bool "condition") (← arm "yes") (← arm "no")

instance : ToJson Storage.Statement := ⟨statementJson⟩
instance : FromJson Storage.Statement := ⟨statementOfJson maxDepth⟩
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
deriving instance ToJson, FromJson for VastitasKernel.Indexed.FiniteSort
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Ty
deriving instance ToJson, FromJson for VastitasKernel.MidIR.Arithmetic
deriving instance ToJson, FromJson for VastitasKernel.MidIR.ExactOp
deriving instance ToJson, FromJson for VastitasKernel.MidIR.RealOp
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
  | storage (statements : List Storage.Statement) (meanings : List StorageNominal.Placed)
  | primitive (declaration : DeclId) (operands : List Ty) (result : Ty)
  | pullback (entry : Core.Reverse.Entry) (target : CallTarget)
  | real (format : BinaryFloat.Format) (bits : Nat)
  | realOp (format : BinaryFloat.Format) (op : RealOp)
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
  | .primitive d o r => .primitive d o r
  | .pullback e t => .pullback e t
  | .real f bits => .real f bits
  | .realOp f op => .realOp f op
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
  | _, .primitive d o r => some (.primitive d o r)
  | _, .pullback e t => some (.pullback e t)
  | _, .real f bits => some (.real f bits)
  | _, .realOp f op => some (.realOp f op)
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
deriving instance ToJson, FromJson for VastitasKernel.MidIR.StorageEffects.Call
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

/-- A lowered program keeps its Core symbols as function positions and passes
`Module.valid`; a storage program is one `main` that passes
`StorageFunction.validModule`. -/
inductive Kind where
  | program
  | storage
  deriving DecidableEq, ToJson, FromJson

def Kind.valid {p : Phase} : Kind → Module p → Bool
  | .program, m => m.valid
  | .storage, m => StorageFunction.validModule m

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

/-- The canonical dump of a module of a kind, or `none` beyond the bounds. -/
def print {p : Phase} (kind : Kind) (m : Module p) : Option String :=
  let text := (Json.mkObj [("format", format), ("version", version), ("phase", phaseName p),
    ("kind", toJson kind), ("module", toJson m)]).compress
  if text.utf8ByteSize ≤ maxBytes && depthWithin text maxDepth then some text else none

/-- Read a dump of phase `p`. The text must be within the bounds of size,
nesting and exponents before it is parsed. It must name this format, version
and phase, decode to a module that passes the check of its kind again, and be
exactly the canonical print of that module. -/
def parse (p : Phase) (text : String) : Option (Kind × Module p) := do
  guard (text.utf8ByteSize ≤ maxBytes && depthWithin text maxDepth && exponentsWithin text)
  let json ← (Json.parse text).toOption
  guard (json.getObjValD "format" == toJson format && json.getObjValD "version" == toJson version &&
    json.getObjValD "phase" == toJson (phaseName p))
  let kind : Kind ← (fromJson? (json.getObjValD "kind")).toOption
  let m : Module p ← (fromJson? (json.getObjValD "module")).toOption
  guard (kind.valid m)
  guard (print kind m == some text)
  return (kind, m)

/-- Two modules agree on every field. -/
def same {p : Phase} (a b : Module p) : Bool :=
  a.revision == b.revision && decide (a.env = b.env) && decide (a.functions = b.functions) &&
    a.entry == b.entry && decide (a.primitives = b.primitives) &&
    decide (a.packages = b.packages)

/-- The dump of a valid module reads back as the same module of the same kind. -/
def roundTrips {p : Phase} (kind : Kind) (m : Module p) : Option String := do
  let text ← print kind m
  let (kind', back) ← parse p text
  guard (kind' == kind && same m back)
  return text

end VastitasKernel.MidIR.Dump
