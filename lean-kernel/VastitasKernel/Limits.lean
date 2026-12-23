import Lean.Elab.Term

/-! The shared resource policy is reified as ordinary transparent Nat constants.
There is no runtime configuration or unchecked axiom. Lake tracks the JSON input;
Cargo reads the same file for the frontend's limits. -/
namespace VastitasKernel.Limits

open Lean Elab Term in
elab "compiler_limit% " key:str : term => do
  let file := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let source ← IO.FS.readFile (file.parent.getD "." / "../compiler-limits.json")
  let .ok json := Json.parse source | throwError "invalid compiler limits JSON"
  let .ok value := json.getObjValAs? Nat key.getString
    | throwError "missing or invalid compiler limit: {key.getString}"
  if value == 0 then throwError "compiler limits must be positive"
  pure (mkNatLit value)

/-- UTF-8 bytes of one request of the wire protocol. The frontend refuses to
write a larger request (`E_LIMIT`, #740), and the kernel refuses to read one
(`E_PROTOCOL`). -/
def requestBytes : Nat := compiler_limit% "requestBytes"
def typeNesting : Nat := compiler_limit% "typeNesting"
def sourceNesting : Nat := compiler_limit% "sourceNesting"
def namespaceNesting : Nat := compiler_limit% "namespaceNesting"
def bodyChecking : Nat := compiler_limit% "bodyChecking"
def elaborationWork : Nat := compiler_limit% "elaborationWork"
def resourceWork : Nat := compiler_limit% "resourceWork"
def generatedLets : Nat := compiler_limit% "generatedLets"
/-- The maps of one compiled reverse pass that the compilation reads through
`let`s and compositions (#623); beyond it, a map value is one step. -/
def reverseLeaves : Nat := compiler_limit% "reverseLeaves"
/-- The combinations of a loop variable, a fixed bound and a direction that the
elaborator tries as the evidence that a `while` or `loop` ends. -/
def loopProposals : Nat := compiler_limit% "loopProposals"
def specializations : Nat := compiler_limit% "specializations"
def dispatchKeys : Nat := compiler_limit% "dispatchKeys"
def dispatchArity : Nat := compiler_limit% "dispatchArity"
def dispatchWork : Nat := compiler_limit% "dispatchWork"
def nominalTypes : Nat := compiler_limit% "nominalTypes"
def namespaceResolution : Nat := compiler_limit% "namespaceResolution"
def namespaceImportWork : Nat := compiler_limit% "namespaceImportWork"
def namespaceProgramWork : Nat := compiler_limit% "namespaceProgramWork"
def dependencyGraph : Nat := compiler_limit% "dependencyGraph"

def assemblyEvents : Nat := compiler_limit% "assemblyEvents"
def authorityTraceWork : Nat := compiler_limit% "authorityTraceWork"
def contributionMethods : Nat := compiler_limit% "contributionMethods"

/-! Finite Stage 2 algebra: generators per ring, declared relations, source
degree, polynomial terms, reduced basis size, decimal digits per source
integer, base-chain length and weighted checker work. -/
def algebraGenerators : Nat := compiler_limit% "algebraGenerators"
def algebraRelations : Nat := compiler_limit% "algebraRelations"
def algebraDegree : Nat := compiler_limit% "algebraDegree"
def algebraTerms : Nat := compiler_limit% "algebraTerms"
def algebraBasis : Nat := compiler_limit% "algebraBasis"
def algebraCoefficientDigits : Nat := compiler_limit% "algebraCoefficientDigits"
def algebraChain : Nat := compiler_limit% "algebraChain"
def algebraWork : Nat := compiler_limit% "algebraWork"
/-- Parenthesized nesting of one polynomial expression on the wire. -/
def algebraNesting : Nat := compiler_limit% "algebraNesting"

/-! Finite Stage 3 metrics: the size of one elaborated Gram entry and the size
of the whole Gram matrix. The entry bound does not bound a certificate: the
exact inverse grows with the least common denominators of the rows, not with
the entries alone. The matrix bound does, and it is checked before any inverse
or `L D Lᵀ` factorization is computed (`SmoothDeclarations.matrixBounded`). -/
/-- Bits of the numerator and of the denominator of one Gram entry. -/
def metricEntryBits : Nat := compiler_limit% "metricEntryBits"
/-- Bits of the Hadamard bound of one Gram matrix: the product of the
Euclidean norms of its rows, each cleared of its denominators, and of the
largest row denominator. -/
def metricMatrixBits : Nat := compiler_limit% "metricMatrixBits"

/-! Finite Stage 4 physical dimensions (`nature::dimension`, #759): the base
dimensions of a program, the absolute value of an exponent of a dimension or
of a scale, and the scale factors of one entry of a physical metric. A scale
magnitude, the coefficient of an entry and the entry multiplied out are
bounded by `metricEntryBits`. Every exponent and the size of every entry are
bounded before any power is computed. The dimension of the terms of a
physical metric is bounded by `dimensionExponent`. -/
/-- The base dimension declarations of a program. -/
def dimensionBases : Nat := compiler_limit% "dimensionBases"
/-- The absolute value of one exponent of a dimension or of a scale in an
entry of a physical metric. -/
def dimensionExponent : Nat := compiler_limit% "dimensionExponent"
/-- The scale factors of one entry of a physical metric. -/
def dimensionScaleFactors : Nat := compiler_limit% "dimensionScaleFactors"

/-! Finite Stage 5 spectral observations (`std::linalg::spectral`, #806): the
rank of a free module, hence the size of an endomorphism, and the largest power
of an invariant `trace_power(H, k)` and exponent of a gap certificate
`simple(S, …, exponent = e)`. Degrees, terms and work stay under the algebra
limits; both bounds are checked before any product is computed. -/
/-- The rank of one free module: the length of its basis. -/
def spectralRank : Nat := compiler_limit% "spectralRank"
/-- The power `k` of one `trace_power(H, k)` and the exponent `e` of one
`simple(S, …, exponent = e)`. -/
def spectralPower : Nat := compiler_limit% "spectralPower"

/-! A first physical model (Stage 6, #841): the points of one dataset of
`nature::errorbar`. The values, uncertainties and coverage factors of
calibrations and datasets, and the coordinates of their points, are rational
literals, a natural or a fraction under at most one negation, and every
literal of them and of the closed forms of transition averages has the bound
`algebraCoefficientDigits` on its digits; the rank of the module of a model's
field is bounded by `spectralRank`. -/
/-- The points of one dataset. -/
def datasetPoints : Nat := compiler_limit% "datasetPoints"

/-- The bytes of one recorded text of a Stage 6 declaration: the regime of a
model, the reference and the revision of a calibration and the fingerprint of
a comparison. -/
def recordTextBytes : Nat := compiler_limit% "recordTextBytes"

end VastitasKernel.Limits
