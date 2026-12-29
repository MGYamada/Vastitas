# Indexed declarations

An **indexed declaration** is an [item](language/items.md) that begins with
`indexed`. Indexed declarations give a package
[objects](appendix/glossary.md#nominal-object) of its own, and types whose
arguments are those objects. A set of indexed declarations that defines
one geometric setting is an [indexed profile](appendix/glossary.md#profile).
Indexed declarations exist only in
[manifest mode](language/programs.md#manifest-mode).

This chapter gives the rules that all indexed declarations share, and the
kinds of declarations that every profile uses: markers, implementations,
classifications, global objects, families, existential packages and
primitives. For implementations, families and primitives it gives the forms
of one profile, the profile of
[descriptor objects](appendix/glossary.md#descriptor-object), which record
only a dimension. Five other chapters give the declarations of the other
profiles:

| Declarations | Chapter |
| --- | --- |
| Smooth affine objects, smooth maps, fibers, tapes, metrics and evidence | [Smooth affine declarations](language/smooth-declarations.md) |
| Frames of smooth affine objects, frame arrays and map arrays | [Frames](language/frames.md) |
| Base dimensions, quantity kinds, readings, scales and physical interpretations | [Physical dimensions](language/physical-dimensions.md) |
| Presented affine objects, morphisms over a base, isomorphisms and Cartesian squares | [Presented affine declarations](affine-geometry.md) |
| Scalar bases and linear implementations | [Linear implementations](linalg/maps-and-gemm.md#linear-implementations) |

[Notation](language/notation.md) explains the Syntax blocks, and the
[glossary](appendix/glossary.md) defines the terms.

> **Syntax**
>
> ```text
> IndexedDeclaration -> MarkerDeclaration | DescriptorImplementation
>     | ClassificationDeclaration | GlobalDeclaration | FamilyDeclaration
>     | PackageDeclaration | PrimitiveDeclaration
>     | ScalarBaseImplementation | LinearImplementation
>     | SmoothDeclaration | AffineDeclaration
>     | FrameProfileDeclaration | DimensionDeclaration | SpectralDeclaration
>     | PhysicalModelDeclaration | GluingDeclaration
>     | FiniteCarrierDeclaration | FiniteTableDeclaration | FiniteSchema | FiniteInstance
>     | ExactCarrierDeclaration | ExactMeadowDeclaration | ExactAffineDeclaration | ExactIdentityDeclaration
> ```

The word after `indexed` is the kind of the declaration:

| Kind | Declares | Syntax |
| --- | --- | --- |
| `carrier`, `meadow` | A [mathematical carrier or its selected operations](#exact-models-and-affine-coordinates) | `ExactCarrierDeclaration` and `ExactMeadowDeclaration` |
| `marker` | A [marker](#markers) | `MarkerDeclaration` |
| `schema`, `instance` | A [finite category or functor schema, or an instance](#finite-carriers-and-tables) | `FiniteSchema` and `FiniteInstance` |
| `finite`, `table` | A [finite carrier or a table](#finite-carriers-and-tables) | `FiniteCarrierDeclaration` and `FiniteTableDeclaration` |
| `implementation` | An [implementation](#implementations) | `DescriptorImplementation` here, `ScalarBaseImplementation` and `LinearImplementation` in [Linear implementations](linalg/maps-and-gemm.md#linear-implementations), `SmoothImplementation` in [The smooth profile](language/smooth-declarations.md#the-smooth-profile), and a form of `AffineDeclaration` |
| `classification` | A [classification](#classifications) | `ClassificationDeclaration` |
| `global` | A [global object](#global-objects) | `GlobalDeclaration` |
| `family` | A [family](#families) of types | `FamilyDeclaration` here, `SmoothFamily` in [The smooth profile](language/smooth-declarations.md#the-smooth-profile), `FrameFamily` in [The frame profile](language/frames.md#the-frame-profile), `DimensionFamily` in [Families of readings and interpretations](language/physical-dimensions.md#families-of-readings-and-interpretations), `SpectralFamily` in [The spectral profile](language/spectral-observations.md#the-spectral-profile), `ModelFamily` in [The model profile](language/physical-models.md#the-model-profile), and a form of `AffineDeclaration` |
| `package` | The types of [existential packages](#existential-packages) | `PackageDeclaration` |
| `primitive` | A [primitive](#primitives) | `PrimitiveDeclaration` |
| `affine` | A smooth affine object, a presented affine object or a smooth open | `AffineSpaceDeclaration` in [Smooth affine objects](language/smooth-declarations.md#smooth-affine-objects), and a form of `AffineDeclaration`, which declares a [smooth open](language/gluing.md#smooth-opens) under a `smooth_affine` implementation |
| `morphism` | A smooth map, a spectral invariant or a morphism over a base | `MorphismDeclaration` in [Smooth maps](language/smooth-declarations.md#smooth-maps), with the definitions `SpectralInvariant` of [Spectral invariants](language/spectral-observations.md#spectral-invariants) |
| `metric`, `evidence` | A metric, and evidence for a metric | `MetricDeclaration` and `EvidenceDeclaration` in [Smooth affine declarations](language/smooth-declarations.md#metrics) |
| `iso`, `cartesian` | An isomorphism and a Cartesian square of presented affine objects | Forms of `AffineDeclaration` |
| `frame` | A frame of a smooth affine object | `FrameDeclaration` in [Frame declarations](language/frames.md#frame-declarations) |
| `base_dimension`, `quantity` | A base dimension and a quantity kind | `BaseDimensionDeclaration` and `QuantityDeclaration` in [Base dimensions and quantity kinds](language/physical-dimensions.md#base-dimensions-and-quantity-kinds) |
| `reading`, `scale`, `physical` | A reading, a scale and a physical interpretation | `ReadingDeclaration`, `ScaleDeclaration` and `PhysicalDeclaration` in [Physical dimensions](language/physical-dimensions.md) |
| `free_module`, `endomorphism` | A free module and an endomorphism field of a smooth affine object | `FreeModuleDeclaration` in [Free modules](language/spectral-observations.md#free-modules) and `EndomorphismDeclaration` in [Endomorphism fields](language/spectral-observations.md#endomorphism-fields) |
| `spectrum`, `branch` | The spectral pair of an endomorphism field and a finite chart of it | `SpectrumDeclaration` in [Spectral pairs](language/spectral-observations.md#spectral-pairs) and `BranchDeclaration` in [Branches](language/spectral-observations.md#branches) |
| `average` | A transition average of a branch | `TransitionAverageDeclaration` in [Transition averages](language/spectral-observations.md#transition-averages) |
| `convention`, `model` | A convention and a physical model | `ConventionDeclaration` in [Conventions](language/physical-models.md#conventions) and `ModelDeclaration` in [Models](language/physical-models.md#models) |
| `calibration`, `dataset`, `comparison` | A calibration, a dataset and a comparison | `CalibrationDeclaration`, `DatasetDeclaration` and `ComparisonDeclaration` in [Physical models](language/physical-models.md) |
| `glued`, `cover` | A glued object of two charts and a cover of an object by opens | `GluedDeclaration` in [Glued objects](language/gluing.md#glued-objects) and `CoverDeclaration` in [Covers](language/gluing.md#covers) |
| `separated`, `manifold`, `projective` | A separation claim, a manifold claim and a projective claim about a glued object | `SeparationDeclaration`, `ManifoldDeclaration` and `ProjectiveDeclaration` in [Gluing declarations](language/gluing.md) |

`SmoothDeclaration` stands for the declarations of
[Smooth affine declarations](language/smooth-declarations.md),
`AffineDeclaration` for the declarations that only
[Presented affine declarations](affine-geometry.md) has,
`FrameProfileDeclaration` for the declarations of
[Frames](language/frames.md), `DimensionDeclaration` for the
declarations of [Physical dimensions](language/physical-dimensions.md), and
`SpectralDeclaration` for the declarations of
[Spectral observations](language/spectral-observations.md),
`PhysicalModelDeclaration` for the declarations of
[Physical models](language/physical-models.md), and `GluingDeclaration` for
the declarations of [Gluing declarations](language/gluing.md).

Rules:

- The word after `indexed` must be a kind of the table. Another word before
  the name of a declaration is an error (`E_TYPE`).
- [Names of items](language/items.md#names-of-items) and
  [Reserved names](language/lexical-structure.md#reserved-names) give the
  rules on the name of a declaration.
- The identity of an indexed declaration is its
  [owner](language/edit-authority.md#owners): its package, its module and its
  name. Two declarations are different declarations, even when their text is
  the same.
- The name of a declaration chooses nothing. A family named `Point` holds
  points only when its declaration says `point`.
- Each path in an indexed declaration must name an indexed declaration. So
  must each path of an [indexed type](language/types.md#indexed-types),
  apart from the name of a parameter or of a binding at an `object(…)`
  parameter. A path to another item, such as a function, is an error
  (`E_TYPE`). [Names and paths](language/names-and-paths.md) gives the rules
  of resolution and visibility.
- A program has a limit on the number of its indexed declarations, which
  [Appendix D](appendix/limits.md#indexed-declarations) gives. More
  declarations are an error (`E_LIMIT`).
  [Kinds of limits](language/limits.md#kinds-of-limits) gives the place of
  the diagnostic.
- The compiler reports a declaration that breaks a rule of this chapter at
  the declaration. A path of a declaration that names nothing (`E_NAME`), or
  that names an item that is no indexed declaration (`E_TYPE`), is reported
  at the path. The message states the rule and names the declarations by
  their paths `package::module::name`.
- A declaration that breaks several rules is reported for the first of them
  that the compiler checks. For a classification the order is: a parent
  named twice, an implementation named twice, an empty domain, the limit on
  the domain, a path of the domain that names no implementation, and then
  each parent in turn: a parent that is no classification, a domain of the
  parent that lacks an implementation, and a cycle. For a family it is: the
  limit on the parameters, a path of an `object(…)` parameter, the positions
  of a constraint, and then the rules of its representation. For a package
  declaration it is: no case, the limit on the cases, two cases with one
  witness type, and then each case in turn: its witness type, the limit on
  its fields and each field. A global object and a primitive follow the
  order of the rules of their sections.
- An indexed declaration grants no
  [edit authority](language/edit-authority.md).

[The package graph](packages.md#the-package-graph) says that the compiler
checks every declaration of a program, including an indexed declaration that
nothing uses.

The examples quote the module `geo` of
[`examples/packages/geometry/indexed/`](https://github.com/MGYamada/Vastitas/tree/main/examples/packages/geometry/indexed)
and the package
[`examples/packages/geometry/indexed-objects/`](https://github.com/MGYamada/Vastitas/tree/main/examples/packages/geometry/indexed-objects).
[A complete program](#a-complete-program) uses the module `geo`.

> **Implementation note.** The Lean kernel resolves every path of a
> declaration and checks every declaration itself. It trusts no owner,
> representation, capability or validity claim from the frontend.
> [The indexed checker](internals/indexed-checker.md) describes these checks
> and what is proved about them.

## Finite carriers and tables

> **Syntax**
>
> ```text
> FiniteCarrierDeclaration ->
>     `indexed` `finite` IDENTIFIER `{` ( IDENTIFIER `;` )* `}`
> FiniteTableDeclaration ->
>     `indexed` `table` IDENTIFIER `(` FiniteTableInputs? `)` `->` Path
>     ( `where` `composable` `(` Path `,` Path `)` )? `{` FiniteTableRow* `}`
> FiniteSchema -> `indexed` `schema` IDENTIFIER `=`
>     ( `finite_category` | `finite_functor` | `finite_nat_trans` | `finite_iso` | `finite_monad`
>     | ( `finite_kleisli` | `finite_kleisli_triple` ) `(` Path `)` ) `;`
> FiniteInstance -> `indexed` `instance` IDENTIFIER `:` Path `=`
>     ( `finite_graph` `(` Path `,` Path `,` Path `,` Path `,` Path `,` Path `)`
>     | `Opposite` `<` Path `>`
>     | `finite_functor` `(` Path `,` Path `,` Path `,` Path `)`
>     | `finite_nat_trans` `(` Path `,` Path `,` Path `)`
>     | `finite_iso` `(` Path `,` Path `,` Path `,` Path `,` Path `)`
>     | `finite_monad` `(` Path `,` Path `,` Path `,` Path `)`
>     | ( `finite_kleisli` | `finite_kleisli_triple` ) `(` Path `)` ) `;`
> FiniteTableInputs -> Path ( `,` Path )* `,`?
> FiniteTableRow -> `(` FiniteTableTags? `)` `=>` IDENTIFIER `;`
> FiniteTableTags -> IDENTIFIER ( `,` IDENTIFIER )* `,`?
> ```

The declaration `indexed instance R : Category = Opposite<C>;` uses the
category schema of `C`. Both instances share the same objects, arrow tags and
identities. In `R` the source and target tables exchange roles. Composition
reads the base row in reverse argument order. A second application restores
the original orientation. Concrete Hom values keep their selected owner.
Use `R::composition` in a checked lookup or call `compose` on arrows of
`R`. A raw table slot cannot represent a reversed composition. Functors,
natural transformations and isomorphisms can select the named view.

A named finite isomorphism selects its category and four nullary tables.
The first two tables return the source and target object. The other two
return the forward and inverse arrows. The two objects may be distinct.
The checker verifies both endpoints of each arrow and both inverse equations
in the selected category. The instance exposes the four tables as
`source`, `target`, `forward` and `inverse`.

A **finite carrier** declares a set of named members.
`indexed finite Bit { off; on; }` gives `Bit` two members. Each carrier
has its own identity, including when two carriers use the same names.
Member names are local to their carrier. Each occurs once.

A finite carrier supplies a value type with an empty index list, such as
`Bit<>`. A value expression `Bit::on` names the member `on` of that
carrier. An ordinary function may accept and return the type. For example,
`fn flip(x: Bit<>) -> Bit<> { if x == Bit::on { Bit::off } else { Bit::on } }`
uses the two members declared above. Equality and inequality require values
of the same carrier. A tag of another carrier or an integer in its place is
an error (`E_TYPE`); arithmetic on tags is an error (`E_OPERATOR`).
A carrier tag carries no evidence of membership in a particular Hom fiber.

A **finite table** declares one output member for each tuple of input
members. For example, `indexed table flip(Bit) -> Bit { (on) => off;
(off) => on; }` gives both rows of a function from `Bit` to `Bit`.
The input and output paths must name visible finite carriers. The order
of the input paths gives the carrier of each column. The checker requires
each tuple exactly once and checks each output against its carrier.

The call `finite::lookup::<flip>(b)` returns the member named by the
row for `b`. Each argument must have the carrier type declared for
its column. A call to a nullary table uses `()`.

A carrier may be empty. A table with an empty input carrier has no rows.
A table with zero inputs has exactly one row, with key `()`.
The limits are 4,096 members per carrier, six inputs per table and
4,096 possible keys per table.

For composition, `where composable(s, t)` restricts the two columns to
pairs `(g, f)` for which `s(g) = t(f)`. A table must give exactly the rows
of its domain. `indexed schema Small = finite_category;` declares a schema.
An instance names that schema and gives six paths to `finite_graph`, in order:
objects, arrows, source, target, identities and composition. The checker
resolves these paths before checking endpoints, identity laws and associativity.
For an arrow count `n` and a composable pair count `p`, the checker requires
`n*n` and `p*n` to fit the work limit of 1,000,000. The name `Small` has no special meaning. The [S3 example](https://github.com/MGYamada/Vastitas/tree/main/examples/packages/finite-category)
uses the six permutations as arrows on one object.

`Hom<C, Obj::lo, Obj::hi>` is the value type of arrows from `lo` to
`hi` in the named instance `C`. Both endpoints must name members of the
selected object carrier. When the carrier is private, refer to its members
through the visible instance, for example `C::objects::lo`. A fiber can
be empty.

An expression such as `C::up` constructs an arrow value. The checker
reads the source and target of `up` from the selected graph. An ordinary
function can accept, return or compare values of this type. Passing an
integer, a member of the underlying arrow carrier, or an arrow of another
instance produces `E_TYPE`. This also applies when two instances share
all six graph fields.

`finite::lookup::<C::composition>(g, f)` composes `g` after `f`.
For `f` from `x` to `y` and `g` from `y` to `z` the result belongs
to the fiber from `x` to `z` of the same instance. The `source`,
`target` and `identities` projections select ordinary total tables
with their declared carrier types.

To obtain a typed identity arrow, call `std::category::identity::<C, Obj::lo>()`.
Its result has type `Hom<C, Obj::lo, Obj::lo>`. The function takes its
category and object as static arguments. Its body selects
`finite::lookup::<C::identities>(X)`, where `X: Obj<C>`. In a function
over a Monad `M`, use `M::category::identities` with an object of its
selected category. For a named opposite `R`, the identity has both
endpoints in `R`, even when the underlying arrow has the same name in `C`.

In a finite table signature, a composability condition, or the six fields of
`finite_graph`, the path `C::composition` names the composition table of the
visible instance `C`. Its other fields are `objects`, `arrows`, `source`,
`target`, and `identities`. For example, a declaration can use
`indexed table label(C::objects) -> Bit` even when the defining package
exports the instance but keeps its object carrier private. The checker selects
`C` in the caller's module and each field in its declaring module. A field
does not grant edit authority. Forward references and reexports preserve the
selection. Projection cycles are an error (`E_CYCLE`); an unknown field of
a category instance is an error (`E_CATEGORY`).

A **finite functor** maps the objects and arrows of one named category to
those of another. For example, given two checked categories `C` and `D`
and two total unary tables `onObj` and `onArr`, these declarations name
their functor.

```vast
indexed schema Map = finite_functor;
indexed instance F : Map = finite_functor(C, D, onObj, onArr);
```

The input and output carriers of `onObj` must be the object carriers of
`C` and `D` in that order. The corresponding arrow carriers determine
the signature of `onArr`. For each arrow the checker compares both mapped
endpoints. It also checks the image of each identity and the equation
`F(g ∘ f) = F(g) ∘ F(f)` for every composable pair. An endofunctor may
use the same category for both fields and map an object to a different object.

Inside an ordinary function, `finite::lookup::<F::objects>(x)` reads the
object map and `finite::lookup::<F::arrows>(a)` reads the arrow map.
A value from the underlying arrow carrier maps to a value of the target
arrow carrier. Given an arrow from `x` to `y` in `C`, the same call
returns an arrow in `D` between the images of `x` and `y`. The argument
must belong to the functor's named source category. This also applies when
the source is a named opposite.

A natural transformation `E` from `F` to `G` uses two functors on the
same named source and target categories. Its component table maps each
source object `x` to a target arrow from `F(x)` to `G(x)`.
For every arrow `f` from `x` to `y`, the checker tests the equation
`E(y) ∘ F(f) = G(f) ∘ E(x)` in the target category. For example, the
unit of the closure that sends both objects of the chain `lo < hi` to
`hi` has two components. Its component at `lo` is the arrow to `hi`,
and its component at `hi` is the identity. An ordinary function reads a
component with `finite::lookup::<E::components>(x)`.

A finite monad selects four declarations in order. They are a category
`C`, an endofunctor `T` on `C`, a unit `E` from the identity to `T`,
and a multiplication `M` from the twice-applied `T` to `T`. The checker
compares the source functors of the two transformations with the required
actions on every object and arrow. For each object it checks both unit laws
and associativity in `C`. Two structures on the same `T` may select
different transformations. For a named monad `K`, the projections
`K::unit` and `K::multiplication` select their component tables.
The schema lives at `std::category::Monad`. The separate, optional `monad`
package provides ordinary functions in `monad::kleisli` that take the selected Monad and its
object indices. Given arrows `p : S → T(X)` and `f : X → T(Y)`, `bind(p,f)`
returns `μ(Y) ∘ T(f) ∘ p`. The argument order of `compose(g,f)` matches
category composition. The function `lift(f)` composes the ordinary arrow
with the unit at its target. In the chain example, the unit at `lo` is the
arrow `up`. Binding it to another `up` yields `up` again. The example also
compiles with the [LLVM preview](guide/cli.md#llvm-preview). Its checked
revision identifies the selected Monad and static objects for each call.
[Public Kleisli example](https://github.com/MGYamada/Vastitas/tree/main/examples/packages/finite-kleisli)

The same package exports two schemas derived from `std::category::Monad`.
For a named instance `M`, declare the views as follows.

```vast
indexed instance K : monad::kleisli::Kleisli = finite_kleisli(M);
indexed instance Triple : monad::kleisli::KleisliTriple = finite_kleisli_triple(M);
```

An arrow of type `Hom<K, X, Y>` belongs to the base fiber `Hom<C, X, T(Y)>`.
For example, on the chain the arrow `up` belongs to `Hom<K, lo, lo>`
because `T(lo) = hi`. The triple supplies an explicit Monad index for
`monad::kleisli::extend::<Triple, X, Y>(f)`, which returns
`μ(Y) ∘ T(f) : Hom<C, T(X), T(Y)>`. Either view may supply the named
Monad argument to these operations. Only the category view may occur as
the category of a Kleisli Hom. The checker requires the underlying instance
to belong to the exact Monad schema selected by the defining view schema.

### Finite instances in the checked program

The checker resolves each schema and operand to its declaring package,
module and name. The table gives the declaration or type that the kernel
checks and one reason it can reject the source.

| Source form | Checked representation | Example rejection |
| --- | --- | --- |
| `indexed finite` and `indexed table` | `finiteCarrier` and `finiteTable` hold the tags, nominal column types and rows. | An input tuple is missing or repeated (`E_FINITE_TABLE`). |
| `where composable(s, t)` and `finite_graph` | `composableTable` restricts pairs to matching endpoints. `finiteCategory` names all six graph fields. | Composition fails associativity (`E_CATEGORY`). |
| `Hom<C, X, Y>` | `FiniteSort.hom` retains the category and both endpoints. `finiteTag` and `finiteLookup` use the selected fiber. | An arrow comes from a different category with the same tables (`E_TYPE`). |
| `std::category::identity::<C, X>()` | The specialized body is a `finiteTag` for the identity row of `X` in `FiniteSort.hom C X X`. | The lookup takes an object parameter bound to a different category (`E_TYPE`). |
| `Opposite<C>` | `finiteOpposite` names its base. Each link swaps endpoints and reverses composition order. | The base belongs to a different category schema (`E_CATEGORY`). |
| `finite_functor` and `finite_nat_trans` | `finiteFunctor` binds the source, target and both maps. `finiteNatTrans` binds the two functors and their component table. | A map fails to preserve composition (`E_FUNCTOR`), or a component fails naturality (`E_NAT_TRANS`). |
| `finite::lookup::<F::arrows>(f)` | The `finiteLookup` site for a Hom keeps the functor owner, its arrow table, the source Hom and the mapped target Hom. | The argument belongs to another instance of the same graph (`E_TYPE`). |
| `finite_iso` | `finiteIso` selects both objects and the two arrows in one category. | Only one inverse equation holds (`E_ISO`). |
| `finite_monad` | `finiteMonad` identifies the category, endofunctor, unit and multiplication. Its category operand can name a finite graph or an `Opposite` view. | An endofunctor on a different nominal category, or a multiplication with the wrong source functor, is an error (`E_MONAD`). |
| `finite_kleisli` and `finite_kleisli_triple` | `finiteKleisli` records the view kind, schema and underlying Monad. Both views use its unit and multiplication. | The chosen Monad belongs to a different schema (`E_KLEISLI`). |

The [finite model specification](spec/compiler-ir.md#compiler-ir.finite-models)
links each group of laws to its proof and source tests. The S3 fixture
distinguishes the order of composition. The two-object closure fixture
distinguishes the object action of its Monad from the identity.

## Exact models and affine coordinates

> **Syntax**
>
> ```text
> ExactCarrierDeclaration -> `indexed` `carrier` IDENTIFIER `=`
>     ( `cauchy_qq` | `complex_pairs` `(` Path `)` ) `;`
> ExactMeadowDeclaration -> `indexed` `meadow` IDENTIFIER `=`
>     ( `real_meadow` `(` Path `)` | `complex_meadow` `(` Path `,` Path `)` ) `;`
> ExactAffineDeclaration -> `indexed` `affine` IDENTIFIER `=` `Affine`
>     `(` Path `,` INTEGER_LITERAL `)` `[` Coordinates? `]` `;`
> ExactIdentityDeclaration -> `indexed` `morphism` IDENTIFIER `=` `identity` `(` Path `)` `;`
> ```

```vast
indexed carrier RealCarrier = cauchy_qq;
indexed carrier ComplexCarrier = complex_pairs(RealCarrier);
indexed meadow RR = real_meadow(RealCarrier);
indexed meadow CC = complex_meadow(ComplexCarrier, RR);
indexed affine Plane = Affine(CC, 2)[z, w];
indexed morphism idP = identity(Plane);
```

The first declaration selects the carrier of rational Cauchy sequences modulo
equivalence. A paired carrier names its real component. A complex meadow names
both the paired carrier and a real meadow on that exact component. Two
declarations with identical operations still have their own model IDs.
A meadow supplies its commutative-ring operations for `Affine`. The field law
has a separate proof about the selected meadow.

`Plane` has its own object ID and an ordered standard chart. A second plane
over the same model and with the same coordinates has a different object ID.
The coordinate count must equal the dimension, the names must be distinct,
and dimension zero has an empty chart. A point with rational coordinates on
each real and imaginary axis embeds coordinatewise into the mathematical
complex space. The finite exact-coordinate profile uses QQ(i). Numerical
realization of the identity on this chart uses two interleaved components per
coordinate. The identity retains the declared affine as its source and target.
[Identity maps on represented points](internals/numerical-backend.md#identity-maps-on-represented-points)

## Markers

> **Syntax**
>
> ```text
> MarkerDeclaration -> `indexed` `marker` IDENTIFIER `;`
> ```

`indexed marker K;` declares a **marker** `K`: a static name for the
coefficients of objects, such as the rational numbers. An implementation names
the marker of its objects, and the type of an object names it again.

In a marker position, a path may name a module `K` that exports a marker
`Coeff`. The path then selects `K::Coeff`. A public re-export of a marker
retains its identity. Two declarations with the same name remain distinct.
This rule also applies to the `marker` entry of a geometry export,
`Affine(K, n)`, `Base(K)` and the marker argument of `Pointed`.

Rules:

- A marker is not an object. A marker in the place of an object, as in
  `geo::Point<X, geo::QQ>`, is an error (`E_TYPE`).
- A marker is not a value. The name of a marker in an expression is an error
  (`E_TYPE`).

```vast
{{#include ../examples/packages/geometry/indexed/geo.vast:marker}}
```

## Implementations

> **Syntax**
>
> ```text
> DescriptorImplementation -> `indexed` `implementation` IDENTIFIER
>     `(` Path `,` `affine_descriptor` `)` `capabilities` `(` Capabilities? `)` `;`
> Capabilities -> Capability ( `,` Capability )* `,`?
> Capability -> `origin` | `dim`
> ```

`indexed implementation I(K, r) capabilities(c₁, …);` declares an
**implementation** `I`: one kind of object over the marker `K`. Its
**representation** `r` says what an object of `I` holds. The representation
`affine_descriptor` gives
[descriptor objects](appendix/glossary.md#descriptor-object). A
**capability** names an operation that the objects of `I` support:

| Capability | Operation |
| --- | --- |
| `origin` | The origin of an object, through a [primitive](#primitives) with the binding `origin(…)` |
| `dim` | The dimension of an object, through a primitive with the binding `dim(…)` |

The other representations are `scalar_base(…)` and `linear_descriptor(…)` of
[Linear implementations](linalg/maps-and-gemm.md#linear-implementations),
`presented_affine(rational)` of
[The presented profile](affine-geometry.md#the-presented-profile) and
`smooth_affine` of
[The smooth profile](language/smooth-declarations.md#the-smooth-profile).

Rules:

- The path must name a marker (`E_TYPE`).
- The representation must be one of the five representations. Another word
  is an error (`E_TYPE`).
- A capability must be `origin` or `dim`. Another word, including
  `dimension`, is an error (`E_TYPE`).
- The capability list must not name a capability twice (`E_TYPE`).
- An implementation has the capabilities of its own declaration, and no
  others. A classification adds none.

In the module `geo`, the objects of `Grid` support both operations:

```vast
{{#include ../examples/packages/geometry/indexed/geo.vast:implementation}}
```

In `indexed-objects`, the objects of `Plain` support neither:

```vast
{{#include ../examples/packages/geometry/indexed-objects/shapes.vast:implementations}}
```

## Classifications

> **Syntax**
>
> ```text
> ClassificationDeclaration -> `indexed` `classification` IDENTIFIER `{`
>     `parents` `(` Paths? `)` `;` `domain` `(` Paths? `)` `;` `}` `;`
> Paths -> Path ( `,` Path )* `,`?
> ```

`indexed classification C { parents(P₁, …); domain(I₁, …); };` declares a
**classification** `C`: a finite set of implementations under one name. The
**domain** of `C` is the list `I₁, …`. The domain of an implementation is that
implementation alone. Each `Pᵢ` is a parent of `C`: a classification whose
domain contains the domain of `C`.

A classification stands for the objects of all its implementations. It serves
in [object types](#object-types), in the parameters of
[families](#families) and in the bindings of [primitives](#primitives).

Rules:

- Each path of `domain` must name an implementation, and the domain must
  not name an implementation twice (`E_TYPE`).
- The domain must not be empty (`E_TYPE`).
- Each path of `parents` must name a classification, and `parents` must not
  name a classification twice (`E_TYPE`).
- The domain of each parent must contain every implementation of the domain
  of `C` (`E_TYPE`).
- The parents must not form a cycle. A classification that reaches itself
  through `parents` is an error (`E_TYPE`).
- The length of a domain has a limit, which
  [Appendix D](appendix/limits.md#indexed-declarations) gives (`E_LIMIT`).
- The implementations of one domain may have different markers.
- `parents` states a relation that the compiler checks. It gives `C` no
  implementation and no capability. The other rules of this chapter compare
  domains and never read the parents.

In `indexed-objects`, `Measured` has the parent `Shape`, whose domain contains
`Grid`:

```vast
{{#include ../examples/packages/geometry/indexed-objects/shapes.vast:classifications}}
```

## Global objects

> **Syntax**
>
> ```text
> GlobalDeclaration -> `indexed` `global` IDENTIFIER `(` Path `)` `;`
> ```

`indexed global G(I);` declares a **global object** `G`: one object of the
implementation `I`. Every module that sees the declaration names the same
object. A type names `G` by a path, as in `geo::Point<X, geo::Base>`.

Rules:

- The path must name an implementation (`E_TYPE`).
  [Smooth affine objects](language/smooth-declarations.md#smooth-affine-objects)
  and [Presented affine objects](affine-geometry.md#presented-affine-objects)
  say how the objects of their implementations are declared.
- Each declaration is one object. Two global objects are different objects,
  even when they have the same implementation.
- The [object type](#object-types) of `G` is `Object<I, K>`, where `K` is the
  marker of `I`.
- A global object of an `affine_descriptor` implementation has the
  dimension 0.
- The name of a global object is not a value. In an expression it is an error
  (`E_TYPE`). A [primitive](#primitives) with the binding `global(G)` gives
  the object.

```vast
{{#include ../examples/packages/geometry/indexed/geo.vast:global}}
```

## Object types

The type `Object<D, K>` of
[Indexed types](language/types.md#indexed-types) is an **object type**. `D`
names a classification or an implementation, and `K` names a marker. The
implementations of `Object<D, K>` are the implementations in the domain of
`D` whose marker is `K`. An object type **lies within** a second object type
when both name the same marker and every implementation of the first is an
implementation of the second. It lies within a classification or an
implementation `C` when all its implementations are in the domain of `C`.

An expression that denotes an object has one object type:

| Expression | Object type |
| --- | --- |
| A parameter, or a `let` binding with an annotation | The type that the program writes |
| A `let` binding without an annotation | The object type of its value |
| A call of a function | The result type of the function |
| A global object `G` of the implementation `I` over `K` | `Object<I, K>` |
| A call of a primitive with the binding `descriptor(I)` | `Object<I, K>` |
| The witness that an `unpack` statement binds | The witness type of the [existential package](#existential-packages) |

The object type belongs to the expression. Two bindings of one object may
have different object types. A diagnostic writes the object type
`Object<D, K>` as `D<K>`.

Rules:

- `D` must name a classification or an implementation, and `K` must name a
  marker (`E_TYPE`).
- An object type must have at least one implementation (`E_TYPE`).
- Where a parameter, an annotation or a result type is an object type, the
  object type of the value must lie within it. Another object type is an
  error (`E_TYPE`).
- A binding with an annotation has the object type of the annotation, even
  when the object type of its value is narrower. The binding and the value
  are the same object.
- The two branches of an `if` expression must have one object type.
  Otherwise it is an error (`E_TYPE`). Under an annotation, the object type
  of each branch must lie within the annotation instead.

In `indexed-objects`, `shapes::grid` gives an object of type
`Object<shapes::Grid, shapes::QQ>`. This type lies within the parameter types
of both `measure` and `hide`:

```vast
{{#include ../examples/packages/geometry/indexed-objects/main.vast:object-types}}
```

The program shows `int(measure(X))`, whose value is 42. The witness `Y` has the object type
`Object<shapes::Shape, shapes::QQ>`, so `measure(Y)` is an error. In the next
program the annotation gives `Y` an object type that has the implementation
`Plain`, which lacks the capability `dim`:

```vast
{{#include ../examples/reject/packages/lost-capability/main.vast}}
```

```text
{{#include ../examples/reject/packages/lost-capability.stderr}}
```

## Families

> **Syntax**
>
> ```text
> FamilyDeclaration -> `indexed` `family` IDENTIFIER `(` Parameters? `)`
>     `=` FamilyRepresentation `constraints` `(` Constraints? `)` `;`
> FamilyRepresentation -> `token` | `point` | `morphism`
> Parameters -> Parameter ( `,` Parameter )* `,`?
> Parameter -> `domain` | `marker` | `natural` | `object` `(` Path `)`
>     | `frame` `(` Path `)`
> Constraints -> Constraint ( `,` Constraint )* `,`?
> Constraint -> `canonical` `(` INTEGER_LITERAL `)`
>     | ConstraintKind `(` INTEGER_LITERAL `,` INTEGER_LITERAL `)`
> ConstraintKind -> `same_object` | `same_base` | `over` | `structural`
> ```

`indexed family F(p₁, …, pₙ) = r constraints(c₁, …);` declares a **family**
`F`: a type former with `n` parameters. An
[indexed type](language/types.md#indexed-types) `F<a₁, …, aₙ>` applies `F` to
one argument for each parameter:

| Parameter | Argument |
| --- | --- |
| `domain` | A path that names a classification or an implementation |
| `marker` | A path that names a marker |
| `natural` | An integer literal |
| `object(C)` | An object whose object type lies within `C`. It is the name of a parameter or of a binding in scope, or a path that names a declared object: a global object, or an object of an `indexed affine` declaration |
| `frame(F)` | A path that names a frame declared at the family `F`, as [The frame profile](language/frames.md#the-frame-profile) says |

A constraint restricts the arguments of the family. It names parameters by
their positions, which count from 0:

| Constraint | Holds when |
| --- | --- |
| `same_object(i, j)` | The arguments `i` and `j` are the same object |
| `same_base(i, j)` | The objects `i` and `j` have the same marker |
| `over(i, j)` | The object `i` has the marker that the argument `j` names |

`structural(i, j)` is a constraint of
[The presented profile](affine-geometry.md#the-presented-profile), and
`canonical(i)` is a
constraint of
[The smooth profile](language/smooth-declarations.md#the-smooth-profile).

The representation `r` says which values the types of the family have:

| Representation | Values of the type |
| --- | --- |
| `token` | None. No primitive builds a value of a `token` family |
| `point` | `F<X, S>` holds the points of the object `X` with the [test object](appendix/glossary.md#test-object) `S` |
| `morphism` | `F<X, Y>` holds the morphisms from the object `X` to the object `Y` |

The [primitives](#primitives) build and use the values of `point` and
`morphism` families. The representations `smooth`, `cotangent`, `tangent`,
`tape` and `metric_form` are in
[The smooth profile](language/smooth-declarations.md#the-smooth-profile),
`relative` is in
[The presented profile](affine-geometry.md#the-presented-profile), `frame`,
`frame_vector`, `frame_covector` and `frame_map` are in
[The frame profile](language/frames.md#the-frame-profile), and `reading` and
`physical_metric` are in
[Families of readings and interpretations](language/physical-dimensions.md#families-of-readings-and-interpretations).

Rules:

- The representation must be one of the fifteen representations. Another
  word is an error (`E_TYPE`). So is another word for a parameter or for a
  constraint.
- The path of `object(C)` must name a classification or an implementation
  (`E_TYPE`).
- A position must be an integer literal (`E_PARSE`), and it must fit in 32
  bits (`E_LIMIT`).
- Each position of `same_object` and `same_base`, and the first position of
  `over`, must be the position of an `object(…)` parameter. The second
  position of `over` must be the position of a `marker` parameter. Another
  position is an error (`E_TYPE`).
- A `point` or `morphism` family must have exactly two parameters, both
  `object(…)`, and the constraint `same_base(0, 1)`. Otherwise it is an error
  (`E_TYPE`). The family may have further constraints.
- Every implementation in the domains of the two parameters of a `point` or
  `morphism` family must have the representation `affine_descriptor`
  (`E_TYPE`).
- The number of parameters has a limit, which
  [Appendix D](appendix/limits.md#indexed-declarations) gives (`E_LIMIT`).

The module `geo` declares one family of each of the two representations with
values:

```vast
{{#include ../examples/packages/geometry/indexed/geo.vast:families}}
```

### Indexed types of a family

An indexed type `F<a₁, …, aₙ>` is valid when its arguments fit the parameters
and the constraints of `F`.

Rules:

- The path of the type must name a family, or a package declaration as
  [Existential packages](#existential-packages) says (`E_TYPE`).
- The type must have one argument for each parameter (`E_TYPE`).
- Each argument must have the form that the table of parameters gives
  (`E_TYPE`).
- A name that names neither a binding in scope nor a declaration is an error
  (`E_NAME`). Only an `object(C)` parameter takes a binding, so the name of a
  binding at a `domain` or `marker` parameter is such a name.
- Every constraint of the family must hold for the arguments (`E_TYPE`).
- A `natural` argument may be an integer of any size. It is part of the type
  only: no value holds it at run time, and it is not a
  [dispatch key](appendix/glossary.md#dispatch-key).
- Two indexed types are the same type when they apply the same family to the
  same arguments. [Object identity](#object-identity) says when two objects
  are the same.
- An indexed type must not be an input or a result of a function type.
  [Function types](language/types.md#function-types) gives the code of this
  error.
- Before `<`, the bare names `Point`, `Morphism` and `Pointed` are types of
  the [geometric core](language/geometric-types.md), as
  [Indexed types](language/types.md#indexed-types) says. A type applies a
  family of such a name through a path with `::`. Examples are
  `geo::Point<X, geo::Base>`, and `self::Point<X, Base>` in the declaring
  module.

`indexed-objects` declares a `token` family. The type of `label` applies it to
an object, a marker and a number:

```vast
{{#include ../examples/packages/geometry/indexed-objects/shapes.vast:token}}
```

```vast
{{#include ../examples/packages/geometry/indexed-objects/main.vast:label}}
```

## Existential packages

> **Syntax**
>
> ```text
> PackageDeclaration -> `indexed` `package` IDENTIFIER `{` PackageCase* `}` `;`
> PackageCase -> `case` `(` Path `,` Path `)` `{` PackageField* `}`
> PackageField -> Path `(` BoundIndices? `)` `;`
> BoundIndices -> BoundIndex ( `,` BoundIndex )* `,`?
> BoundIndex -> `witness` | INTEGER_LITERAL | `global` `(` Path `)`
>     | `domain` `(` Path `)` | `marker` `(` Path `)`
> ```

`indexed package P { case(D, K) { F₁(…); …; Fₙ(…); } … };` declares the types
of [existential packages](appendix/glossary.md#existential-package). Each
**case** declares one type, `P<D, K>`. A value of `P<D, K>` hides one object,
its [witness](appendix/glossary.md#witness), together with one value for each
**field** of the case. The **witness type** of the case is the object type
`Object<D, K>`. A field `F(b₁, …, bₘ)` has the type that applies the family
`F` to its **bound indices**:

| Bound index | Argument of the family |
| --- | --- |
| `witness` | The witness |
| `global(G)` | The declared object `G`: a global object, or an object of an `indexed affine` declaration |
| `domain(C)` | The classification or implementation `C` |
| `marker(K)` | The marker `K` |
| An integer literal | That number |

Rules:

- A declaration must have at least one case (`E_TYPE`).
- The witness type of a case must be an object type by the rules of
  [Object types](#object-types) (`E_TYPE`).
- Two cases must not have the same witness type, that is the same `D` and the
  same `K` (`E_TYPE`). Witness types that name different declarations are
  different, even when they have the same implementations.
- The path of a field must name a family (`E_TYPE`).
- The bound indices of a field must be arguments of its family, by the rules
  of [Indexed types of a family](#indexed-types-of-a-family), for every
  object of the witness type (`E_TYPE`). In particular, the witness type must
  lie within `C` where `witness` is the argument of an `object(C)` parameter.
- A bound index must have one of the five forms. Another word before `(` is
  an error (`E_TYPE`).
- A case may have no field, and a field may leave out `witness`.
- The numbers of cases and of fields have limits, which
  [Appendix D](appendix/limits.md#indexed-declarations) gives (`E_LIMIT`).
- A type `P<D, K>` must name the `D` and the `K` of one case (`E_TYPE`).

The module `geo` declares one case, whose field is a point of the witness
with the test object `Base`:

```vast
{{#include ../examples/packages/geometry/indexed/geo.vast:package}}
```

`indexed-objects` declares two cases without fields. Their witness types are
different, although both have the implementation `Grid`:

```vast
{{#include ../examples/packages/geometry/indexed-objects/shapes.vast:package}}
```

### Packing

`pack P<D, K> { witness: w, fields: [e₁, …, eₙ] }` is a
[pack expression](language/expressions.md#pack-expressions). Its value is an
existential package of type `P<D, K>` that hides the object `w` together with
the values of the fields.

Rules:

- The type must be the type of one case of a package declaration (`E_TYPE`).
- `w` must be an object whose object type lies within the witness type
  (`E_TYPE`).
- The expression must give one value for each field, in the order of the
  case. The value of field `i` must have the type of that field with `w` as
  the witness. Other fields are an error (`E_ENDPOINT`). They include a
  missing field, an extra field and a field over another object.

In this program the field is a point of `Y`, and the witness is `X`:

```vast
{{#include ../examples/reject/packages/other-witness/main.vast}}
```

```text
{{#include ../examples/reject/packages/other-witness.stderr}}
```

### Opening

`unpack e as { witness: Y, fields: [x₁, …, xₙ] };` is an
[`unpack` statement](language/statements.md#unpack-statements). It binds `Y`
to the witness of `e` and each `xᵢ` to the value of field `i`.

Rules:

- The statement must name one binding for each field of the case
  (`E_ARITY`).
- The object type of `Y` is the witness type of the case, even when the
  object that `pack` hid has a narrower object type.
- The type of `xᵢ` is the type of field `i` with `Y` as the witness.
- [Existential packages](language/geometric-types.md#existential-packages)
  gives the identity of `Y` and the rules on values that leave the block of
  the statement. Those rules hold for every field, including a field of a
  `token` family.
- `unpack e as { scheme: Y, point: x };` is
  `unpack e as { witness: Y, fields: [x] };`. In manifest mode it opens every
  existential package that has one field.

This program opens one existential package twice. The two witnesses are
different objects:

```vast
{{#include ../examples/reject/packages/second-opening/main.vast}}
```

```text
{{#include ../examples/reject/packages/second-opening.stderr}}
```

## Primitives

> **Syntax**
>
> ```text
> PrimitiveDeclaration -> `indexed` `primitive` IDENTIFIER `=` PrimitiveBinding `;`
> PrimitiveBinding -> DescriptorBinding | SmoothBinding | RelativeBinding
>     | FrameBinding | SpectralBinding
> DescriptorBinding -> `descriptor` `(` Path `)`
>     | `global` `(` Path `)`
>     | `origin` `(` `(` Path `,` Path `)` `,` Path `,` Path `)`
>     | `identity` `(` `(` Path `,` Path `)` `,` Path `)`
>     | `dim` `(` `(` Path `,` Path `)` `)`
>     | `compose` `(` Path `)`
>     | `apply` `(` Path `,` Path `)`
> ```

`indexed primitive p = b;` declares a **primitive** `p`: a function whose
operands and result `b` fixes. `b` is the **primitive binding** of `p`. Where
the text names a primitive, it calls `b` the binding of the primitive. The
primitive bindings form a closed set. A program declares no operation of its
own, and a primitive binding names no native code. `SmoothBinding` gives the
bindings of
[Smooth affine declarations](language/smooth-declarations.md#smooth-map-primitives),
`RelativeBinding` gives the bindings of
[Morphism primitives](affine-geometry.md#morphism-primitives),
`FrameBinding` gives the bindings of [Frames](language/frames.md), and
`SpectralBinding` gives the bindings of
[Spectral observations](language/spectral-observations.md#module-observations).

In the table, `I` is an implementation over the marker `K`, and `G` and `B`
are global objects. `(D, K)` stands for the object type `Object<D, K>`. `P` is
a `point` family, and `M` is a `morphism` family.

| Binding | Operands | Result | Value |
| --- | --- | --- | --- |
| `descriptor(I)` | `n: Nat` | An object of type `Object<I, K>` | A fresh descriptor object of dimension `n` |
| `global(G)` | None | The object `G` | The global object `G` |
| `origin((D, K), P, B)` | An object `X` | `P<X, B>` | The origin of `X` |
| `identity((D, K), M)` | An object `X` | `M<X, X>` | The identity morphism of `X` |
| `dim((D, K))` | An object `X` | `Nat` | The dimension of `X` |
| `compose(M)` | `g: M<Y, Z>`, `f: M<X, Y>` | `M<X, Z>` | `g` after `f` |
| `apply(M, P)` | `f: M<X, Y>`, `p: P<X, S>` | `P<Y, S>` | The image of `p` under `f` |

Rules:

- The word after `=` must begin a binding of `PrimitiveBinding`. Another
  word before `(`, including `dimension`, is an error (`E_TYPE`).
- The implementation of `descriptor(I)` must have the representation
  `affine_descriptor` (`E_TYPE`).
- The path of `global(G)` must name a global object of an implementation
  with the representation `affine_descriptor` (`E_TYPE`).
- `(D, K)` must be an object type by the rules of
  [Object types](#object-types) (`E_TYPE`).
- Every implementation of `Object<D, K>` must have the capability `origin`
  for the binding `origin`, and the capability `dim` for the binding
  `dim` (`E_TYPE`).
- `M` must name a family with the representation `morphism`, and `P` a
  family with the representation `point` (`E_TYPE`).
- `P<X, B>` of the binding `origin` must be an indexed type by the rules of
  [Indexed types of a family](#indexed-types-of-a-family), for every object
  `X` of type `Object<D, K>` (`E_TYPE`). In particular, `B` must name a
  global object over the marker `K`.
- `M<X, X>` of the binding `identity` must be an indexed type by the same
  rules, for every object `X` of type `Object<D, K>` (`E_TYPE`).

The module `geo` declares one primitive for each binding:

```vast
{{#include ../examples/packages/geometry/indexed/geo.vast:primitives}}
```

In this package the domain of `Shape` has the implementation `Plain`, which
lacks the capability `dim`. The compiler reports the binding at its
declaration, and the message names `Plain`:

```vast
{{#include ../examples/reject/packages/missing-capability/main.vast}}
```

```text
{{#include ../examples/reject/packages/missing-capability.stderr}}
```

### Calls of primitives

A program calls a primitive by its path, with the syntax of a
[call expression](language/expressions.md#call-expressions). The table of
bindings gives the operands and the result of the call.

Rules:

- The name of a primitive is not a value. Using it as one is an error
  (`E_TYPE`).
- A call must have the number of operands that the table gives (`E_ARITY`).
- An operand must have the kind that the table gives: a number, an object or
  a value of a family. Another kind is an error (`E_TYPE`).
- An integer literal as the operand of a `descriptor` primitive has the type
  `Nat`.
- The object type of the operand `X` must lie within `Object<D, K>`.
  Otherwise the call is an error (`E_ENDPOINT`).
- The operands of `compose` and `apply` must be values of the families `M`
  and `P`, and their objects must agree as the table says. Otherwise the call
  is an error (`E_ENDPOINT`).
  [Operations](language/geometric-types.md#operations) says what an
  `E_ENDPOINT` diagnostic names.
- The result type of a call must be an indexed type by the rules of
  [Indexed types of a family](#indexed-types-of-a-family). Otherwise the call
  is an error (`E_ENDPOINT`). The declaration of the primitive does not check
  the result types of its calls, so the error belongs to the call. Of the
  bindings of this chapter, only `apply(M, P)` has such calls. A call with
  the operands `f: M<X, Y>` and `p: P<X, S>` is an error when `P<Y, S>` is
  not an indexed type, for example when the first parameter of `P` does not
  admit `Y`.
- A call of a name that is an indexed declaration and not a primitive is an
  error (`E_TYPE`). A declared map is the exception: a
  [smooth map](language/smooth-declarations.md#smooth-maps) or a
  [morphism over a base](affine-geometry.md#morphisms-over-a-base) is called
  without operands, as those sections say.

[A complete program](#a-complete-program) calls five of the seven primitives
of the module `geo`.

> **Implementation note.** After the check, the kernel erases
> implementations, classifications and markers. An object is a descriptor of
> its dimension at run time, and two objects with equal descriptors are still
> different objects for the checker.

## Object identity

Every object has a
[nominal identity](appendix/glossary.md#nominal-identity).
[Object identity](language/geometric-types.md#object-identity) gives the
rules on bindings, function results and `if` expressions, and they hold for
the objects of every indexed profile.

Rules:

- Each call of a primitive with the binding `descriptor(I)` creates an object
  with a fresh identity.
- A global object is one object. Every path that names it and every call of a
  primitive with the binding `global(G)` denote that object.
- Equal implementations, markers and dimensions never make two objects the
  same.

## Core geometry syntax

The [geometric core](language/geometric-types.md) has built-in types and
operations, such as `Point<X, Base(QQ)>` and `origin(X)`. The **core syntax**
is the spelling of these types and operations. In manifest mode an
[export](packages.md#geometry-compatibility-exports), the `[geometry_compat]`
table of a manifest, maps each of them to an indexed declaration.
[Geometry compatibility exports](packages.md#geometry-compatibility-exports)
says which programs need an export, and where the compiler reports an invalid
one. This section gives the entries of the table and the meaning of the core
syntax.

### Entries of an export

The table has five entries of its own and two subtables,
`[geometry_compat.scheme]` for the
[setting](appendix/glossary.md#setting) `Scheme` and
`[geometry_compat.smooth]` for the setting `CInfScheme`. Each subtable has
the same eight entries. Every entry is a path. In the second column, the name
of an entry stands for the declaration that the entry names, and the object
type of a setting is `Object<domain, marker>`.

| Entry | Names |
| --- | --- |
| `point` | A family with the representation `point` and the one constraint `same_base(0, 1)` |
| `morphism` | A family with the representation `morphism` and the one constraint `same_base(0, 1)` |
| `pointed` | A package declaration. For each setting it has a case with the object type of the setting as its witness type and the one field `point(witness, global(base_object))` |
| `compose` | A primitive with the binding `compose(morphism)` |
| `apply` | A primitive with the binding `apply(morphism, point)` |
| `domain` | A classification |
| `marker` | A marker |
| `base_object` | A global object whose object type lies within the object type of the setting |
| `affine` | A primitive with the binding `descriptor(I)`, where `Object<I, marker>` lies within the object type of the setting |
| `base` | A primitive with the binding `global(base_object)` |
| `origin` | A primitive with the binding `origin((domain, marker), point, base_object)` |
| `identity` | A primitive with the binding `identity((domain, marker), morphism)` |
| `dimension` | A primitive with the binding `dim((domain, marker))` |

The entries `identity` and `dimension` name the primitives of the operations
`id` and `dim`.

Rules:

- The table must have every entry of this section and no other entry.
  [Manifests](packages.md#manifests) gives the error for a missing key and
  for an unknown key.
- Each entry must name a declaration as the table says. The object type of
  each setting must be an object type by the rules of
  [Object types](#object-types), and `point` and `morphism` must take the
  objects of both settings as arguments. An export that breaks this rule is
  invalid, and
  [Geometry compatibility exports](packages.md#geometry-compatibility-exports)
  gives its error.
- The entries `scheme.marker` and `smooth.marker` must name different
  markers. Otherwise the export is invalid.
- An entry may name a declaration that is private to the root module of the
  exporting package. The core syntax then reaches that declaration from
  every module of the program.
- An export declares nothing, and it grants no
  [edit authority](language/edit-authority.md).

The manifest of the geometry package of the standard library holds this
export. Most paths begin with `self`, the root module of that package.
The ordinary marker comes from the dependency `algebra`. Import
`std::algebra::field::QQ` to use the same module in an application.

```toml
{{#include ../stdlib/src/geometry/Vastitas.toml}}
```

### Meaning of the core syntax

With one export in the package graph, the core syntax has this meaning in
every module of the program. The setting of an object is the setting whose
object type the object type of the object lies within.

| Core syntax | Meaning |
| --- | --- |
| `Scheme`, `CInfScheme` | The object type of the setting |
| `Base(QQ)`, `Base(CInfReal)` as an argument of a core type | The global object `base_object` of the setting |
| `Point<X, S>` | `point<X, S>` |
| `Morphism<X, Y>` | `morphism<X, Y>` |
| `Pointed<Scheme, QQ>`, `Pointed<CInfScheme, CInfReal>` | `pointed<domain, marker>` of the setting |
| `Affine(QQ, n)`, `Affine(CInfReal, n)` | A call of `affine` of the setting |
| `Base(QQ)`, `Base(CInfReal)` in an expression | A call of `base` of the setting |
| `origin(X)`, `id(X)`, `dim(X)` | A call of `origin`, `identity` or `dimension` of the setting of `X` |
| `compose(g, f)`, `apply(f, p)` | A call of `compose` or `apply` |
| `pack { scheme: X, point: p }` | `pack pointed<domain, marker> { witness: X, fields: [p] }` for the setting of `X` |

Rules:

- The rules of [Geometric types](language/geometric-types.md) hold for the
  core syntax with this meaning.
- A type in the core syntax is the same type as the indexed type that it
  means, and a call is the same call as the call of the primitive. A program
  may use both spellings for one value.
- An object whose object type lies within the object type of neither setting
  has no setting. A core operation on such an object, and a `pack` of the
  core with it, are errors (`E_TYPE`).
- A bare name that the current module declares or imports wins over the core
  operation of that name. For example, `dim(X)` calls an imported
  primitive `dim`.
- A program may write `unpack e as { scheme: X, point: p };` without an
  export, as [Opening](#opening) says.

The package
[`examples/packages/geometry/geometry-compat/`](https://github.com/MGYamada/Vastitas/tree/main/examples/packages/geometry/geometry-compat)
depends on the standard library, whose geometry package holds an export:

```toml
{{#include ../examples/packages/geometry/geometry-compat/Vastitas.toml}}
```

```vast
{{#include ../examples/packages/geometry/geometry-compat/main.vast}}
```

`p`, `q` and `r` are points of one type, written in both spellings. The
program shows `int(scheme::dim(Y))`, whose value is 42.

> **Implementation note.** The kernel resolves the paths of every export and
> checks each entry against the declarations themselves. A call in the core
> syntax compiles to the code of the primitive that it means. The export adds
> no operation to the generated program.

## The standard geometry library

The geometry package of the standard library declares one profile of
descriptor objects for each setting of the geometric core.
`std::geometry::scheme` and `std::geometry::smooth` are the modules of the
two profiles:

| Declaration | `std::geometry::scheme` | `std::geometry::smooth` |
| --- | --- | --- |
| Marker | `std::algebra::field::QQ::Coeff` | `CInfReal` |
| Implementation | `GridQQ` | `GridSmooth` |
| Classification | `Scheme` | `CInfScheme` |
| Global object | `BaseQQ` | `BaseSmooth` |
| Primitives | `Affine`, `base`, `origin`, `id`, `dim` | `Affine`, `base`, `origin`, `id`, `dim` |

Both modules also export the families `Point` and `Morphism`, the package
declaration `Pointed` with one case for each setting, and the primitives
`compose` and `apply`. The two modules share these five declarations. Each
module has a function `pointed(n)`, which packs a fresh object of dimension
`n` with its origin. The
[manifest](https://github.com/MGYamada/Vastitas/blob/main/stdlib/src/geometry/Vastitas.toml)
of the package holds the [export](#core-geometry-syntax) that maps the core
syntax to these declarations.

```vast
{{#include ../examples/packages/stdlib/stdlib-geometry/main.vast}}
```

The program shows
`std::arithmetic::generic::add(int(scheme::dim(X)), int(smooth::dim(Y)))`,
whose value is 42.

## A complete program

The root module of `examples/packages/geometry/indexed/` uses the declarations of its
module `geo` through paths:

```vast
{{#include ../examples/packages/geometry/indexed/main.vast}}
```

```sh
target/lake/release/vastitas check --manifest-path examples/packages/geometry/indexed/Vastitas.toml
target/lake/release/vastitas build --manifest-path examples/packages/geometry/indexed/Vastitas.toml -o target/indexed-demo
./target/indexed-demo
```

The executable writes `increment(int(geo::dim(Y))) = 42` and exits with
status 0.

`make` hides an object of dimension 41 together with its origin.
`main` opens the existential package, applies the identity morphism of the
witness to the point, and shows the dimension plus 1.

## Scope of the descriptor profile

The declarations of this chapter give descriptor objects. Their points are
origins and the images of origins, and their morphisms are identities and
composites of identities. The declarations give no coordinates, no map with a
formula, no array and no storage.
[Smooth affine declarations](language/smooth-declarations.md) and
[Presented affine declarations](affine-geometry.md) declare objects with
coordinates and maps between them, and
[Numerical maps](linalg/maps-and-gemm.md) gives the storage of linear maps.
