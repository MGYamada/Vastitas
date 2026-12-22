# `std::differential`

- Module: `std::differential`, the root module of its package
- Package: `vastitas_differential`, the package of
  [`stdlib/src/differential/Vastitas.toml`](../src/differential/Vastitas.toml),
  which `vastitas_std` re-exports as `std::differential`; it depends on the
  geometry package under the alias `geometry`
- Source: [`stdlib/src/differential/mod.vast`](../src/differential/mod.vast)

The module differentiates the smooth maps of
[`std::geometry::smooth::affine`](geometry/smooth/affine.md) at rational
points, with exact rational arithmetic. The four primitives can be used
without the metric module. Only `gradient` needs a metric and evidence.
The reverse cotangent
pullback is the standard route of automatic differentiation in `std`.

The package depends on the geometry package, and the geometry package does
not depend on it. A dependency in that direction would be a cycle of the
package graph.

## Exports

| Name | Kind | Contract |
| --- | --- | --- |
| `pullback(f, x, eta)` | primitive | `cotangent_pullback(Smooth, Cotangent, saved)`: the covector `eta ∘ Df(x)` at `x`, with saved forward values; the failure value when the seed `eta` lies over a point other than `f(x)` |
| `differential(phi, x)` | primitive | `differential(Smooth, Cotangent, Line)`: the pullback of `dt` at `phi(x)`, for a map `phi` into `Line` |
| `linearize(f, x)` | primitive | `linearize(Smooth, Tape)`: the tape of the forward values of `f` at `x`; the only way to build a tape |
| `backward(tape, eta)` | primitive | `cotangent_backward(Tape, Cotangent)`: the pullback of `eta` through the tape; the failure value unless `eta` lies over the image that the tape holds |
| `gradient(phi, x, using = g, evidence = e)` | function | The tangent vector obtained by raising `differential(phi, x)` with the inverse of `g` certified by `e` |

## What the application declares

The package exports no recomputing pullback. An application may bind one
over the families of the library, as
[`examples/packages/stdlib/stdlib-differential/main.vast`](../../examples/packages/stdlib/stdlib-differential/main.vast)
does:
`indexed primitive pullback_recomputed = cotangent_pullback(Smooth, Cotangent, recomputed);`.

The application declares a metric on its object and supplies evidence
that this exact metric has an inverse. With the declarations in
[the metric example](geometry/metric.md#metrics-belong-to-the-application)
it can use the library function directly.

```vast
let grad: Tangent<Plane> = std::differential::gradient(
    g(), p, using = Skew, evidence = SkewInvertible
);
```

The map and point determine `Plane`. The two selectors choose a checked
`sharp` operation at compile time. There is no default, even if only one
metric is in scope. A different metric needs its own evidence, even when
the two matrices agree.

## Use

- [`examples/packages/stdlib/stdlib-differential/`](../../examples/packages/stdlib/stdlib-differential)
  (`tests/examples.rs`, `tests/stdlib_differential.rs`, `tests/emit_golden.rs`)
  imports all five operations, as in `use std::differential::pullback;`. It
  pulls the seed `dt` at 18 back along g after f to 12 `dt` at 3, compares
  the saved, recomputed and tape pullbacks, gives the failure value for a
  seed at 17, and computes the differential `(2, 1)` and the gradient `(1, 0)`.
  The test reads exit value 0 on both sides of reverse compilation.
  `build` reports `E_UNSUPPORTED` for differentials, pullbacks and tapes.
- [`examples/packages/stdlib/stdlib-frames/`](../../examples/packages/stdlib/stdlib-frames)
  and [`examples/packages/nature/physical-dimensions/`](../../examples/packages/nature/physical-dimensions)
  (`tests/examples.rs`) compute gradients under their metrics from
  `differential`.
- [`examples/packages/nature/frames-and-dimensions/`](../../examples/packages/nature/frames-and-dimensions)
  (`tests/frames_dimensions.rs`) uses `pullback` and `differential` with
  frames.

The book chapter
[Smooth geometry and reverse pullbacks](https://github.com/MGYamada/Vastitas/blob/main/docs/guide/smooth-geometry.md#pulling-a-covector-back)
introduces pullbacks, tapes and differentials.

## Rules and proofs

- [Reverse-pass primitives](https://github.com/MGYamada/Vastitas/blob/main/docs/language/smooth-declarations.md#reverse-pass-primitives)
  and [Operand checks](https://github.com/MGYamada/Vastitas/blob/main/docs/language/smooth-declarations.md#operand-checks):
  the bindings of this module, the pullback modes, tapes and the failure
  value.
- [Flat and sharp](https://github.com/MGYamada/Vastitas/blob/main/docs/language/smooth-declarations.md#flat-and-sharp):
  the declarations of a gradient.
- [The smooth profile](https://github.com/MGYamada/Vastitas/blob/main/docs/language/smooth-declarations.md#the-smooth-profile)
  and [Function types](https://github.com/MGYamada/Vastitas/blob/main/docs/language/types.md#function-types):
  why a library function cannot take the object or the metric.
- [The package graph](https://github.com/MGYamada/Vastitas/blob/main/docs/packages.md#the-package-graph):
  the rule against cycles of dependencies.
- The specifications [std::differential](https://github.com/MGYamada/Vastitas/blob/main/docs/spec/std-differential.md),
  the laws of the pullback, and
  [Compiled reverse Core](https://github.com/MGYamada/Vastitas/blob/main/docs/spec/reverse-core.md),
  what the generated reverse passes compute.
- [Smooth affine geometry and reverse pullbacks](https://github.com/MGYamada/Vastitas/blob/main/docs/verification.md#smooth-affine-geometry-and-reverse-pullbacks)
  and [Compiled reverse Core](https://github.com/MGYamada/Vastitas/blob/main/docs/verification.md#compiled-reverse-core):
  what is proved and what is tested.
- [ADR 0001 §6, Differentiation and the extension boundary](https://github.com/MGYamada/Vastitas/blob/main/docs/adr/0001-mathematics-first-stdlib.md#6-differentiation-and-the-extension-boundary),
  [§10, Laws](https://github.com/MGYamada/Vastitas/blob/main/docs/adr/0001-mathematics-first-stdlib.md#laws),
  [Static metric and evidence parameters](https://github.com/MGYamada/Vastitas/blob/main/docs/adr/0001-mathematics-first-stdlib.md#static-metric-and-evidence-parameters)
  and [Amendment: compiled reverse Core](https://github.com/MGYamada/Vastitas/blob/main/docs/adr/0001-mathematics-first-stdlib.md#amendment-compiled-reverse-core-2026-11-06).
