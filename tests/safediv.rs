//! Public package check, native execution of exact rational division and single-error Kleisli composition.
mod common;

#[test]
fn rational_division_and_maybe_composition_execute() {
    let work = common::Scratch::empty("rational safediv");
    let manifest = common::root().join("examples/packages/safediv/Vastitas.toml");
    work.unsupported_manifest(manifest.to_str().unwrap());
}
