//! Public package check, native execution of exact rational division and single-error Kleisli composition.
mod common;

#[test]
fn rational_division_and_maybe_composition_execute() {
    let work = common::Scratch::empty("rational safediv");
    let manifest = common::root().join("examples/packages/safediv/Vastitas.toml");
    assert_eq!(
        work.check_build_and_run(manifest.to_str().unwrap()),
        common::exits(0)
    );
}
