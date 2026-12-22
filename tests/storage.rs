//! Shared untrusted component schemas are not alternative public envelopes.
mod common;
use serde_json::Value;

fn fixture() -> Value {
    serde_json::from_str(include_str!("fixtures/storage.json")).unwrap()
}

#[test]
fn internal_resource_components_cannot_bypass_public_protocol_acceptance() {
    let mut request = common::request("fn main() -> Int { 0 }", "resource-envelope.vast");
    request["resources"] = fixture();
    let response = common::kernel(&request, "check");
    common::assert_wire_rejected(&response, "E_PROTOCOL");
    assert_eq!(
        response["diagnostics"][0]["message"],
        "unknown protocol field 'resources'"
    );
    // Nor in a module.
    let mut request = common::request("fn main() -> Int { 0 }", "resource-envelope.vast");
    common::flat_module(&mut request)["resources"] = fixture();
    common::assert_wire_rejected(&common::kernel(&request, "check"), "E_PROTOCOL");
}
