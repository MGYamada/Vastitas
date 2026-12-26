//! Shared process and filesystem harness. Each integration binary uses its own
//! subset; source names and package layouts are configured by its tests.
//! Every item is re-exported here, so a test names it `common::<item>`.
#![allow(dead_code)]
mod diagnostics;
mod lowered;
mod packages;
mod process;
pub mod runtime_inputs;
mod wire;
// A binary that uses no item of a module would otherwise warn of its re-export.
#[allow(unused_imports)]
pub use {diagnostics::*, lowered::*, packages::*, process::*, wire::*};
