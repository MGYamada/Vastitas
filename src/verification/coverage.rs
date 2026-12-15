//! The versioned Fast coverage ledger of public verification (#282): the
//! pinned checker and nanoda policy, the export forms that the closure audit
//! admits, and each LLVM publication kind with the Oracle certificate that
//! proves it. A port of `coverage` in
//! `experiments/compiler_validation/official_exit/fast_check.py`.
use super::decode::{Json, parse_json};
use super::export::{EXPORT_FORMS, POLICY_FILE};
use super::toolchain::{LEAN_COMMIT_ID, LEAN_VERSION, NANODA_IDENTITY, STANDARD, digest};
use super::worker::{Error, require};
use std::collections::BTreeMap;

/// The checked-in ledger.
static LEDGER: &str = include_str!("../../config/fast-coverage.json");
/// The ledger version this compiler reads.
pub(super) const VERSION: u64 = 1;
/// The fields of a ledger.
const FIELDS: [&str; 9] = [
    "ledger",
    "version",
    "lean",
    "lean_commit",
    "checker",
    "policy_sha256",
    "standard_axioms_sha256",
    "export_forms",
    "publications",
];

/// A validated ledger: its version, the SHA-256 of its bytes and the Oracle
/// certificate of each publication kind.
#[derive(Debug)]
pub(super) struct Coverage {
    pub(super) version: u64,
    pub(super) sha256: String,
    publications: BTreeMap<String, String>,
}

impl Coverage {
    /// The checked-in ledger.
    pub(super) fn shipped() -> Result<Self, Error> {
        Self::read(LEDGER)
    }

    /// The Oracle certificate of `kind`, or a rejection naming the version.
    pub(super) fn certificate(&self, kind: &str) -> Result<&str, Error> {
        self.publications
            .get(kind)
            .map(String::as_str)
            .ok_or_else(|| {
                Error::Rejected(format!(
                    "the program is outside the certified fragment: the Fast coverage ledger \
                 version {} does not cover the LLVM publication {kind}",
                    self.version
                ))
            })
    }

    /// Validate `text`: this version, the pinned Lean release and commit, the
    /// pinned nanoda, the digests of the checked-in nanoda policy and standard
    /// axiom export, exactly the admitted export forms, and for each
    /// publication kind an Oracle certificate. A stale, ambiguous or
    /// unsupported ledger fails closed.
    fn read(text: &str) -> Result<Self, Error> {
        let rejected = |reason: String| Error::Rejected(format!("Fast coverage ledger: {reason}"));
        let ledger = parse_json(text).map_err(rejected)?;
        let fields = ledger
            .as_object()
            .ok_or_else(|| rejected("expected an object".into()))?;
        require(
            fields.len() == FIELDS.len() && FIELDS.iter().all(|key| fields.contains_key(*key)),
            "the Fast coverage ledger has other fields",
        )?;
        let text_field = |key: &str| ledger.str_field(key).map_err(rejected);
        let version = ledger.field("version").map_err(rejected)?.as_u64();
        require(
            text_field("ledger")? == "vastitas-fast-coverage" && version == Some(VERSION),
            format!("the Fast coverage ledger is not version {VERSION}"),
        )?;
        require(
            text_field("lean")? == LEAN_VERSION
                && text_field("lean_commit")? == LEAN_COMMIT_ID
                && text_field("checker")? == NANODA_IDENTITY,
            "the Fast coverage ledger names another Lean or nanoda",
        )?;
        require(
            text_field("policy_sha256")? == digest(POLICY_FILE.as_bytes())
                && text_field("standard_axioms_sha256")? == digest(STANDARD),
            "the Fast coverage ledger is stale: the nanoda policy or standard axioms changed",
        )?;
        let forms = ledger.field("export_forms").map_err(rejected)?;
        require(
            forms.as_object().is_some_and(|groups| {
                groups.len() == EXPORT_FORMS.len()
                    && EXPORT_FORMS.iter().all(|(group, expected)| {
                        groups
                            .get(*group)
                            .and_then(Json::as_array)
                            .is_some_and(|listed| {
                                listed
                                    .iter()
                                    .map(Json::as_str)
                                    .eq(expected.iter().map(|f| Some(*f)))
                            })
                    })
            }),
            "the Fast coverage ledger names other export forms",
        )?;
        let mut publications = BTreeMap::new();
        for (kind, certificate) in ledger
            .field("publications")
            .map_err(rejected)?
            .as_object()
            .ok_or_else(|| rejected("expected publications".into()))?
        {
            let certificate = certificate
                .as_str()
                .filter(|name| certificate_name(name))
                .ok_or_else(|| {
                    Error::Rejected("the Fast coverage ledger names an invalid publication".into())
                })?;
            publications.insert(kind.clone(), certificate.to_owned());
        }
        require(
            !publications.is_empty(),
            "the Fast coverage ledger names an invalid publication",
        )?;
        Ok(Self {
            version: VERSION,
            sha256: digest(text.as_bytes()),
            publications,
        })
    }
}

/// `VastitasOracle.<Name>Certificate` with an ASCII name that starts with a
/// capital letter.
fn certificate_name(name: &str) -> bool {
    name.strip_prefix("VastitasOracle.")
        .and_then(|rest| rest.strip_suffix("Certificate"))
        .is_some_and(|stem| {
            stem.starts_with(|c: char| c.is_ascii_uppercase())
                && stem.chars().all(|c| c.is_ascii_alphabetic())
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rejection(text: &str) -> String {
        match Coverage::read(text) {
            Err(Error::Rejected(reason)) => reason,
            other => panic!("expected a rejection, got {other:?}"),
        }
    }

    #[test]
    fn the_shipped_ledger_covers_every_preview_kind_with_its_certificate() {
        let coverage = Coverage::shipped().unwrap();
        assert_eq!(coverage.version, 1);
        assert_eq!(coverage.sha256, digest(LEDGER.as_bytes()));
        for (kind, certificate) in [
            ("boxed-exact-program", "BoxedCertificate"),
            ("boxed-control-flow", "FlowCertificate"),
            ("finite-program", "FiniteCertificate"),
            ("storage-program", "StorageCertificate"),
            ("storage-gemm-program", "StorageCertificate"),
            ("entry-status", "EntryCertificate"),
            ("assembled-bool", "DispatchCertificate"),
            ("boxed-exact-library", "LibraryCertificate"),
            ("unary-lookup", "LookupCertificate"),
            ("binary-lookup", "BinaryCertificate"),
            ("static-call", "ForwardCertificate"),
        ] {
            assert_eq!(
                coverage.certificate(kind).unwrap(),
                format!("VastitasOracle.{certificate}")
            );
        }
        assert_eq!(coverage.publications.len(), 11);
        assert!(
            coverage
                .certificate("native-object")
                .unwrap_err()
                .to_string()
                .contains("ledger version 1 does not cover the LLVM publication native-object")
        );
    }

    #[test]
    fn stale_ambiguous_and_unsupported_ledgers_fail_closed() {
        for (from, to, reason) in [
            ("\"version\": 1", "\"version\": 2", "not version 1"),
            ("\"version\": 1", "\"version\": \"1\"", "not version 1"),
            ("eb6cafb7", "eb6cafb8", "another Lean or nanoda"),
            (
                "nanoda_bin 0.4.19",
                "nanoda_bin 0.4.20",
                "another Lean or nanoda",
            ),
            (
                "\"policy_sha256\": \"f",
                "\"policy_sha256\": \"0",
                "is stale",
            ),
            (
                "\"standard_axioms_sha256\": \"3",
                "\"standard_axioms_sha256\": \"0",
                "is stale",
            ),
            (
                "\"strVal\"",
                "\"strVal\",\n      \"mdata\"",
                "other export forms",
            ),
            ("\"quot\",\n", "", "other export forms"),
            (
                "\"VastitasOracle.BoxedCertificate\"",
                "\"VastitasProof.Boxed\"",
                "invalid publication",
            ),
            (
                "\"ledger\": \"vastitas-fast-coverage\",",
                "\"ledger\": \"vastitas-fast-coverage\",\n  \"cache\": true,",
                "other fields",
            ),
            (
                "\"version\": 1,",
                "\"version\": 1,\n  \"version\": 1,",
                "duplicate JSON field",
            ),
        ] {
            assert!(LEDGER.contains(from), "{from}");
            let altered = LEDGER.replacen(from, to, 1);
            assert_ne!(altered, LEDGER);
            let reason_given = rejection(&altered);
            assert!(reason_given.contains(reason), "{from}: {reason_given}");
        }
        assert!(rejection(&LEDGER[..LEDGER.len() / 2]).contains("Fast coverage ledger"));
    }
}
