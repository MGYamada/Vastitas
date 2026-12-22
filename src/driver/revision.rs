//! Host transport only: equality, function identities and selections are checked by Lean.
use super::*;
use serde::de::{MapAccess, Visitor};
use serde_json::value::RawValue;
use std::collections::BTreeMap;

const MAX_RECEIPT: usize = 16 * 1024 * 1024;

/// The Lean frontend's buffer, or a request with a revision. Attaching the
/// revision consumes the buffer, so that no kernel or proof worker runs while
/// the driver holds two copies.
pub(super) enum Wire {
    Frontend(host::Reply),
    Owned(Vec<u8>),
}

impl Wire {
    pub(super) fn bytes(&self) -> &[u8] {
        match self {
            Self::Frontend(reply) => reply.data(),
            Self::Owned(bytes) => bytes,
        }
    }
}

/// The last field of a request that expects a revision.
const KEY: &[u8] = br#","expected_function_revision":"#;

/// Whether `request` is `program`, or `program` with an expected revision.
pub(crate) fn holds(request: &[u8], program: &[u8]) -> bool {
    request == program
        || program
            .strip_suffix(b"}")
            .and_then(|fields| request.strip_prefix(fields))
            .is_some_and(|rest| rest.starts_with(KEY))
}

pub(super) fn attach(wire: Wire, path: &Path, sources: &mut Sources) -> Result<Wire, String> {
    let canonical = path.canonicalize().map_err(|err| {
        format!(
            "E_INPUT: cannot resolve function revision {}: {err}",
            shown(path)
        )
    })?;
    let space = limits::MAX_REQUEST_BYTES.saturating_sub(wire.bytes().len() + KEY.len());
    let read = host::revision(
        path.as_os_str().as_bytes(),
        canonical.as_os_str().as_bytes(),
        space as u64,
    )?;
    // Validate framing before inserting; keep the original object bytes so WireScan
    // sees duplicate keys, number spellings and any other invalid raw wire.
    let raw: &RawValue = serde_json::from_slice(read.data())
        .map_err(|_| "E_FUNCTION_REVISION: expected one JSON object")?;
    if !raw.get().starts_with('{') {
        return Err("E_FUNCTION_REVISION: expected one JSON object".into());
    }
    sources.protect_input(canonical, (read.first, read.second), "function revision");
    // Validate the receipt before copying the Lean buffer. Reserve the full
    // final size once, even when adding just one field to a large request.
    let extra = KEY.len() + raw.get().len();
    let mut request = Vec::with_capacity(wire.bytes().len() + extra);
    request.extend_from_slice(wire.bytes());
    drop(wire);
    if request.pop() != Some(b'}') {
        return Err("E_PROTOCOL: invalid package envelope".into());
    }
    request.extend_from_slice(KEY);
    request.extend_from_slice(raw.get().as_bytes());
    request.push(b'}');
    Ok(Wire::Owned(request))
}

// Response objects must be unambiguous before Lean checks the envelope.
// Decode keys (including JSON escapes) but keep the exact value bytes. A
// revision can be deeper than serde_json::Value's default recursion limit.
struct Fields<'a>(BTreeMap<String, &'a RawValue>);

impl<'de> serde::Deserialize<'de> for Fields<'de> {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct Object;
        impl<'de> Visitor<'de> for Object {
            type Value = Fields<'de>;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("an object with unique keys")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut fields = BTreeMap::new();
                while let Some((key, raw)) = map.next_entry()? {
                    if fields.insert(key, raw).is_some() {
                        return Err(serde::de::Error::custom("duplicate response field"));
                    }
                }
                Ok(Fields(fields))
            }
        }
        de.deserialize_map(Object)
    }
}

impl Fields<'_> {
    fn decode(self, envelope: bool) -> serde_json::Result<Value> {
        let mut object = serde_json::Map::new();
        for (key, raw) in self.0 {
            let value = if envelope
                && matches!(key.as_str(), "kernel" | "llvm")
                && raw.get().starts_with('{')
            {
                serde_json::from_str::<Fields<'_>>(raw.get())?.decode(false)?
            } else {
                serde_json::from_str(raw.get())?
            };
            object.insert(key, value);
        }
        Ok(Value::Object(object))
    }
}

pub(super) fn decode_response(
    bytes: &[u8],
    with_receipt: bool,
) -> serde_json::Result<(Value, Option<String>)> {
    let mut fields: Fields<'_> = serde_json::from_slice(bytes)?;
    let receipt = if with_receipt {
        fields
            .0
            .remove("function_revision")
            .map(|v| v.get().to_owned())
    } else {
        None
    };
    Ok((fields.decode(true)?, receipt))
}

pub(super) fn print(receipt: Option<&str>) -> Result<(), String> {
    let raw = receipt
        .filter(|s| s.starts_with('{'))
        .ok_or("E_PROTOCOL: backend omitted checked function revision")?;
    if raw.len() >= MAX_RECEIPT {
        return Err("E_LIMIT: function revision exceeds the 16 MiB receipt limit".into());
    }
    writeln!(std::io::stdout().lock(), "{raw}")
        .map_err(|err| format!("E_OUTPUT: cannot write function revision: {err}"))
}

/// The Lean artifact carries the revision of this emission. Its input projection
/// equals the wire sent on stdin. Stream that original buffer once and keep
/// nested revision values opaque, as for ordinary revision printing.
pub(super) fn print_proof_input(
    request: &[u8],
    llvm: &Value,
    fields: Option<&str>,
) -> Result<(), String> {
    write_proof_input(&mut std::io::stdout().lock(), request, llvm, fields)
}

/// Writes the proof input that `check --llvm-proof-input` prints to `out`.
pub(super) fn write_proof_input(
    out: &mut dyn Write,
    request: &[u8],
    llvm: &Value,
    fields: Option<&str>,
) -> Result<(), String> {
    let Fields(fields) =
        serde_json::from_str(fields.ok_or("E_PROTOCOL: missing LLVM revision fields")?)
            .map_err(|_| "E_PROTOCOL: invalid LLVM revision fields")?;
    if fields.contains_key("input") || !fields.contains_key("schema") {
        return Err("E_PROTOCOL: invalid factored LLVM revision".into());
    }
    let mut out = std::io::BufWriter::new(out);
    let write = || -> std::io::Result<()> {
        out.write_all(br#"{"llvm":"#)?;
        serde_json::to_writer(&mut out, llvm)?;
        out.write_all(br#","revision":{"input":"#)?;
        out.write_all(request)?;
        for (key, value) in fields {
            out.write_all(b",")?;
            serde_json::to_writer(&mut out, &key)?;
            out.write_all(b":")?;
            out.write_all(value.get().as_bytes())?;
        }
        out.write_all(b"}}\n")?;
        out.flush()
    };
    write().map_err(|err| format!("E_OUTPUT: cannot write LLVM proof input: {err}"))
}
