//! Lean sources of the boxed certificate.
//!
//! A port of the generators of
//! `experiments/compiler_validation/boxed_certificate/verify.py` and of the
//! text helpers it imports from `source_program.py`. They read the physical
//! inputs from disk, compare them with the wire, and spell the closed Lean
//! modules whose proofs the kernel checks. The proofs depend on the exact
//! text, so every function here returns the reference's bytes.
//!
//! Paths follow Python's `pathlib` and `os.path.realpath`: a resolved path
//! keeps the spelling of each existing entry and only replaces symbolic links.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;

use super::decode::{INLINE_PACKAGES, Json, json_object, json_term, lean_string};

pub(crate) const GOAL: &str = "VastitasProof.obligation";
pub(crate) const THEOREM: &str = "VastitasProof.checked";
/// Export roots of the boxed certificate. A flow certificate replaces
/// `BoxedCertificate` by `FlowCertificate` in each name.
pub(crate) const ROOTS: [&str; 11] = [
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Eq.refl",
    "id",
    "VastitasOracle.BoxedCertificate.Valid.mk",
    "VastitasOracle.BoxedCertificate.printedLines",
    "VastitasProof.packageOwners",
    "VastitasProof.physicalInputs",
    "VastitasProof.sourceDecoded",
    GOAL,
];
pub(crate) const PROOF: &str = "by
  refine ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, typed, evaluated, ?_⟩
  exact VastitasOracle.BoxedCertificate.printedLines code headerBytes lines rfl linesChecked";
pub(crate) const FLOW_PROOF: &str = "by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, (by with_unfolding_all rfl), evaluated, printed⟩";
pub(crate) const FINITE_PROOF: &str = "by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, typed, evaluated, printed⟩";
/// The kernel checks, runs and prints a finite module in time and memory that
/// grow with its bytes. Larger modules are outside the certified fragment
/// until the evaluation is cheaper (#1050).
pub(crate) const FINITE_MODULE_BYTES: usize = 8192;
/// The proof of an exit-status entry or a Bool dispatch: the kernel checks
/// the status and the printed bytes of the module in one helper module.
pub(crate) const ENTRY_PROOF: &str = "by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, evaluated, printed⟩";
/// The kernel prints a Bool dispatch in time and memory that grow with its
/// bytes, mostly its sibling methods. Larger modules are outside the
/// certified fragment.
pub(crate) const DISPATCH_MODULE_BYTES: usize = 8192;
/// The proof of a boxed exact library without `main`: the kernel compares the
/// printed body lines of the module in one helper module. A library has no
/// integer result.
pub(crate) const LIBRARY_PROOF: &str = "by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl,
    VastitasOracle.LibraryCertificate.printedLines code headerBytes lines rfl linesChecked⟩";
/// The proof of a table lookup library without `main`, unary, binary or
/// behind a forwarding call: the kernel prints the module in one helper
/// module.
pub(crate) const TABLE_PROOF: &str = "by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, printed⟩";
/// The kernel prints a boxed exact library or a lookup table in time and
/// memory that grow with its bytes: on a 16 GiB Apple-silicon Mac, the lines
/// of a 15 KB library took 3.2 GB. Larger modules are outside the certified
/// fragment (#1077).
pub(crate) const LIBRARY_MODULE_BYTES: usize = 16384;
pub(crate) const STORAGE_PROOF: &str = "by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, graphChecked, statusChecked,
    VastitasOracle.StorageCertificate.printedLines code headerBytes lines rfl linesChecked⟩";
/// The kernel prints a storage module in time and memory that grow with its
/// bytes. Larger modules are outside the certified fragment until printing
/// in the kernel is cheaper.
pub(crate) const STORAGE_MODULE_BYTES: usize = 10240;
/// The kernel compares the printed lines of consecutive storage steps of at
/// most this many bytes of LLVM text in one declaration and module.
pub(crate) const STORAGE_CHUNK_BYTES: usize = 4096;
/// The kernel compares the printed lines of consecutive boxed functions of at
/// most this many bytes of LLVM text in one declaration and module (#1061); a
/// longer function is compared alone.
pub(crate) const LINE_CHUNK_BYTES: usize = 16384;
const OPS_PER_PIECE: usize = 96;

// From source_program.py.
pub(crate) const BIND_TEXT_CHARS: usize = 40;
pub(crate) const LITERAL_LEAF_CHARS: usize = 24;
pub(crate) const TRIGGERS: [&str; 2] = ["resource", "indexed"];
/// The kernel checks the scan of each text with a trigger in segments. A
/// segment spans at most this many bytes of text and module path names. A
/// scan step reads one token with the comments and whitespace before it, and
/// a string or a resource function is one step, so a longer step is outside
/// the certified fragment (#1062).
pub(crate) const SCAN_SEGMENT_BYTES: usize = 8192;
/// The scan reads a text through chunks of at most this many bytes, so the
/// cost of a peek does not grow with the text.
pub(crate) const SCAN_CHUNK_BYTES: usize = 1024;
/// The kernel's work and replay memory grow with the scanned bytes of the
/// whole program, so the texts with a trigger share one budget (#1038).
pub(crate) const SCANNED_BYTES: usize = 24576;
/// Characters kept at each end of a scanned text, the longest trigger.
pub(crate) const WINDOW: usize = 8;
pub(crate) const INLINE_TEXT_CHARS: usize = 1024;
pub(crate) const TEXT_CHARS_PER_LEAF: usize = 128;
pub(crate) const TEXT_NODES_PER_MODULE: usize = 128;
/// Keep each character witness as one numeral in the export. Lean checks that
/// unpacking the numeral spells the literal before using it in a source proof.
pub(crate) const UNPACK_CHARS: &str = "def unpackChars (radix : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, bits => Char.ofNat (bits % radix) :: unpackChars radix n (bits / radix)";

// Elaboration retains the current module's declarations until the worker exits.
// Keep file rows in bounded modules and compose their proofs in source order.
const ROWS_PER_MODULE: usize = 128;
const PACKAGE_ROWS_PER_MODULE: usize = 16;
const MANIFEST_PROOF: &str = "VastitasOracle.CertificateManifests";
pub(super) const SCANNER: &str = "VastitasOracle.CertificatePublicSource";
pub(super) const FLAT_OWNER: &str = "vastitas:compat:flat";

fn require(condition: bool, message: &str) -> Result<(), String> {
    if condition {
        Ok(())
    } else {
        Err(message.to_owned())
    }
}

/// The Lean kind of a value type (`KINDS`).
pub(crate) fn kind_term(name: &str) -> Option<&'static str> {
    Some(match name {
        "Int" => ".int",
        "Nat" => ".nat",
        "Bool" => ".bool",
        "Unit" => ".unit",
        "Pair<Int>" => "(.pair .int)",
        "Pair<Nat>" => "(.pair .nat)",
        _ => return None,
    })
}

/// The Lean primitive of an operator name (`OPS`).
pub(crate) fn op_term(name: &str) -> Option<&'static str> {
    Some(match name {
        "int_add" => "(.int .add)",
        "int_sub" => "(.int .sub)",
        "int_mul" => "(.int .mul)",
        "int_div" => "(.int .div)",
        "nat_add" => "(.nat .add)",
        "nat_sub" => "(.nat .sub)",
        "nat_mul" => "(.nat .mul)",
        "nat_div" => "(.nat .div)",
        "nat_int_div" => ".natIntDiv",
        "int_nat_div" => ".intNatDiv",
        "int_neg" => ".neg",
        "nat_to_int" => ".natToInt",
        "nat_pair" => "(.pair .nat)",
        "nat_pair_first" => "(.project .nat true)",
        "nat_pair_second" => "(.project .nat false)",
        "int_pair" => "(.pair .int)",
        "int_pair_first" => "(.project .int true)",
        "int_pair_second" => "(.project .int false)",
        _ => return None,
    })
}

fn kind(value: &Json) -> Result<&'static str, String> {
    value
        .as_str()
        .and_then(kind_term)
        .ok_or_else(|| "unsupported value kind".to_owned())
}

/// An SSA index: a JSON integer at least zero.
pub(crate) fn natural(value: &Json) -> Result<String, String> {
    match value {
        Json::Int(text) if !text.starts_with('-') => Ok(text.clone()),
        _ => Err("invalid SSA index".into()),
    }
}

/// A captured exit status or phi value, below 256, as a `UInt8` literal.
pub(crate) fn status_byte(value: &Json) -> Result<String, String> {
    natural(value)
        .ok()
        .filter(|text| text.parse::<u16>().is_ok_and(|n| n < 256))
        .ok_or_else(|| "invalid exit status".to_owned())
}

/// The body of a selected or sibling Bool method of a dispatch module.
fn dispatch_body(body: &Json) -> Result<String, String> {
    match body {
        Json::Str(kind) if kind == "argument" => Ok("DispatchBool.Body.argument".into()),
        Json::Bool(value) => Ok(format!("(DispatchBool.Body.constant {value})")),
        _ => Err("invalid dispatch method body".into()),
    }
}

/// The fields of a captured Bool dispatch module after its header, with the
/// kernel's proof that it has at most 4096 sibling methods.
pub(crate) fn dispatch_fields(model: &Json) -> Result<String, String> {
    let flag = |key: &str| match model.get(key) {
        Some(Json::Bool(value)) => Ok(value.to_string()),
        _ => Err(format!("invalid dispatch field {key}")),
    };
    let siblings = model
        .array_field("siblings")?
        .iter()
        .map(dispatch_body)
        .collect::<Result<Vec<_>, _>>()?;
    require(
        siblings.len() <= 4096,
        "a dispatch has at most 4096 sibling methods",
    )?;
    Ok(format!(
        "{}, {}, [{}], by decide, {}, {}, {}",
        flag("public")?,
        dispatch_body(model.field("selected")?)?,
        siblings.join(", "),
        flag("argument")?,
        status_byte(model.field("yes")?)?,
        status_byte(model.field("no")?)?
    ))
}

/// One step of a straight-line boxed exact library.
fn library_step(step: &Json) -> Result<String, String> {
    flow_op(step)?
        .strip_prefix(".exact ")
        .map(str::to_owned)
        .ok_or_else(|| "unsupported library step".to_owned())
}

/// The fields of a captured boxed exact library after its header.
pub(crate) fn library_fields(model: &Json) -> Result<String, String> {
    let kind = |name: &Json| {
        name.as_str()
            .and_then(kind_term)
            .ok_or_else(|| "unsupported value kind".to_owned())
    };
    let params = model
        .array_field("params")?
        .iter()
        .map(kind)
        .collect::<Result<Vec<_>, _>>()?;
    let steps = model
        .array_field("steps")?
        .iter()
        .map(library_step)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(format!(
        "[{}], {}, [{}], {}",
        params.join(", "),
        kind(model.field("result")?)?,
        steps.join(", "),
        natural(model.field("slot")?)?
    ))
}

/// The output tags of a captured table.
fn output_tags(model: &Json) -> Result<Vec<String>, String> {
    model
        .array_field("outputs")?
        .iter()
        .map(|tag| {
            natural(tag)
                .ok()
                .filter(|text| text.parse::<u16>().is_ok_and(|n| n < 4096))
                .ok_or_else(|| "invalid output tag".to_owned())
        })
        .collect()
}

/// The fields of a captured unary table, from its header, with the kernel's
/// proof that it has at most 4096 rows.
pub(crate) fn table_fields(model: &Json) -> Result<String, String> {
    let outputs = output_tags(model)?;
    require(outputs.len() <= 4096, "a table has at most 4096 rows")?;
    Ok(format!("header, [{}], by decide", outputs.join(", ")))
}

/// The fields of a captured binary table, from its header, with the kernel's
/// proofs that it is rectangular and has at most 4096 entries.
pub(crate) fn binary_fields(model: &Json) -> Result<String, String> {
    let side = |key: &str| {
        natural(model.field(key)?)
            .ok()
            .and_then(|text| text.parse::<u16>().ok().filter(|n| *n <= 4096))
            .ok_or_else(|| format!("invalid table {key}"))
    };
    let (height, width) = (side("height")?, side("width")?);
    let outputs = output_tags(model)?;
    require(
        outputs.len() == usize::from(height) * usize::from(width) && outputs.len() <= 4096,
        "a binary table has height times width entries, at most 4096",
    )?;
    let swapped = match model.get("swapped") {
        Some(Json::Bool(value)) => value,
        _ => return Err("invalid table orientation".into()),
    };
    Ok(format!(
        "header, {height}, {width}, [{}], by decide, by decide, {swapped}",
        outputs.join(", ")
    ))
}

/// A decimal integer literal string: `0` or an optional minus sign and a
/// nonzero digit followed by digits.
pub(crate) fn integer(value: &Json) -> Result<String, String> {
    let valid = value.as_str().is_some_and(|text| {
        let digits = text.strip_prefix('-').unwrap_or(text);
        text == "0"
            || (digits
                .as_bytes()
                .first()
                .is_some_and(|b| (b'1'..=b'9').contains(b))
                && digits.bytes().all(|b| b.is_ascii_digit()))
    });
    match value {
        Json::Str(text) if valid => Ok(text.clone()),
        _ => Err("invalid integer literal".into()),
    }
}

fn naturals(refs: &Json) -> Result<String, String> {
    let refs = refs.as_array().ok_or("invalid SSA index")?;
    Ok(refs
        .iter()
        .map(natural)
        .collect::<Result<Vec<_>, _>>()?
        .join(", "))
}

/// One instruction of a straight-line boxed function.
pub(crate) fn instruction(step: &Json) -> Result<String, String> {
    match step.as_array() {
        Some([Json::Str(kind), value]) if kind == "nat" || kind == "int" => {
            let literal = integer(value)?;
            require(
                kind == "int" || !literal.starts_with('-'),
                "negative natural literal",
            )?;
            Ok(format!(".primitive (.{kind} ({literal}))"))
        }
        Some([Json::Str(tag), callee, refs]) if tag == "invoke" => Ok(format!(
            ".invoke {} [{}]",
            natural(callee)?,
            naturals(refs)?
        )),
        Some([Json::Str(tag), op, refs]) if tag == "apply" => {
            let op = op
                .as_str()
                .and_then(op_term)
                .ok_or("unknown boxed operator")?;
            Ok(format!(".primitive (.apply {op} [{}])", naturals(refs)?))
        }
        _ => Err("unsupported boxed instruction".into()),
    }
}

/// One operation of a control-flow block.
pub(crate) fn flow_op(step: &Json) -> Result<String, String> {
    match step.as_array() {
        Some([Json::Str(tag), Json::Str(sort), op, a, b])
            if tag == "compare" && (sort == "Nat" || sort == "Int") =>
        {
            let op = match op.as_str() {
                Some("exact.eq.v1") => "eq",
                Some("exact.ne.v1") => "ne",
                Some("exact.lt.v1") => "lt",
                Some("exact.le.v1") => "le",
                Some("exact.gt.v1") => "gt",
                Some("exact.ge.v1") => "ge",
                _ => return Err("unknown comparison".into()),
            };
            let sort = kind_term(sort).ok_or("unsupported value kind")?;
            Ok(format!(
                ".exact (.compare {sort} .{op} {} {})",
                natural(a)?,
                natural(b)?
            ))
        }
        Some([Json::Str(tag)]) if tag == "unit" => Ok(".unit".into()),
        Some([Json::Str(tag), Json::Bool(value)]) if tag == "bool" => {
            Ok(format!(".boolean {value}"))
        }
        Some([Json::Str(tag), a]) if tag == "not" => Ok(format!(".boolNot {}", natural(a)?)),
        Some([Json::Str(tag), a, b]) if matches!(tag.as_str(), "and" | "or" | "eq" | "ne") => {
            let op = match tag.as_str() {
                "and" => "And",
                "or" => "Or",
                "eq" => "Eq",
                _ => "Ne",
            };
            Ok(format!(".bool{op} {} {}", natural(a)?, natural(b)?))
        }
        _ => Ok(instruction(step)?.replacen(".primitive ", ".exact ", 1)),
    }
}

/// A control-flow edge `[target, arguments]`.
pub(crate) fn flow_edge(edge: &Json) -> Result<String, String> {
    match edge.as_array() {
        Some([target, refs]) => Ok(format!("⟨{}, [{}]⟩", natural(target)?, naturals(refs)?)),
        _ => Err("invalid control-flow edge".into()),
    }
}

/// One control-flow block with its parameters, operations and terminator.
pub(crate) fn flow_block(block: &Json) -> Result<String, String> {
    let end = match block.field("exit")?.as_array() {
        Some([Json::Str(tag), r]) if tag == "ret" => format!(".ret {}", natural(r)?),
        Some([Json::Str(tag), e]) if tag == "jump" => format!(".jump {}", flow_edge(e)?),
        Some([Json::Str(tag), r, yes, no]) if tag == "branch" => format!(
            ".branch {} {} {}",
            natural(r)?,
            flow_edge(yes)?,
            flow_edge(no)?
        ),
        _ => return Err("unsupported control-flow terminator".into()),
    };
    let params = block
        .array_field("params")?
        .iter()
        .map(kind)
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    let ops = block
        .array_field("ops")?
        .iter()
        .map(flow_op)
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    Ok(format!("⟨[{params}], [{ops}], {end}⟩"))
}

/// An identifier of the finite LLVM reader: an ASCII letter, then at most 63
/// ASCII letters, digits or underscores.
pub(crate) fn finite_name(name: &Json) -> Result<String, String> {
    match name {
        Json::Str(text)
            if text.len() <= 64
                && text.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
                && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') =>
        {
            Ok(lean_string(text))
        }
        _ => Err("invalid finite LLVM identifier".into()),
    }
}

fn finite_word(value: &Json) -> Result<String, String> {
    match value {
        Json::Int(text) => text
            .parse::<u64>()
            .ok()
            .filter(|word| *word < 1 << 32)
            .map(|word| word.to_string())
            .ok_or_else(|| "invalid finite LLVM literal".into()),
        _ => Err("invalid finite LLVM literal".into()),
    }
}

fn finite_width(width: &Json) -> Result<&'static str, String> {
    match width.as_str() {
        Some("bit") => Ok(".bit"),
        Some("word") => Ok(".word"),
        _ => Err("unsupported finite LLVM width".into()),
    }
}

fn finite_operand(operand: &Json) -> Result<String, String> {
    match operand.as_array() {
        Some([Json::Str(tag), name]) if tag == "reg" => {
            Ok(format!("(.reg {})", finite_name(name)?))
        }
        Some([Json::Str(tag), value]) if tag == "lit" => {
            Ok(format!("(.literal {})", finite_word(value)?))
        }
        _ => Err("unsupported finite LLVM operand".into()),
    }
}

fn finite_list<T>(
    items: &Json,
    item: impl Fn(&[Json]) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    items
        .as_array()
        .ok_or("invalid finite LLVM list")?
        .iter()
        .map(|pair| item(pair.as_array().ok_or("invalid finite LLVM list")?))
        .collect()
}

/// One instruction of a finite LLVM block.
pub(crate) fn finite_instr(op: &Json) -> Result<String, String> {
    match op.as_array() {
        Some([Json::Str(tag), dst, kind, width, a, b]) if tag == "binary" || tag == "compare" => {
            let kind = match (tag.as_str(), kind.as_str()) {
                ("binary", Some("and")) => ".band",
                ("binary", Some("or")) => ".bor",
                ("binary", Some("add")) => ".add",
                ("binary", Some("mul")) => ".mul",
                ("compare", Some("eq")) => ".eq",
                ("compare", Some("ne")) => ".ne",
                ("compare", Some("ult")) => ".ult",
                _ => return Err("unsupported finite LLVM instruction".into()),
            };
            Ok(format!(
                ".{tag} {} {kind} {} {} {}",
                finite_name(dst)?,
                finite_width(width)?,
                finite_operand(a)?,
                finite_operand(b)?
            ))
        }
        Some([Json::Str(tag), dst, width, callee, args]) if tag == "call" => {
            let args = finite_list(args, |arg| match arg {
                [width, value] => Ok(format!(
                    "⟨{}, {}⟩",
                    finite_width(width)?,
                    finite_operand(value)?
                )),
                _ => Err("unsupported finite LLVM instruction".into()),
            })?;
            Ok(format!(
                ".call {} {} {} [{}]",
                finite_name(dst)?,
                finite_width(width)?,
                finite_name(callee)?,
                args.join(", ")
            ))
        }
        Some([Json::Str(tag), dst, width, incoming]) if tag == "phi" => {
            let pairs = finite_list(incoming, |pair| match pair {
                [value, label] => Ok(format!(
                    "({}, {})",
                    finite_operand(value)?,
                    finite_name(label)?
                )),
                _ => Err("unsupported finite LLVM instruction".into()),
            })?;
            Ok(format!(
                ".phi {} {} [{}]",
                finite_name(dst)?,
                finite_width(width)?,
                pairs.join(", ")
            ))
        }
        _ => Err("unsupported finite LLVM instruction".into()),
    }
}

/// The terminator of a finite LLVM block.
pub(crate) fn finite_exit(end: &Json) -> Result<String, String> {
    match end.as_array() {
        Some([Json::Str(tag), width, value]) if tag == "ret" => Ok(format!(
            ".ret ⟨{}, {}⟩",
            finite_width(width)?,
            finite_operand(value)?
        )),
        Some([Json::Str(tag), label]) if tag == "jump" => {
            Ok(format!(".jump {}", finite_name(label)?))
        }
        Some([Json::Str(tag), condition, yes, no]) if tag == "branch" => Ok(format!(
            ".branch {} {} {}",
            finite_operand(condition)?,
            finite_name(yes)?,
            finite_name(no)?
        )),
        Some([Json::Str(tag), value, miss, cases]) if tag == "switch" => {
            let arms = finite_list(cases, |arm| match arm {
                [key, label] => Ok(format!("({}, {})", finite_word(key)?, finite_name(label)?)),
                _ => Err("unsupported finite LLVM terminator".into()),
            })?;
            Ok(format!(
                ".switch {} {} [{}]",
                finite_operand(value)?,
                finite_name(miss)?,
                arms.join(", ")
            ))
        }
        _ => Err("unsupported finite LLVM terminator".into()),
    }
}

/// One function of a finite LLVM module.
pub(crate) fn finite_function(function: &Json) -> Result<String, String> {
    let internal = match function.field("internal")? {
        Json::Bool(internal) => internal,
        _ => return Err("invalid finite LLVM linkage".into()),
    };
    let params = finite_list(function.field("params")?, |param| match param {
        [width, name] => Ok(format!(
            "({}, {})",
            finite_width(width)?,
            finite_name(name)?
        )),
        _ => Err("invalid finite LLVM parameter".into()),
    })?;
    let blocks = function
        .array_field("blocks")?
        .iter()
        .map(|block| {
            let ops = block
                .array_field("ops")?
                .iter()
                .map(finite_instr)
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!(
                "⟨{}, [{}], {}⟩",
                finite_name(block.field("label")?)?,
                ops.join(", "),
                finite_exit(block.field("exit")?)?
            ))
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(format!(
        "⟨{}, {internal}, {}, [{}], [{}]⟩",
        finite_name(function.field("name")?)?,
        finite_width(function.field("result")?)?,
        params.join(", "),
        blocks.join(", ")
    ))
}

/// The callee of a storage call named by its ABI suffix.
fn storage_callee(name: &Json) -> Result<&'static str, String> {
    Ok(match name.as_str() {
        Some("allocate") => ".allocate",
        Some("drop") => ".drop",
        Some("fill") => ".fill",
        Some("store") => ".store",
        Some("expect") => ".expect",
        Some("copy") => ".copy",
        Some("gemm") => ".gemm",
        Some("pack3") => ".pack3",
        Some("regroup3") => ".regroup3",
        Some("diagonal_scale") => ".diagonalScale",
        Some("diagonal_adjoint") => ".diagonalAdjoint",
        Some("diagonal_pair") => ".diagonalPair",
        _ => return Err("unknown storage callee".into()),
    })
}

/// A word of a storage call or coefficient table, below 2^64.
fn storage_word(value: &Json) -> Result<String, String> {
    match value {
        Json::Int(text) => text
            .parse::<u64>()
            .map(|word| word.to_string())
            .map_err(|_| "invalid storage word".into()),
        _ => Err("invalid storage word".into()),
    }
}

fn storage_words(values: &Json) -> Result<String, String> {
    let words = values
        .as_array()
        .ok_or("invalid storage words")?
        .iter()
        .map(storage_word)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(words.join(", "))
}

/// One step of a storage module: a call, a constant branch or a jump.
pub(crate) fn storage_op(op: &Json) -> Result<String, String> {
    match op.as_array() {
        Some([Json::Str(tag), name, arguments, tables]) if tag == "call" => {
            let tables = tables
                .as_array()
                .ok_or("invalid storage coefficient tables")?
                .iter()
                .map(|table| match table.as_array() {
                    Some([Json::Bool(uniform), entries]) => {
                        Ok(format!("⟨{uniform}, [{}]⟩", storage_words(entries)?))
                    }
                    _ => Err("invalid storage coefficient table".to_owned()),
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!(
                ".call ⟨{}, [{}], [{}]⟩",
                storage_callee(name)?,
                storage_words(arguments)?,
                tables.join(", ")
            ))
        }
        Some([Json::Str(tag), Json::Bool(condition), target]) if tag == "branch" => {
            Ok(format!(".branch {condition} {}", natural(target)?))
        }
        Some([Json::Str(tag), target]) if tag == "jump" => {
            Ok(format!(".jump {}", natural(target)?))
        }
        _ => Err("unsupported storage step".into()),
    }
}

/// The printed body lines of a storage module with `count` steps split into
/// the prelude, one section per step and the exits (`verify.py`
/// `step_sections`).
fn step_sections<'a>(lines: &'a [&'a str], count: usize) -> Result<Sections<'a>, String> {
    let mut bounds = Vec::with_capacity(count + 1);
    for step in 0..=count {
        let label = format!("next{step}:");
        let found: Vec<usize> = (0..lines.len()).filter(|&i| lines[i] == label).collect();
        require(found.len() == 1, "unexpected storage step lines")?;
        bounds.push(found[0]);
    }
    require(
        bounds.windows(2).all(|w| w[0] < w[1]),
        "unexpected storage step lines",
    )?;
    let sections = bounds.windows(2).map(|w| &lines[w[0]..w[1]]).collect();
    Ok((&lines[..bounds[0]], sections, &lines[bounds[count]..]))
}

// --- source_program.py helpers ----------------------------------------------

/// `literal_tree`: balanced halves down to leaves of at most
/// [`LITERAL_LEAF_CHARS`] characters, visiting the left subtree first.
pub(super) fn literal_tree<N>(
    value: &[char],
    leaf: &mut dyn FnMut(&[char]) -> N,
    join: &mut dyn FnMut(N, N) -> N,
) -> N {
    if value.len() <= LITERAL_LEAF_CHARS {
        return leaf(value);
    }
    let middle = value.len() / 2;
    let left = literal_tree(&value[..middle], leaf, join);
    let right = literal_tree(&value[middle..], leaf, join);
    join(left, right)
}

/// A string literal as a balanced append of short leaves. Short leaves keep
/// reductions of UTF-8 literal encodings bounded.
pub(crate) fn string_literal(value: &str) -> String {
    let chars: Vec<char> = value.chars().collect();
    literal_tree(
        &chars,
        &mut |part| lean_string(&part.iter().collect::<String>()),
        &mut |a, b| format!("({a} ++ {b})"),
    )
}

/// Decimal digits of a little-endian base-2^32 number.
fn decimal(mut limbs: Vec<u32>) -> String {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return "0".into();
    }
    let mut groups = Vec::new();
    while !limbs.is_empty() {
        let mut remainder = 0u64;
        for limb in limbs.iter_mut().rev() {
            let current = (remainder << 32) | u64::from(*limb);
            *limb = (current / 1_000_000_000) as u32;
            remainder = current % 1_000_000_000;
        }
        groups.push(remainder as u32);
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
    }
    let mut out = groups.pop().unwrap_or_default().to_string();
    for group in groups.iter().rev() {
        let _ = write!(out, "{group:09}");
    }
    out
}

/// `(unpackChars radix count bits)`: the characters as one numeral, a byte
/// each for ASCII text and 21 bits each otherwise, first character lowest.
pub(crate) fn packed_chars(value: &str) -> String {
    let (width, radix) = if value.is_ascii() {
        (8, 256)
    } else {
        (21, 1 << 21)
    };
    let count = value.chars().count();
    let mut limbs = vec![0u32; (count * width).div_ceil(32) + 1];
    for (i, c) in value.chars().enumerate() {
        let offset = i * width;
        let shifted = u64::from(u32::from(c)) << (offset % 32);
        limbs[offset / 32] |= shifted as u32;
        limbs[offset / 32 + 1] |= (shifted >> 32) as u32;
    }
    format!("(unpackChars {radix} {count} {})", decimal(limbs))
}

/// `slot_numeral`: the hexadecimal numeral of `slots chars 0` for the
/// characters of `value`. Slot `p`, the 21 bits from bit `21 * p`, holds one
/// plus the code point of the character that starts at byte `p`.
pub(crate) fn slot_numeral(value: &str) -> String {
    let mut limbs = vec![0u32; (value.len() * 21).div_ceil(32) + 1];
    for (byte, c) in value.char_indices() {
        let offset = byte * 21;
        let shifted = u64::from(u32::from(c) + 1) << (offset % 32);
        limbs[offset / 32] |= shifted as u32;
        limbs[offset / 32 + 1] |= (shifted >> 32) as u32;
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    let mut out = String::from("0x");
    for (index, limb) in limbs.iter().rev().enumerate() {
        if index == 0 {
            let _ = write!(out, "{limb:x}");
        } else {
            let _ = write!(out, "{limb:08x}");
        }
    }
    if limbs.is_empty() {
        out.push('0');
    }
    out
}

/// A Lean character literal.
pub(crate) fn char_literal(c: char) -> String {
    if c == '\'' {
        return "'\\''".into();
    }
    let quoted = lean_string(c.encode_utf8(&mut [0; 4]));
    format!("'{}'", &quoted[1..quoted.len() - 1])
}

/// A Lean list of character literals.
pub(crate) fn chars_literal(value: &[char]) -> String {
    let items: Vec<String> = value.iter().copied().map(char_literal).collect();
    format!("[{}]", items.join(", "))
}

// --- Physical inputs -------------------------------------------------------

/// One physical input: its wire path, byte offset and checked text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PhysicalFile {
    pub(crate) name: Vec<u8>,
    pub(crate) offset: u64,
    pub(crate) text: String,
}

/// A package owner read from its physical manifest: its path, name,
/// version and dependency edges `(alias, target manifest)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PackageOwner {
    pub(crate) path: String,
    pub(crate) name: String,
    pub(crate) version: String,
    pub(crate) dependencies: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct PackageGraph {
    pub(crate) file: String,
    pub(crate) root: String,
    /// The wire's `legacy_geometry`, checked to be a boolean when quoted.
    pub(crate) legacy_geometry: Json,
    /// Owners in dependency order, each after its dependencies.
    pub(crate) packages: Vec<PackageOwner>,
}

/// The physical layout built from disk independently of the modeled graph.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct PhysicalInputs {
    pub(crate) files: Vec<PhysicalFile>,
    pub(crate) entry: usize,
    pub(crate) graph: PackageGraph,
}

/// The files and packages that the request `wire` records. The caller has
/// compared the request with the files as they are on the disk.
pub(crate) fn physical_inputs(wire: &Json) -> Result<PhysicalInputs, String> {
    let string = |value: &Json| value.as_str().map(str::to_owned).ok_or("expected a string");
    let root = wire.field("root_source")?;
    // A single file with a UTF-8 name is the `file` of the request.
    let default_row = Json::Obj(BTreeMap::from([
        ("path".to_owned(), wire.field("file")?.clone()),
        ("offset".to_owned(), Json::Int("0".into())),
    ]));
    let rows = match root.get("files") {
        None => std::slice::from_ref(&default_row),
        Some(rows) => rows.as_array().ok_or("invalid physical inputs")?,
    };
    let entry_offset = root.field("offset")?.as_u64();
    let mut files = Vec::with_capacity(rows.len());
    let mut entry = None;
    for row in rows {
        let name = match row.field("path")? {
            Json::Str(path) => path.as_bytes().to_vec(),
            path => path
                .as_array()
                .and_then(|items| {
                    let byte = |item: &Json| u8::try_from(item.as_u64()?).ok();
                    items.iter().map(byte).collect()
                })
                .ok_or("invalid physical input path")?,
        };
        let offset = row
            .field("offset")?
            .as_u64()
            .ok_or("invalid physical source offset")?;
        // The row of the entry has no text of its own.
        let text = if entry_offset == Some(offset) {
            entry = Some(files.len());
            root.field("text")?
        } else {
            row.field("text")?
        };
        files.push(PhysicalFile {
            name,
            offset,
            text: string(text)?,
        });
    }
    let mut packages = Vec::new();
    for package in wire.array_field("packages")? {
        let mut dependencies = Vec::new();
        for edge in package.array_field("dependencies")? {
            dependencies.push((
                string(edge.field("alias")?)?,
                string(edge.field("target")?)?,
            ));
        }
        packages.push(PackageOwner {
            path: string(package.field("source")?)?,
            name: string(package.field("name")?)?,
            version: string(package.field("version")?)?,
            dependencies,
        });
    }
    Ok(PhysicalInputs {
        files,
        entry: entry.ok_or("missing physical entry")?,
        graph: PackageGraph {
            file: string(wire.field("file")?)?,
            root: string(wire.field("root")?)?,
            legacy_geometry: wire
                .get("legacy_geometry")
                .cloned()
                .unwrap_or(Json::Bool(false)),
            packages,
        },
    })
}

/// The ordered source texts of `--require-source-program`: every physical
/// text except package manifests, each once, free of the scan triggers.
/// Whether `text` contains no scan trigger, so its pieces prove the scan
/// unnecessary.
pub(crate) fn quiet(text: &str) -> bool {
    TRIGGERS.iter().all(|word| !text.contains(word))
}

/// The statement kinds of the wire that put a realization into the request
/// of `ExactModelSource.check`, and the declaration kind of an exact one.
const REQUEST_KINDS: [&str; 3] = ["exact_geometry", "realization", "affine_realization"];

/// Whether the wire program holds an exact declaration or a realization
/// statement. Then the request of `ExactModelSource.check` is not empty, and
/// the package walk scans every source text with it.
pub(crate) fn has_request(wire: &Json) -> bool {
    match wire {
        Json::Obj(fields) => {
            fields
                .get("kind")
                .and_then(Json::as_str)
                .is_some_and(|kind| REQUEST_KINDS.contains(&kind))
                || fields.values().any(has_request)
        }
        Json::Arr(values) => values.iter().any(has_request),
        _ => false,
    }
}

/// `request`: the program holds an exact declaration or a realization
/// statement, so the kernel scans every text outside the manifests with its
/// request, and only package programs are in the certified fragment.
pub(crate) fn source_texts(
    inputs: &PhysicalInputs,
    manifest: bool,
    request: bool,
) -> Result<Vec<String>, String> {
    require(
        !request || manifest,
        "public source proof scans exact declarations and realizations only in package programs",
    )?;
    let manifests: HashSet<&[u8]> = if manifest {
        inputs
            .graph
            .packages
            .iter()
            .map(|p| p.path.as_bytes())
            .collect()
    } else {
        HashSet::new()
    };
    let mut texts: Vec<String> = Vec::new();
    let mut seen = HashSet::new();
    let mut scanned = 0;
    for file in &inputs.files {
        if manifests.contains(file.name.as_slice()) {
            continue;
        }
        if request || !quiet(&file.text) {
            scanned += file.text.len();
        }
        if seen.insert(file.text.as_str()) {
            texts.push(file.text.clone());
        }
    }
    require(
        scanned <= SCANNED_BYTES,
        &format!(
            "public source proof scans at most {SCANNED_BYTES} bytes of texts with the resource \
             or indexed triggers, or of all texts of a program with exact declarations or \
             realizations"
        ),
    )?;
    Ok(texts)
}

// --- Module texts ------------------------------------------------------------

/// Long strings bound once in the authority module, in first-use order.
#[derive(Default)]
struct Quoter {
    names: HashMap<String, usize>,
    strings: Vec<String>,
}

impl Quoter {
    fn quote(&mut self, value: &str) -> String {
        if value.len() <= BIND_TEXT_CHARS || value.chars().nth(BIND_TEXT_CHARS).is_none() {
            return lean_string(value);
        }
        if let Some(index) = self.names.get(value) {
            return format!("text{index}");
        }
        let index = self.strings.len();
        self.names.insert(value.to_owned(), index);
        self.strings.push(value.to_owned());
        format!("text{index}")
    }

    fn term(&mut self, value: &Json) -> Result<String, String> {
        json_term(value, &mut |text| self.quote(text))
    }
}

/// Insertion-ordered text table.
struct Texts<'a> {
    order: Vec<(&'a str, String)>,
    index: HashMap<&'a str, usize>,
}

impl<'a> Texts<'a> {
    fn get(&self, text: &str) -> Option<&str> {
        self.index.get(text).map(|i| self.order[*i].1.as_str())
    }

    fn insert(&mut self, text: &'a str, name: String) {
        match self.index.get(text) {
            Some(i) => self.order[*i].1 = name,
            None => {
                self.index.insert(text, self.order.len());
                self.order.push((text, name));
            }
        }
    }
}

struct Node {
    name: String,
    sized: String,
    size: usize,
    first: Vec<char>,
    last: Vec<char>,
}

/// Balanced sized texts with shared leaves and joins.
struct SizedText<'a> {
    nodes: Vec<Node>,
    leaves: HashMap<&'a str, usize>,
    joins: HashMap<(usize, usize), usize>,
    lines: Vec<String>,
    batches: Vec<String>,
    scanning: bool,
}

pub(super) fn head(chars: &[char]) -> Vec<char> {
    chars[..chars.len().min(WINDOW)].to_vec()
}

pub(super) fn tail(chars: &[char]) -> Vec<char> {
    chars[chars.len().saturating_sub(WINDOW)..].to_vec()
}

impl<'a> SizedText<'a> {
    fn define(&mut self, size: usize, term: String, first: Vec<char>, last: Vec<char>) -> usize {
        let index = self.nodes.len();
        let name = format!("part{index}");
        let (kind, sized) = if self.scanning {
            let reversed: Vec<char> = last.iter().rev().copied().collect();
            (
                format!(
                    "CheckedSizedText {size} {} {}",
                    chars_literal(&first),
                    chars_literal(&reversed)
                ),
                format!("{name}.sized"),
            )
        } else {
            (
                format!("{{s : String // s.utf8ByteSize = {size}}}"),
                name.clone(),
            )
        };
        self.lines.push(format!("def {name} : {kind} := {term}"));
        self.nodes.push(Node {
            name,
            sized,
            size,
            first,
            last,
        });
        index
    }

    fn leaf(&mut self, chunk: &'a str) -> usize {
        if let Some(&node) = self.leaves.get(chunk) {
            return node;
        }
        let args = format!(
            "{} {} (by with_unfolding_all rfl)",
            lean_string(chunk),
            packed_chars(chunk)
        );
        let term = if self.scanning {
            format!("checkedSizedLiteral {args} (by decide)")
        } else {
            format!("sizedLiteral {args}")
        };
        let chars: Vec<char> = chunk.chars().collect();
        let node = self.define(chunk.len(), term, head(&chars), tail(&chars));
        self.leaves.insert(chunk, node);
        node
    }

    fn join(&mut self, left: usize, right: usize) -> usize {
        if let Some(&node) = self.joins.get(&(left, right)) {
            return node;
        }
        let (l, r) = (&self.nodes[left], &self.nodes[right]);
        let term = if self.scanning {
            format!("appendCheckedSizedText {} {} (by decide)", l.name, r.name)
        } else {
            format!("appendSizedText {} {}", l.sized, r.sized)
        };
        let first = head(&[l.first.as_slice(), r.first.as_slice()].concat());
        let last = tail(&[l.last.as_slice(), r.last.as_slice()].concat());
        let size = l.size + r.size;
        let node = self.define(size, term, first, last);
        self.joins.insert((left, right), node);
        node
    }

    fn flush_full(&mut self) {
        if self.lines.len() >= TEXT_NODES_PER_MODULE {
            self.batches.push(self.lines.join("\n"));
            self.lines.clear();
        }
    }

    /// Visits the leaves of at most [`TEXT_CHARS_PER_LEAF`] characters, then
    /// each level of balanced joins, flushing full batches after every node.
    /// Returns the root.
    fn sized_nodes(&mut self, value: &'a str) -> Option<usize> {
        let mut level = Vec::new();
        let mut last = None;
        let mut start = 0;
        let mut chars = 0;
        for (index, _) in value.char_indices() {
            if chars == TEXT_CHARS_PER_LEAF {
                let node = self.leaf(&value[start..index]);
                level.push(node);
                last = Some(node);
                self.flush_full();
                start = index;
                chars = 0;
            }
            chars += 1;
        }
        if chars > 0 {
            let node = self.leaf(&value[start..]);
            level.push(node);
            last = Some(node);
            self.flush_full();
        }
        while level.len() > 1 {
            let mut parents = Vec::with_capacity(level.len().div_ceil(2));
            for [left, right] in level.as_chunks::<2>().0 {
                let node = self.join(*left, *right);
                parents.push(node);
                last = Some(node);
                self.flush_full();
            }
            if level.len() % 2 == 1 {
                parents.push(level[level.len() - 1]);
            }
            level = parents;
        }
        last
    }
}

/// Topologically ordered definitions of the sized texts `texts`
/// (text, binding name). Equal leaves and joins are shared. Texts that also
/// occur in `source_texts` carry scan witnesses and come first, so a chunk
/// shared with an unscanned text keeps its scan proof.
fn sized_text_batches<'a>(
    texts: &Texts<'a>,
    source_texts: &HashMap<&str, usize>,
) -> Result<Vec<String>, String> {
    let has_scans = texts
        .order
        .iter()
        .any(|(text, _)| source_texts.contains_key(text));
    let mut state = SizedText {
        nodes: Vec::new(),
        leaves: HashMap::new(),
        joins: HashMap::new(),
        lines: vec![
            UNPACK_CHARS.to_owned(),
            "def sizedLiteral (s : String) (cs : List Char) (spelling : s = String.ofList cs) :
    {t : String // t.utf8ByteSize = (cs.map Char.utf8Size).sum} := ⟨s, by
  subst s
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [← List.singleton_append, String.ofList_append, String.utf8ByteSize_append,
      ← String.singleton_eq_ofList, String.utf8ByteSize_singleton, ih]
    rfl⟩

def appendSizedText {m n : Nat}
    (a : {s : String // s.utf8ByteSize = m}) (b : {s : String // s.utf8ByteSize = n}) :
    {s : String // s.utf8ByteSize = m + n} :=
  ⟨a.val ++ b.val, by rw [String.utf8ByteSize_append, a.property, b.property]⟩"
                .to_owned(),
        ],
        batches: Vec::new(),
        scanning: false,
    };
    if has_scans {
        state.lines.push(format!(
            "structure CheckedSizedText (n : Nat) (first last : List Char) where
  sized : {{s : String // s.utf8ByteSize = n}}
  checked : {SCANNER}.Checked sized.val first last

def checkedSizedLiteral (s : String) (cs : List Char) (spelling : s = String.ofList cs)
    (scanned : {SCANNER}.clear cs = true) :
    CheckedSizedText (cs.map Char.utf8Size).sum (cs.take 8) (cs.reverse.take 8) :=
  ⟨sizedLiteral s cs spelling, {SCANNER}.leaf spelling scanned⟩

def appendCheckedSizedText {{m n : Nat}} {{af al bf bl : List Char}}
    (a : CheckedSizedText m af al) (b : CheckedSizedText n bf bl)
    (boundary : {SCANNER}.clear (al.reverse ++ bf) = true) :
    CheckedSizedText (m + n) ((af ++ bf).take 8) ((bl ++ al).take 8) :=
  ⟨appendSizedText a.sized b.sized, {SCANNER}.append a.checked b.checked boundary⟩"
        ));
    }
    // Visit scanned text first so any chunk also used by a manifest still has
    // its scan proof. The manifest itself may contain scanner triggers.
    let mut order: Vec<&(&'a str, String)> = texts.order.iter().collect();
    order.sort_by_key(|(text, _)| !source_texts.contains_key(text));
    for (value, binding) in order {
        let value: &'a str = value;
        let scanned = source_texts.get(value);
        state.scanning = scanned.is_some();
        let root = state.sized_nodes(value).ok_or("empty sized text")?;
        let (root_name, root_sized) = (
            state.nodes[root].name.clone(),
            state.nodes[root].sized.clone(),
        );
        state.lines.push(format!("def {binding} := {root_sized}"));
        if let Some(ordinal) = scanned {
            state.lines.push(format!(
                "theorem sourceQuiet{ordinal} : AssemblyText.mayHaveExactHeaders {binding}.val = false \
                 := {SCANNER}.noExactHeaders {root_name}.checked"
            ));
        }
        state.flush_full();
    }
    if !texts.order.is_empty() && !state.lines.is_empty() {
        state.batches.push(state.lines.join("\n"));
    }
    Ok(state.batches)
}

/// Binds each UTF-8 path label to its full base-256 numeral and tracks every
/// manifest-set insertion. Returns the definitions and the label of each path.
fn manifest_keys(
    owners: &[&str],
    rows: &Json,
    q: &mut Quoter,
    root: &str,
    entry: &PhysicalFile,
) -> Result<(Vec<String>, HashMap<String, usize>), String> {
    let mut labels: Vec<&str> = Vec::new();
    let mut indices: HashMap<String, usize> = HashMap::new();
    let row_paths = rows
        .as_array()
        .ok_or("invalid physical input rows")?
        .iter()
        .map(|row| row.field("path").map(Json::as_str))
        .collect::<Result<Vec<_>, _>>()?;
    for path in owners
        .iter()
        .copied()
        .chain(row_paths.into_iter().flatten())
    {
        if !indices.contains_key(path) {
            indices.insert(path.to_owned(), labels.len());
            labels.push(path);
        }
    }
    let mut definitions = Vec::new();
    let mut parts: HashMap<String, String> = HashMap::new();

    fn path_part(
        value: &[char],
        parts: &mut HashMap<String, String>,
        definitions: &mut Vec<String>,
    ) -> String {
        let key: String = value.iter().collect();
        if let Some(name) = parts.get(&key) {
            return name.clone();
        }
        let term = if value.len() <= LITERAL_LEAF_CHARS {
            format!("⟨{}, by with_unfolding_all rfl⟩", lean_string(&key))
        } else {
            let middle = value.len() / 2;
            let left = path_part(&value[..middle], parts, definitions);
            let right = path_part(&value[middle..], parts, definitions);
            format!("{MANIFEST_PROOF}.appendPath {left} {right}")
        };
        let name = format!("pathPart{}", parts.len());
        parts.insert(key, name.clone());
        definitions.push(format!("def {name} : {MANIFEST_PROOF}.PathPart := {term}"));
        name
    }

    for (i, path) in labels.iter().enumerate() {
        let chars: Vec<char> = path.chars().collect();
        let part = path_part(&chars, &mut parts, &mut definitions);
        let mut numeral = String::from("0x01");
        for byte in path.bytes().rev() {
            let _ = write!(numeral, "{byte:02x}");
        }
        let label = q.quote(path);
        definitions.push(format!(
            "def label{i} : Nat := {numeral}\n\
             theorem pathKey{i} : {MANIFEST_PROOF}.key {label} = label{i} := by rfl\n\
             theorem pathValid{i} : ({label}.isEmpty || {label}.toUTF8.data.contains 0) = false := \
             {part}.property"
        ));
    }
    definitions.push(format!(
        "def names0 : PhysicalSources.ManifestSet := {{}}\n\
         def keys0 : Std.TreeSet Nat := {{}}\n\
         theorem tracked0 : {MANIFEST_PROOF}.Tracks names0 keys0 := {MANIFEST_PROOF}.empty"
    ));
    let read = format!(
        "VastitasOracle.CertificatePackages.manifestOwnerStep {} {} {}",
        q.quote(root),
        entry.offset,
        entry.text.len()
    );
    for (i, owner) in owners.iter().enumerate() {
        let label = indices[*owner];
        let quoted = q.quote(owner);
        definitions.push(format!(
            "def names{next} := names{i}.insert {quoted}\n\
             def keys{next} := keys{i}.insert label{label}\n\
             theorem tracked{next} : {MANIFEST_PROOF}.Tracks names{next} keys{next} := \
             {MANIFEST_PROOF}.insert tracked{i} pathKey{label}\n\
             theorem manifestInsert{i} : {read} names{i} capturedPackage{i} = .ok names{next} := \
             by with_unfolding_all rfl",
            next = i + 1
        ));
        let end = i + 1;
        if end % PACKAGE_ROWS_PER_MODULE == 0 || end == owners.len() {
            let start = i / PACKAGE_ROWS_PER_MODULE * PACKAGE_ROWS_PER_MODULE;
            let prefix: String = (start..end)
                .map(|j| format!("capturedPackage{j} :: "))
                .collect();
            let steps: String = (start..end)
                .map(|j| {
                    format!("VastitasOracle.CertificatePackages.manifestCons manifestInsert{j} (")
                })
                .collect();
            definitions.push(format!(
                "def manifestRows{start} (tail : List Json) := {prefix}tail\n\
                 theorem manifestScan{start} {{tail : List Json}} {{last : PhysicalSources.ManifestSet}} \
                 (rest : tail.foldlM ({read}) names{end} = .ok last) :\n    \
                 (manifestRows{start} tail).foldlM ({read}) names{start} = .ok last :=\n  \
                 {steps}rest{}",
                ")".repeat(end - start)
            ));
        }
    }
    Ok((definitions, indices))
}

struct PhysicalProof {
    batches: Vec<String>,
    rows: String,
    expected_files: String,
    evidence: String,
}

fn object_keys(row: &Json) -> Result<Vec<&str>, String> {
    Ok(row
        .as_object()
        .ok_or("invalid physical input row")?
        .keys()
        .map(String::as_str)
        .collect())
}

/// An exact transition for each physical file, composed in bounded runs.
fn physical_proof(
    wire: &Json,
    inputs: &PhysicalInputs,
    q: &mut Quoter,
    physical: &[String],
    sized_texts: &Texts,
    key_facts: &HashMap<String, usize>,
) -> Result<PhysicalProof, String> {
    let statement = "theorem physicalInputs : PhysicalSources.layout wire = .ok sources := by";
    let rows = match wire.field("root_source")?.get("files") {
        None | Some(Json::Null) => {
            let [file] = inputs.files.as_slice() else {
                return Err("expected one flat physical input".into());
            };
            let text = file.text.as_str();
            let proof = match sized_texts.get(text) {
                Some(binding) => {
                    let quoted_file = q.quote(&inputs.graph.file);
                    let quoted_text = q.quote(text);
                    format!(
                        "  exact VastitasOracle.CertificatePackages.flatSingleLayout wire \
                         {quoted_file} {quoted_text} {} rfl rfl rfl \
                         (by with_unfolding_all rfl) {binding}.property (by decide)",
                        text.len()
                    )
                }
                None => "  with_unfolding_all rfl".into(),
            };
            return Ok(PhysicalProof {
                batches: Vec::new(),
                rows: String::new(),
                expected_files: format!("#[{}]", physical.join(", ")),
                evidence: format!("{statement}\n{proof}"),
            });
        }
        Some(Json::Arr(rows)) => rows,
        Some(_) => return Err("invalid physical input rows".into()),
    };
    let keyed = !key_facts.is_empty();
    let key_of = |path: &str| -> Result<usize, String> {
        key_facts
            .get(path)
            .copied()
            .ok_or_else(|| "missing manifest path key".to_owned())
    };
    let flat = inputs.graph.root == FLAT_OWNER;
    let owners: Vec<&str> = if flat {
        Vec::new()
    } else {
        inputs
            .graph
            .packages
            .iter()
            .map(|p| p.path.as_str())
            .collect()
    };
    let batch_size = if keyed {
        PACKAGE_ROWS_PER_MODULE
    } else {
        ROWS_PER_MODULE
    };
    let quoted_owners: Vec<String> = owners.iter().map(|owner| q.quote(owner)).collect();
    let mut manifests = format!(
        "([{}] : List String).foldl (fun s n => s.insert n) {{}}",
        quoted_owners.join(", ")
    );
    let tracked = format!("tracked{}", owners.len());
    let mut tracked_missing = tracked.clone();
    let mut missing_keys = format!("keys{}", owners.len());
    if keyed {
        manifests = format!("names{}", owners.len());
    }
    let entry_file = inputs
        .files
        .get(inputs.entry)
        .ok_or("missing physical entry")?;
    let table_file = q.quote(&inputs.graph.file);
    let table_root = q.quote(&inputs.graph.root);
    let table_text = q.quote(&entry_file.text);
    let table = format!(
        "⟨{table_file}, {table_root}, {}, {table_text}, {}, manifestNames⟩",
        entry_file.offset,
        rows.len()
    );
    let mut lines = vec![
        "def expectedFiles0 : Array PhysicalSources.File := #[]".to_owned(),
        format!("def manifestNames : PhysicalSources.ManifestSet := {manifests}"),
        format!("def table : PhysicalSources.Table := {table}"),
        "def cursor0 : PhysicalSources.Cursor := {missing := table.manifests}".to_owned(),
    ];
    if keyed {
        lines.push("theorem fileCount0 : expectedFiles0.size = 0 := rfl".into());
    }
    let names: HashSet<&str> = owners.iter().copied().collect();
    let mut entry = String::from("none");
    let mut total = 0usize;
    let mut batches: Vec<String> = Vec::new();
    let mut missing = String::from("table.manifests");
    let mut extent_proofs: HashMap<&str, String> = HashMap::new();
    let entry_text = entry_file.text.as_str();
    let entry_extent = sized_texts.get(entry_text);
    require(
        rows.len() == inputs.files.len(),
        "physical rows differ from files",
    )?;
    for (i, (row, file)) in rows.iter().zip(&inputs.files).enumerate() {
        let (label, offset, text) = (&file.name, file.offset, file.text.as_str());
        lines.push(format!(
            "def expectedFiles{} := expectedFiles{i}.push {}",
            i + 1,
            physical[i]
        ));
        if keyed && i < inputs.entry {
            lines.push(format!(
                "theorem fileCount{next} : expectedFiles{next}.size = {next} := by \
                 simp only [expectedFiles{next}, Array.size_push, fileCount{i}]",
                next = i + 1
            ));
        }
        let name = std::str::from_utf8(label)
            .ok()
            .filter(|name| names.contains(name));
        let previous_tracking = tracked_missing.clone();
        if let Some(name) = name {
            // The manifest's module names its file by this record, so the
            // checkers compare records, never two arrays of different length,
            // when they check the manifest's row (#1039).
            lines.push(format!(
                "abbrev manifestFile{} : PhysicalSources.File := {}",
                i + 1,
                physical[i]
            ));
            lines.push(format!(
                "def missing{} := {missing}.erase {}",
                i + 1,
                q.quote(name)
            ));
            missing = format!("missing{}", i + 1);
            if keyed {
                tracked_missing = format!("trackedMissing{}", i + 1);
                let key = key_of(name)?;
                lines.push(format!(
                    "def missingKeys{} := {missing_keys}.erase label{key}",
                    i + 1
                ));
                missing_keys = format!("missingKeys{}", i + 1);
                lines.push(format!(
                    "theorem {tracked_missing} : {MANIFEST_PROOF}.Tracks {missing} {missing_keys} := \
                     {MANIFEST_PROOF}.erase {previous_tracking} pathKey{key}"
                ));
            }
        }
        // Only the exact canonical wire shape can use the shared decoder proof.
        // Build the JSON from the captured wire and the output cursor from disk.
        let keys = object_keys(row)?;
        let wire_path = row.field("path")?;
        let string_path = wire_path.as_str();
        let entry_shape = keys == ["offset", "path"];
        let file_shape = keys == ["offset", "path", "text"];
        let size = text.len();
        let row_term;
        let proof;
        if flat
            && i == inputs.entry
            && i == 0
            && entry_extent.is_some()
            && entry_shape
            && row.field("offset")? == &Json::Int("0".into())
            && string_path.is_some()
        {
            let entry_extent = entry_extent.unwrap_or_default();
            row_term = format!(
                "VastitasOracle.CertificatePackages.flatEntryRow {}",
                q.quote(string_path.unwrap_or_default())
            );
            proof = format!(
                "VastitasOracle.CertificatePackages.flatEntryStep table.filename table.entryText \
                 table.count {size} {entry_extent}.property rfl (by with_unfolding_all rfl) (by decide)"
            );
        } else if !flat
            && i == inputs.entry
            && (entry_extent.is_some() || keyed)
            && entry_shape
            && string_path.is_some()
        {
            let path = string_path.unwrap_or_default();
            let quoted_path = q.quote(path);
            let extent = match entry_extent {
                Some(extent) => format!("{extent}.property"),
                None => "(by with_unfolding_all rfl)".into(),
            };
            let ordinary = if keyed {
                format!(
                    "(({MANIFEST_PROOF}.contains {tracked} pathKey{}).trans (by decide))",
                    key_of(path)?
                )
            } else {
                "(by with_unfolding_all rfl)".into()
            };
            let after_root = if keyed && i > 0 {
                format!("(by simp only [expectedFiles{i}, Array.isEmpty_push])")
            } else {
                "rfl".into()
            };
            let valid_path = if keyed {
                format!("pathValid{}", key_of(path)?)
            } else {
                "(by with_unfolding_all rfl)".into()
            };
            row_term = format!(
                "VastitasOracle.CertificatePackages.entryRow {} {quoted_path}",
                natural(row.field("offset")?)?
            );
            let step = format!(
                "VastitasOracle.CertificatePackages.packageEntryStep table.root {quoted_path} table.entryText \
                 table.count table.base {total} {size} expectedFiles{i} cursor{i}.entry \
                 table.manifests cursor{i}.missing {extent} \
                 rfl {ordinary} (by decide) {after_root} {valid_path} (by decide)"
            );
            proof = if keyed {
                format!(
                    "by\n  have step := {step}\n  rw [fileCount{i}] at step\n  with_unfolding_all exact step"
                )
            } else {
                step
            };
        } else if flat && i != inputs.entry && file_shape && string_path.is_some() {
            if !extent_proofs.contains_key(text) {
                extent_proofs.insert(text, format!("fileExtent{i}"));
                let extent = match sized_texts.get(text) {
                    Some(binding) => format!("{binding}.property"),
                    None => "by with_unfolding_all rfl".into(),
                };
                let quoted = q.quote(text);
                lines.push(format!(
                    "theorem fileExtent{i} : {quoted}.utf8ByteSize = {size} := {extent}"
                ));
            }
            let quoted_path = q.quote(string_path.unwrap_or_default());
            let offset_term = natural(row.field("offset")?)?;
            let wire_text = q.quote(row.str_field("text")?);
            row_term = format!(
                "VastitasOracle.CertificatePackages.flatLibraryRow {offset_term} {quoted_path} {wire_text}"
            );
            let quoted_text = q.quote(text);
            proof = format!(
                "VastitasOracle.CertificatePackages.flatLibraryStep table.filename table.entryText \
                 {quoted_path} {quoted_text} table.count table.base \
                 {offset} {total} {size} expectedFiles{i} cursor{i}.entry {} \
                 rfl rfl (by with_unfolding_all rfl) rfl",
                extent_proofs[text]
            );
        } else if i != inputs.entry && file_shape {
            let raw = q.term(wire_path)?;
            let wire_text = q.quote(row.str_field("text")?);
            row_term = format!(
                "VastitasOracle.CertificatePackages.fileRow {} ({raw}) {wire_text}",
                natural(row.field("offset")?)?
            );
            let extent = match sized_texts.get(text) {
                Some(binding) => format!("{binding}.property"),
                None => "(by with_unfolding_all rfl)".into(),
            };
            match string_path {
                Some(path) if keyed => {
                    let key = key_of(path)?;
                    let fact = format!("pathKey{key}");
                    let known = name.is_some();
                    let role = if known { "true" } else { "false" };
                    let contained =
                        format!("(({MANIFEST_PROOF}.contains {tracked} {fact}).trans (by decide))");
                    let fresh = if known {
                        format!(
                            "(fun _ => ({MANIFEST_PROOF}.contains {previous_tracking} {fact}).trans (by decide))"
                        )
                    } else {
                        "(by decide)".into()
                    };
                    let first = if i > 0 {
                        format!(
                            "(by simp only [cursor{i}, expectedFiles{i}, Array.isEmpty_push, Bool.false_and])"
                        )
                    } else {
                        "(by with_unfolding_all rfl)".into()
                    };
                    let quoted_path = q.quote(path);
                    let quoted_text = q.quote(text);
                    proof = format!(
                        "VastitasOracle.CertificatePackages.namedPackageFileStep table cursor{i} {quoted_path} \
                         {wire_text} {quoted_text} {size} {role} (by with_reducible rfl) rfl {extent} (by decide) \
                         pathValid{key} {contained} {fresh} (by decide) {first}"
                    );
                }
                _ => {
                    let quoted_text = q.quote(text);
                    proof = format!(
                        "VastitasOracle.CertificatePackages.nonEntryFileStep table cursor{i} ({raw}) \
                         ({} : PhysicalSources.File).path {wire_text} {quoted_text} {missing} {size} \
                         (by with_reducible rfl) rfl {extent} (by decide) (by with_unfolding_all rfl)",
                        physical[i]
                    );
                }
            }
        } else {
            row_term = q.term(row)?;
            proof = "by with_unfolding_all rfl".into();
        }
        lines.push(format!("def row{i} : Json := {row_term}"));
        if i == inputs.entry {
            entry = format!("some {i}");
        }
        total += size;
        lines.push(format!(
            "def cursor{next} : PhysicalSources.Cursor := \
             ⟨expectedFiles{next}, {}, {total}, {entry}, {missing}⟩",
            offset + size as u64 + 1,
            next = i + 1
        ));
        lines.push(format!(
            "theorem rowStep{i} : table.step cursor{i} row{i} = .ok cursor{} := {proof}",
            i + 1
        ));
        let end = i + 1;
        if end % batch_size == 0 || end == rows.len() {
            let start = batches.len() * batch_size;
            let prefix: String = (start..end).map(|j| format!("row{j} :: ")).collect();
            let steps: String = (start..end)
                .map(|j| format!("VastitasOracle.CertificatePackages.prepend_row rowStep{j} ("))
                .collect();
            lines.push(format!(
                "def rowsFrom{start} (tail : List Json) := {prefix}tail"
            ));
            lines.push(format!(
                "theorem scanFrom{start} {{tail : List Json}} {{last : PhysicalSources.Cursor}}"
            ));
            lines.push(format!(
                "    (h : tail.foldlM table.step cursor{end} = .ok last) :"
            ));
            lines.push(format!(
                "    (rowsFrom{start} tail).foldlM table.step cursor{start} = .ok last :="
            ));
            lines.push(format!("  {steps}h{}", ")".repeat(end - start)));
            batches.push(lines.join("\n"));
            lines.clear();
        }
    }
    let starts: Vec<usize> = (0..rows.len()).step_by(batch_size).collect();
    let data = format!(
        "{}[]{}",
        starts
            .iter()
            .map(|s| format!("rowsFrom{s} ("))
            .collect::<String>(),
        ")".repeat(starts.len())
    );
    let scan = format!(
        "{}by rfl{}",
        starts
            .iter()
            .map(|s| format!("scanFrom{s} ("))
            .collect::<String>(),
        ")".repeat(starts.len())
    );
    let mut prepare = String::from("by with_unfolding_all rfl");
    if let (true, Some(extent)) = (flat, entry_extent) {
        prepare = format!(
            "VastitasOracle.CertificatePackages.flatTableHeader wire table.filename table.entryText \
             rows table.count {} rfl rfl rfl {extent}.property (by decide) rfl \
             (by decide) (by decide)",
            entry_text.len()
        );
    } else if entry_extent.is_some() || keyed {
        let extent = match entry_extent {
            Some(extent) => format!("{extent}.property"),
            None => "(by with_unfolding_all rfl)".into(),
        };
        let mut checked = String::from("(by with_unfolding_all rfl)");
        if keyed {
            let blocks: Vec<usize> = (0..owners.len()).step_by(PACKAGE_ROWS_PER_MODULE).collect();
            let wire_rows = format!(
                "{}[]{}",
                blocks
                    .iter()
                    .map(|s| format!("manifestRows{s} ("))
                    .collect::<String>(),
                ")".repeat(blocks.len())
            );
            let receipts = format!(
                "{}by rfl{}",
                blocks
                    .iter()
                    .map(|s| format!("manifestScan{s} ("))
                    .collect::<String>(),
                ")".repeat(blocks.len())
            );
            checked = format!(
                "(by rw [VastitasOracle.CertificatePackages.manifestFold (rows := {wire_rows}) \
                 _ _ _ (by with_unfolding_all rfl)]; exact {receipts})"
            );
        }
        prepare = format!(
            "VastitasOracle.CertificatePackages.packageTableHeader wire table.root table.entryText \
             table.base {} rows table.manifests rfl rfl rfl rfl {extent} \
             (by decide) (by decide) (by decide) (by decide) {checked}",
            entry_text.len()
        );
    }
    let finish = if keyed {
        format!(
            "  · exact VastitasOracle.CertificatePackages.finishWithEmptyManifests \
             ({MANIFEST_PROOF}.isEmpty {tracked_missing} (by decide))"
        )
    } else if flat {
        "  · rfl".into()
    } else {
        // Labels `name@version/Vastitas.toml` often have one length, and the
        // manifest set then compares their bytes, which `rfl` does not unfold
        // (#1046).
        "  · with_unfolding_all rfl".into()
    };
    let evidence = [
        format!("theorem prepared : PhysicalSources.prepare wire = .ok (.inr (table, rows)) := {prepare}"),
        statement.to_owned(),
        format!(
            "  apply VastitasOracle.CertificatePackages.table_layout prepared (last := cursor{})",
            rows.len()
        ),
        format!("  · exact {scan}"),
        finish,
    ]
    .join("\n");
    Ok(PhysicalProof {
        batches,
        rows: format!("def rows : Array Json := ({data}).toArray"),
        expected_files: format!("expectedFiles{}", rows.len()),
        evidence,
    })
}

/// The wire with the exact checked rows, preserving every other field.
fn physical_wire(wire: &Json, q: &mut Quoter, package_rows: &[String]) -> Result<String, String> {
    let root_source = wire.field("root_source")?;
    let root_fields = root_source
        .as_object()
        .ok_or("invalid physical input rows")?;
    // Each package is the row the source modules declare, so the authority
    // spells no second copy of the functions (#1061).
    let rows: Vec<String> = if package_rows.is_empty() {
        (0..wire.array_field("packages")?.len())
            .map(|i| format!("Source.packageRow{i}"))
            .collect()
    } else {
        package_rows.to_vec()
    };
    let packages = format!(".arr #[{}]", rows.join(", "));
    let root;
    let mut replacements = vec![("packages", packages.as_str())];
    if root_fields.contains_key("files") {
        root = json_object(root_fields, &[("files", ".arr rows")], &mut |text| {
            q.quote(text)
        })?;
        replacements.push(("root_source", root.as_str()));
    }
    let fields = wire
        .as_object()
        .ok_or("expected a JSON object for the wire")?;
    json_object(fields, &replacements, &mut |text| q.quote(text))
}

/// Package projection definitions, captured row names and owner names.
struct Projections {
    definitions: Vec<String>,
    wire_rows: Vec<String>,
    owners: Vec<String>,
}

/// Checks each captured JSON row against its decoded package and each
/// physical owner against its metadata.
fn package_projections(packages: &[Json], graph_rows: &[String]) -> Result<Projections, String> {
    let mut definitions = Vec::new();
    let mut wire_rows = Vec::new();
    let mut owners = Vec::new();
    for (i, graph_row) in graph_rows.iter().enumerate().take(packages.len()) {
        let wire_name = format!("capturedPackage{i}");
        let owner = format!("physicalOwner{i}");
        let value = format!("Source.packageValue{i}");
        definitions.push(format!(
            "def {wire_name} : Json := Source.packageRow{i}\n\
             theorem samePackage{i} : {wire_name} = Source.packageRow{i} := by with_unfolding_all rfl\n\
             def {owner} : Namespace.PackageId × List (String × String) := {graph_row}\n\
             theorem sameOwner{i} : ({value}.id, VastitasOracle.CertificatePackages.edges \
             {value}.dependencies) = {owner} := by with_unfolding_all rfl"
        ));
        wire_rows.push(wire_name);
        owners.push(owner);
    }
    require(
        packages.len() == graph_rows.len(),
        "package rows differ from physical owners",
    )?;
    Ok(Projections {
        definitions,
        wire_rows,
        owners,
    })
}

/// Right-nests `items` with the binary term `join`, such as `a ++ (b ++ c)`.
fn nested(items: &[String], join: impl Fn(&str, &str) -> String) -> String {
    let mut iter = items.iter().rev();
    let mut term = iter.next().cloned().unwrap_or_default();
    for item in iter {
        term = join(item, &term);
    }
    term
}

/// The prelude, the section of each function and `main` of printed lines.
type Sections<'a> = (&'a [&'a str], Vec<&'a [&'a str]>, &'a [&'a str]);

/// The printed body lines split into the prelude, one section per function
/// and `main`, where the kernel's reader splits them (`verify.py`
/// `function_sections`).
fn function_sections<'a>(lines: &'a [&'a str], count: usize) -> Result<Sections<'a>, String> {
    let starts: Vec<usize> = (0..lines.len())
        .filter(|&i| lines[i].starts_with("; boxed ("))
        .collect();
    let mains: Vec<usize> = (0..lines.len())
        .filter(|&i| lines[i] == "define i32 @main() {")
        .collect();
    require(
        starts.len() == count
            && mains.len() == 1
            && starts.last().is_none_or(|&last| mains[0] > last),
        "unexpected boxed function lines",
    )?;
    let mut bounds = starts;
    bounds.push(mains[0]);
    let sections = bounds.windows(2).map(|w| &lines[w[0]..w[1]]).collect();
    Ok((&lines[..bounds[0]], sections, &lines[mains[0]..]))
}

/// Consecutive functions whose printed lines fill at most
/// [`LINE_CHUNK_BYTES`] (`verify.py` `line_chunks`).
fn line_chunks(sections: &[&[&str]]) -> Vec<Vec<usize>> {
    chunks_within(sections, LINE_CHUNK_BYTES)
}

/// Consecutive sections whose printed lines fill at most `budget` bytes; a
/// longer section forms a chunk alone.
fn chunks_within(sections: &[&[&str]], budget: usize) -> Vec<Vec<usize>> {
    let mut chunks = Vec::new();
    let mut pending: Vec<usize> = Vec::new();
    let mut size = 0;
    for (index, section) in sections.iter().enumerate() {
        let length: usize = section.iter().map(|line| line.len() + 1).sum();
        if !pending.is_empty() && size + length > budget {
            chunks.push(std::mem::take(&mut pending));
            size = 0;
        }
        pending.push(index);
        size += length;
    }
    if !pending.is_empty() {
        chunks.push(pending);
    }
    chunks
}

/// One function can exceed the budget on its own. Check its instructions in
/// consecutive pieces, then compare the assembled lines with the actual LLVM
/// section. The oracle proves the order of globals, calls and releases (#1068).
fn printed_function(
    chunk: usize,
    id: usize,
    f: &Json,
    lines: &str,
) -> Result<Vec<(String, String)>, String> {
    let params = f.array_field("params")?;
    let args = params.iter().map(kind).collect::<Result<Vec<_>, _>>()?;
    let result = kind(f.field("result")?)?;
    let slot = natural(f.field("slot")?)?;
    let mut pieces = Vec::new();
    let mut proofs = Vec::new();
    let mut modules = Vec::new();
    for (j, part) in f.array_field("ops")?.chunks(OPS_PER_PIECE).enumerate() {
        let steps = part
            .iter()
            .map(instruction)
            .collect::<Result<Vec<_>, _>>()?;
        let start = params.len() + j * OPS_PER_PIECE;
        let index = format!("{chunk}_{j}");
        modules.push((
            format!("LLVMOps{index}"),
            format!(
                "def ops{index} : List ExactProgram.Instruction := [{}]\n\
                 def piece{index} := kernel_decode% (VastitasOracle.BoxedLines.spell {id} {slot} {start} ops{index})",
                steps.join(", ")
            ),
        ));
        pieces.push(format!("ops{index}"));
        proofs.push(format!("(VastitasOracle.BoxedLines.checked piece{index})"));
    }
    require(!pieces.is_empty(), "empty split function")?;
    let ops = nested(&pieces, |a, b| format!("{a} ++ ({b})"));
    let proof = nested(&proofs, |a, b| {
        format!("(VastitasOracle.BoxedLines.append {a} kernel_rfl% {b})")
    });
    modules.push((
        format!("LLVMLines{chunk}"),
        format!(
            "def llvmFn{chunk} : ExactProgram.Function := ⟨[{}], {result}, {ops}, {slot}⟩\n\
             def llvmFns{chunk} : List ExactProgram.Function := [llvmFn{chunk}]\n\
             def linesChunk{chunk} : List String := boxed_lines% [{lines}]\n\
             theorem printedChunk{chunk} : ExactProgram.functionsLines llvmFns{chunk} {id} = linesChunk{chunk} :=\n  \
             VastitasOracle.BoxedLines.single (f := llvmFn{chunk}) {proof} kernel_rfl%",
            args.join(", ")
        ),
    ));
    Ok(modules)
}

fn module_source(namespace: &str, dependency: &str, body: &str, extra: &[&str]) -> String {
    let mut imports = format!("import {dependency}");
    for name in extra {
        let _ = write!(imports, "\nimport {name}");
    }
    format!(
        "{imports}
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel VastitasKernel.LLVM VastitasOracle.{namespace}
{body}
end VastitasProof
"
    )
}

fn python_bytes(values: &[u8]) -> String {
    let items: Vec<String> = values.iter().map(u8::to_string).collect();
    format!("[{}]", items.join(", "))
}

/// The modules that state the certificate's obligation, in dependency order:
/// sized physical texts, package projections, manifest keys, physical row
/// batches and `Authority`. `revision` is the publication's function
/// revision, `model` the graph printed by `Capture.lean`, `data` the LLVM
/// bytes and `source_texts` the texts of `--require-source-program`
/// (ordinal = position), or empty.
pub(crate) fn authority_modules(
    revision: &Json,
    model: &Json,
    triple: &str,
    layout: &str,
    data: &[u8],
    sources: &PhysicalInputs,
    source_texts: &[String],
) -> Result<Vec<(String, String)>, String> {
    // Only closed data is interpolated. All identifiers and proof syntax are fixed.
    let mut q = Quoter::default();
    let header_lines: Vec<&[u8]> = data.splitn(3, |b| *b == b'\n').collect();
    require(header_lines.len() == 3, "incomplete printed header")?;
    let header_bytes = python_bytes(&data[..header_lines[0].len() + header_lines[1].len() + 2]);
    let body_text =
        std::str::from_utf8(header_lines[2]).map_err(|_| "LLVM body is not UTF-8".to_owned())?;
    let body: Vec<&str> = body_text.split('\n').collect();
    require(
        body.len() >= 3 && body[0].is_empty() && body[body.len() - 1].is_empty(),
        "noncanonical body delimiters",
    )?;
    let model_fields = model
        .as_object()
        .ok_or("expected a JSON object for the model")?;
    let flow = model_fields.get("kind") == Some(&Json::Str("flow".into()));
    let finite = model_fields.get("kind") == Some(&Json::Str("finite".into()));
    require(
        !finite || data.len() <= FINITE_MODULE_BYTES,
        &format!("the finite LLVM module exceeds {FINITE_MODULE_BYTES} bytes"),
    )?;
    let storage = model_fields.get("kind") == Some(&Json::Str("storage".into()));
    require(
        !storage || data.len() <= STORAGE_MODULE_BYTES,
        &format!("the storage LLVM module exceeds {STORAGE_MODULE_BYTES} bytes"),
    )?;
    let entry_status = model_fields.get("kind") == Some(&Json::Str("entry".into()));
    let dispatch = model_fields.get("kind") == Some(&Json::Str("dispatch".into()));
    require(
        !dispatch || data.len() <= DISPATCH_MODULE_BYTES,
        &format!("the dispatch LLVM module exceeds {DISPATCH_MODULE_BYTES} bytes"),
    )?;
    let library = model_fields.get("kind") == Some(&Json::Str("library".into()));
    let forward = model_fields.get("kind") == Some(&Json::Str("forward".into()));
    let lookup = model_fields.get("kind") == Some(&Json::Str("lookup".into()));
    let binary = model_fields.get("kind") == Some(&Json::Str("binary".into()));
    // A library without `main` has no integer result.
    let no_main = library || forward || lookup || binary;
    require(
        !no_main || data.len() <= LIBRARY_MODULE_BYTES,
        &format!("the library LLVM module exceeds {LIBRARY_MODULE_BYTES} bytes"),
    )?;
    // These kinds state their module in fields of their own.
    let own_module = entry_status || dispatch || no_main;
    // Keep LLVM lines as literal strings for direct comparison in the export
    // checker. Source text still uses shared bindings and balanced appends.
    let body_lines = &body[1..body.len() - 1];
    let literal = |rows: &[&str]| -> String {
        rows.iter()
            .map(|line| lean_string(line))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let lines = literal(body_lines);
    let revision_fields = revision
        .as_object()
        .ok_or("expected a JSON object for the revision")?;
    let mut fields = Vec::new();
    for (key, value) in revision_fields {
        let quoted = q.quote(key);
        let term = if key == "input" {
            "wire".to_owned()
        } else {
            q.term(value)?
        };
        fields.push(format!("({quoted}, {term})"));
    }
    let rev = fields.join(", ");
    let (files, entry, graph) = (&sources.files, sources.entry, &sources.graph);
    let mut package_rows = Vec::new();
    for owner in &graph.packages {
        let path = q.quote(&owner.path);
        let name = q.quote(&owner.name);
        let version = q.quote(&owner.version);
        let mut edges = Vec::new();
        for (alias, target) in &owner.dependencies {
            let alias = q.quote(alias);
            let target = q.quote(target);
            edges.push(format!("({alias}, {target})"));
        }
        package_rows.push(format!(
            "(⟨{path}, {name}, {version}⟩, [{}])",
            edges.join(", ")
        ));
    }
    let Json::Bool(legacy_geometry) = graph.legacy_geometry else {
        return Err("invalid compatibility profile".into());
    };
    let mut package_definitions = Vec::new();
    let mut captured_rows = Vec::new();
    let wire_input = revision.field("input")?;
    if graph.packages.len() > INLINE_PACKAGES {
        let projections = package_projections(wire_input.array_field("packages")?, &package_rows)?;
        package_definitions = projections.definitions;
        captured_rows = projections.wire_rows;
        package_rows = projections.owners;
    }
    let graph_file = q.quote(&graph.file);
    let graph_root = q.quote(&graph.root);
    let package_graph = format!(
        "⟨{graph_file}, {graph_root}, {legacy_geometry}, [{}]⟩",
        package_rows.join(", ")
    );
    let mut physical = Vec::with_capacity(files.len());
    for file in files {
        let label = match std::str::from_utf8(&file.name) {
            Ok(name) => format!("{}.toUTF8", q.quote(name)),
            Err(_) => format!("ByteArray.mk #{}", python_bytes(&file.name)),
        };
        let text = q.quote(&file.text);
        physical.push(format!("⟨{label}, {}, {text}⟩", file.offset));
    }
    let namespace = if flow {
        "FlowCertificate"
    } else if finite {
        "FiniteCertificate"
    } else if storage {
        "StorageCertificate"
    } else if entry_status {
        "EntryCertificate"
    } else if dispatch {
        "DispatchCertificate"
    } else if library {
        "LibraryCertificate"
    } else if forward {
        "ForwardCertificate"
    } else if lookup {
        "LookupCertificate"
    } else if binary {
        "BinaryCertificate"
    } else {
        "BoxedCertificate"
    };
    let code_type = if flow { "ExactFlow" } else { "ExactProgram" };
    let mut functions = Vec::new();
    // An exit-status entry, a Bool dispatch or a library states its module in
    // fields of its own; its function names only count the printed
    // definitions.
    let boxed_functions: &[Json] = if own_module {
        &[]
    } else {
        model.array_field("functions")?
    };
    for f in boxed_functions {
        if finite {
            functions.push(finite_function(f)?);
            continue;
        }
        if flow {
            let blocks = f
                .array_field("blocks")?
                .iter()
                .map(flow_block)
                .collect::<Result<Vec<_>, _>>()?;
            functions.push(format!(
                "⟨{}, #[{}]⟩",
                kind(f.field("result")?)?,
                blocks.join(", ")
            ));
            continue;
        }
        let args = f
            .array_field("params")?
            .iter()
            .map(kind)
            .collect::<Result<Vec<_>, _>>()?;
        let steps = f
            .array_field("ops")?
            .iter()
            .map(instruction)
            .collect::<Result<Vec<_>, _>>()?;
        functions.push(format!(
            "⟨[{}], {}, [{}], {}⟩",
            args.join(", "),
            kind(f.field("result")?)?,
            steps.join(", "),
            natural(f.field("slot")?)?
        ));
    }
    let mut output_sites = String::new();
    if flow {
        let mut sites = Vec::new();
        if let Some(outputs) = model_fields.get("outputs") {
            for site in outputs.as_array().ok_or("invalid output descriptors")? {
                let Some([block, label]) = site.as_array() else {
                    return Err("invalid output descriptor".into());
                };
                let label = match label {
                    Json::Null => "none".to_owned(),
                    Json::Str(s) => format!("some {}", q.quote(s)),
                    _ => return Err("invalid output label".into()),
                };
                sites.push(format!("({}, {label})", natural(block)?));
            }
        }
        // The last field lists the calls of indexed primitives. The driver
        // refuses a module with such calls, so a certified module has none.
        output_sites = format!(", #[{}], #[]", sites.join(", "));
    }
    let wire = physical_wire(wire_input, &mut q, &captured_rows)?;
    let triple_term = q.quote(triple);
    let layout_term = q.quote(layout);
    let mut sized_texts = Texts {
        order: Vec::new(),
        index: HashMap::new(),
    };
    for file in files {
        if file.text.chars().nth(INLINE_TEXT_CHARS).is_some() {
            let index = q.names.get(&file.text).ok_or("unbound sized text")?;
            sized_texts.insert(&file.text, format!("text{index}Sized"));
        }
    }
    let owners: Vec<&str> = graph.packages.iter().map(|p| p.path.as_str()).collect();
    let (definitions, key_facts) = if owners.len() > INLINE_PACKAGES {
        let entry_file = files.get(entry).ok_or("missing physical entry")?;
        manifest_keys(
            &owners,
            revision
                .field("input")?
                .field("root_source")?
                .field("files")?,
            &mut q,
            &graph.root,
            entry_file,
        )?
    } else {
        (Vec::new(), HashMap::new())
    };
    let proof = physical_proof(
        revision.field("input")?,
        sources,
        &mut q,
        &physical,
        &sized_texts,
        &key_facts,
    )?;
    // The public wire, physical manifest set and projection of the decoded
    // package all refer to these paths. Use the decoder's literal spelling
    // so comparing a wide dependency list need not reduce every joined path.
    let owner_paths: HashSet<&str> = if owners.len() > INLINE_PACKAGES {
        owners.iter().copied().collect()
    } else {
        HashSet::new()
    };
    let bindings: Vec<String> = q
        .strings
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let binding = match sized_texts.get(value) {
                Some(sized) => format!("{sized}.val"),
                None if owner_paths.contains(value.as_str()) => lean_string(value),
                None => string_literal(value),
            };
            format!("def text{index} : String := {binding}")
        })
        .collect();
    let bindings = bindings.join("\n");
    let mut dependency = if flow {
        "VastitasOracle.FlowCertificate.Subject".to_owned()
    } else if finite {
        "VastitasOracle.FiniteCertificate.Subject".to_owned()
    } else if storage {
        "VastitasOracle.StorageCertificate.Subject".to_owned()
    } else if entry_status {
        "VastitasOracle.EntryCertificate.Subject".to_owned()
    } else if dispatch {
        "VastitasOracle.DispatchCertificate.Subject".to_owned()
    } else if library {
        "VastitasOracle.LibraryCertificate.Subject".to_owned()
    } else if forward {
        "VastitasOracle.ForwardCertificate.Subject".to_owned()
    } else if lookup {
        "VastitasOracle.LookupCertificate.Subject".to_owned()
    } else if binary {
        "VastitasOracle.BinaryCertificate.Subject".to_owned()
    } else {
        "VastitasOracle.BoxedCertificate".to_owned()
    };
    let mut out = Vec::new();

    // Small packages need a single Lean invocation. At larger sizes each batch
    // imports its predecessor, preserving every checked row in the final export.
    let mut scanned: HashMap<&str, usize> = source_texts
        .iter()
        .enumerate()
        .map(|(i, text)| (text.as_str(), i))
        .collect();
    require(scanned.len() == source_texts.len(), "repeated source text")?;
    // Only texts without a trigger carry the piecewise scan proof.
    scanned.retain(|text, _| quiet(text));
    let mut scan_import: &[&str] = if sized_texts
        .order
        .iter()
        .any(|(text, _)| scanned.contains_key(text))
    {
        &[SCANNER]
    } else {
        &[]
    };
    for (index, batch) in sized_text_batches(&sized_texts, &scanned)?
        .into_iter()
        .enumerate()
    {
        let name = format!("PhysicalText{index}");
        out.push((
            name.clone(),
            module_source(namespace, &dependency, &batch, scan_import),
        ));
        dependency = name;
        scan_import = &[];
    }
    let mut parts = vec![bindings];
    let source_import: &[&str] = if package_definitions.is_empty() {
        &[]
    } else {
        &["SourceFields"]
    };
    // Each batch module is named by the first definition it holds.
    for (n, chunk) in package_definitions
        .chunks(PACKAGE_ROWS_PER_MODULE)
        .enumerate()
    {
        parts.extend(chunk.iter().cloned());
        if package_definitions.len() > PACKAGE_ROWS_PER_MODULE {
            let name = format!("PackageProjection{}", n * PACKAGE_ROWS_PER_MODULE);
            out.push((
                name.clone(),
                module_source(namespace, &dependency, &parts.join("\n"), &["SourceFields"]),
            ));
            dependency = name;
            parts.clear();
        }
    }
    for (n, chunk) in definitions.chunks(PACKAGE_ROWS_PER_MODULE).enumerate() {
        parts.extend(chunk.iter().cloned());
        if definitions.len() > PACKAGE_ROWS_PER_MODULE {
            let name = format!("ManifestKeys{}", n * PACKAGE_ROWS_PER_MODULE);
            out.push((
                name.clone(),
                module_source(namespace, &dependency, &parts.join("\n"), source_import),
            ));
            dependency = name;
            parts.clear();
        }
    }
    let batch_count = proof.batches.len();
    for (index, batch) in proof.batches.into_iter().enumerate() {
        parts.push(batch);
        if batch_count > 1 {
            let name = format!("PhysicalBatch{index}");
            out.push((
                name.clone(),
                module_source(namespace, &dependency, &parts.join("\n"), source_import),
            ));
            dependency = name;
            parts.clear();
        }
    }
    // The steps of a storage module, then one module per chunk of
    // consecutive steps that checks their printed lines.
    let mut storage_lines = None;
    if storage {
        let ops = model
            .array_field("steps")?
            .iter()
            .map(storage_op)
            .collect::<Result<Vec<_>, _>>()?;
        if ops.is_empty() {
            storage_lines = Some(None);
        } else {
            let (prelude, sections, closing) = step_sections(body_lines, ops.len())?;
            let chunks = chunks_within(&sections, STORAGE_CHUNK_BYTES);
            let names = |prefix: &str| -> Vec<String> {
                (0..chunks.len()).map(|c| format!("{prefix}{c}")).collect()
            };
            let all_ops = nested(&names("storageOps"), |a, b| format!("{a} ++ ({b})"));
            let mut steps = Vec::new();
            for (c, members) in chunks.iter().enumerate() {
                let terms: Vec<&str> = members.iter().map(|&i| ops[i].as_str()).collect();
                steps.push(format!(
                    "def storageOps{c} : List MidIR.StorageEffects.Op := [{}]",
                    terms.join(", ")
                ));
            }
            steps.push(format!(
                "def storagePool : DiagonalConstant.Pool := StorageModule.constantsOf ({all_ops})"
            ));
            out.push((
                "StorageSteps".to_owned(),
                module_source(namespace, &dependency, &steps.join("\n"), &[]),
            ));
            dependency = "StorageSteps".to_owned();
            for (c, members) in chunks.iter().enumerate() {
                let name = format!("StorageLines{c}");
                let printed: Vec<&str> = members
                    .iter()
                    .flat_map(|&i| sections[i].iter().copied())
                    .collect();
                let body = format!(
                    "def linesChunk{c} : List String := [{}]\n\
                     theorem printedChunk{c} : StorageModule.stepLines storagePool {} storageOps{c} = \
                     linesChunk{c} := kernel_rfl%",
                    literal(&printed),
                    members[0]
                );
                out.push((
                    name.clone(),
                    module_source(namespace, &dependency, &body, &[]),
                ));
                dependency = name;
            }
            let chunk_lines = nested(&names("linesChunk"), |a, b| format!("{a} ++ ({b})"));
            let chained = nested(&names("printedChunk"), |a, b| {
                format!("(VastitasOracle.StorageCertificate.lines_append {a} kernel_rfl% {b})")
            });
            storage_lines = Some(Some((
                all_ops,
                literal(prelude),
                literal(closing),
                chunk_lines,
                chained,
            )));
        }
    }
    // Each module checks the printed lines of consecutive boxed functions.
    let mut boxed_lines = None;
    if !flow && !finite && !storage && !own_module {
        let (prelude, sections, closing) = function_sections(body_lines, functions.len())?;
        let chunks = line_chunks(&sections);
        for (c, members) in chunks.iter().enumerate() {
            let name = format!("LLVMLines{c}");
            let fns: Vec<&str> = members.iter().map(|&i| functions[i].as_str()).collect();
            let printed: Vec<&str> = members
                .iter()
                .flat_map(|&i| sections[i].iter().copied())
                .collect();
            if let [id] = members.as_slice()
                && boxed_functions[*id].array_field("ops")?.len() > OPS_PER_PIECE
            {
                for (part, text) in
                    printed_function(c, *id, &boxed_functions[*id], &literal(&printed))?
                {
                    out.push((
                        part.clone(),
                        module_source(namespace, &dependency, &text, &[]),
                    ));
                    dependency = part;
                }
                continue;
            }
            let body = format!(
                "def llvmFns{c} : List ExactProgram.Function := [{}]\n\
                 def linesChunk{c} : List String := boxed_lines% [{}]\n\
                 theorem printedChunk{c} : ExactProgram.functionsLines llvmFns{c} {} = \
                 linesChunk{c} := kernel_rfl%",
                fns.join(", "),
                literal(&printed),
                members[0]
            );
            out.push((
                name.clone(),
                module_source(namespace, &dependency, &body, &[]),
            ));
            dependency = name;
        }
        let names = |prefix: &str| -> Vec<String> {
            (0..chunks.len()).map(|c| format!("{prefix}{c}")).collect()
        };
        let fns = nested(&names("llvmFns"), |a, b| format!("{a} ++ ({b})"));
        let chunk_lines = nested(&names("linesChunk"), |a, b| format!("{a} ++ ({b})"));
        let chained = nested(&names("printedChunk"), |a, b| {
            format!("(VastitasOracle.BoxedCertificate.lines_append {a} kernel_rfl% {b})")
        });
        boxed_lines = Some((
            fns,
            literal(prelude),
            literal(closing),
            chunk_lines,
            chained,
        ));
    }
    let mut header_theorem = String::new();
    let mut header_match =
        String::from("(by with_unfolding_all rfl : ResourceSource.Wire.requestFields wire = _)");
    let mut graph_evidence = String::from("by with_unfolding_all rfl");
    if !captured_rows.is_empty() {
        let equal_rows: Vec<String> = (0..captured_rows.len())
            .map(|i| format!("samePackage{i}"))
            .collect();
        let equal_owners: Vec<String> = (0..captured_rows.len())
            .map(|i| format!("sameOwner{i}"))
            .collect();
        let flag = match wire_input.get("legacy_geometry") {
            None | Some(Json::Bool(false)) => "false",
            Some(Json::Bool(true)) => "true",
            Some(_) => return Err("invalid compatibility profile".into()),
        };
        let file = q.quote(wire_input.str_field("file")?);
        let root = q.quote(wire_input.str_field("root")?);
        let header_evidence = format!(
            "by\n  refine Eq.trans (b := Except.ok (α := ResourceSource.Wire.RequestFields) \
             ⟨{file}, {root}, {flag}, [{}]⟩) ?_ ?_\n  · with_unfolding_all rfl\n  \
             · rw [{}] <;> with_unfolding_all rfl",
            captured_rows.join(", "),
            equal_rows.join(", ")
        );
        header_theorem = format!(
            "theorem sameHeader : ResourceSource.Wire.requestFields wire = \
             ResourceSource.Wire.requestFields Source.headerWire := {header_evidence}"
        );
        header_match = "sameHeader".into();
        graph_evidence = format!(
            "by\n  rw [VastitasOracle.CertificatePackages.graph_of_header sameHeader Source.fields]\n  \
             unfold VastitasOracle.CertificatePackages.ofProgram Source.raw packages\n  \
             simp only [List.map_cons, List.map_nil, {}] <;> with_unfolding_all rfl",
            equal_owners.join(", ")
        );
    }
    let functions = functions.join(", ");
    let (code, printed) = if library {
        // The kernel compares the printed body lines with these lines.
        (
            format!(
                "def code : VastitasKernel.LLVM.ExactLibrary.Code := ⟨header, {}⟩\n\
                 def headerBytes : List UInt8 := {header_bytes}\n\
                 def lines : List String := [{lines}]",
                library_fields(model)?,
            ),
            "headerBytes ++ (\"\\n\" ++ String.intercalate \"\\n\" lines ++ \"\\n\").toUTF8.data.toList",
        )
    } else if forward || lookup || binary {
        // The kernel compares the printed module with these octets directly.
        let (module, fields) = if forward {
            ("ForwardCall.Module", format!("⟨{}⟩", table_fields(model)?))
        } else if lookup {
            ("TableSwitch.Module", table_fields(model)?)
        } else {
            ("BinaryTable.Module", binary_fields(model)?)
        };
        (
            format!(
                "def code : VastitasKernel.LLVM.{module} := ⟨{fields}⟩\n\
                 def bytes : List UInt8 := {}",
                python_bytes(data)
            ),
            "bytes",
        )
    } else if entry_status {
        // The kernel compares the printed module with these octets directly.
        (
            format!(
                "def code : ExitMain.Module := ⟨header, {}⟩\n\
                 def bytes : List UInt8 := {}",
                status_byte(model.field("status")?)?,
                python_bytes(data)
            ),
            "bytes",
        )
    } else if dispatch {
        (
            format!(
                "def code : DispatchBool.Module := ⟨header, {}⟩\n\
                 def bytes : List UInt8 := {}",
                dispatch_fields(model)?,
                python_bytes(data)
            ),
            "bytes",
        )
    } else if finite {
        // The kernel compares the printed module with these octets directly.
        (
            format!(
                "def code : FiniteModule.Code := ⟨header, [{functions}]⟩\n\
                 def bytes : List UInt8 := {}",
                python_bytes(data)
            ),
            "bytes",
        )
    } else if let Some(parts) = storage_lines {
        let status = natural(model.field("status")?)?;
        let checks = format!(
            "theorem statusChecked : code.status = ExitMain.statusOf ({} : Int) := by decide",
            integer(model.field("value")?)?
        );
        let printed = "headerBytes ++ (\"\\n\" ++ String.intercalate \"\\n\" lines ++ \"\\n\").toUTF8.data.toList";
        match parts {
            None => (
                format!(
                    "def code : StorageModule.Code := ⟨header, [], {status}⟩\n\
                     def headerBytes : List UInt8 := {header_bytes}\n\
                     def lines : List String := [{lines}]\n\
                     theorem linesChecked : code.bodyLines = lines := kernel_rfl%\n\
                     {checks}"
                ),
                printed,
            ),
            Some((ops, prelude, closing, chunk_lines, chained)) => (
                format!(
                    "def code : StorageModule.Code := ⟨header, {ops}, {status}⟩\n\
                     def headerBytes : List UInt8 := {header_bytes}\n\
                     def linesPrelude : List String := [{prelude}]\n\
                     def linesClosing : List String := [{closing}]\n\
                     def lines : List String := linesPrelude ++ ({chunk_lines}) ++ linesClosing\n\
                     theorem linesChecked : code.bodyLines = lines :=\n  \
                     VastitasOracle.StorageCertificate.bodyLines_of_parts (ops := {ops}) \
                     (pool := storagePool)\n    \
                     rfl rfl rfl kernel_rfl%\n    \
                     {chained} kernel_rfl%\n\
                     {checks}"
                ),
                printed,
            ),
        }
    } else if let Some((fns, prelude, closing, chunk_lines, chained)) = boxed_lines {
        (
            format!(
                "def code : VastitasKernel.LLVM.{code_type}.Code := ⟨header, ⟨{fns}⟩, {}⟩\n\
                 def headerBytes : List UInt8 := {header_bytes}\n\
                 def linesPrelude : List String := [{prelude}]\n\
                 def linesMain : List String := [{closing}]\n\
                 def lines : List String := linesPrelude ++ ({chunk_lines}) ++ linesMain\n\
                 theorem linesChecked : code.bodyLines = lines :=\n  \
                 VastitasOracle.BoxedCertificate.bodyLines_of_parts (fs := {fns}) \
                 (prelude := linesPrelude)\n    \
                 (body := {chunk_lines}) (closing := linesMain) rfl kernel_rfl%\n    \
                 {chained} kernel_rfl%",
                natural(model.field("entry")?)?
            ),
            "headerBytes ++ (\"\\n\" ++ String.intercalate \"\\n\" lines ++ \"\\n\").toUTF8.data.toList",
        )
    } else {
        (
            format!(
                "def code : VastitasKernel.LLVM.{code_type}.Code := ⟨header, #[{functions}], {}{output_sites}⟩\n\
                 def headerBytes : List UInt8 := {header_bytes}\n\
                 def lines : List String := [{lines}]",
                natural(model.field("entry")?)?
            ),
            "headerBytes ++ (\"\\n\" ++ String.intercalate \"\\n\" lines ++ \"\\n\").toUTF8.data.toList",
        )
    };
    // A library has no integer result, and its subject has no value field.
    let value = if no_main {
        require(
            model.field("value")? == &Json::Null,
            "a library has no integer result",
        )?;
        String::new()
    } else {
        format!(", {}", integer(model.field("value")?)?)
    };
    let rows = proof.rows;
    let expected_files = proof.expected_files;
    let file_evidence = proof.evidence;
    parts.push(format!(
        "{rows}
def wire : Json := {wire}
def revision : Json := Json.mkObj [{rev}]
def sources : PhysicalSources.Layout := ⟨{expected_files}, {entry}⟩
def packages : VastitasOracle.CertificatePackages.Graph := {package_graph}
def header : TargetHeader := ⟨⟨{triple_term}.toUTF8.data.toList, by decide⟩,
  ⟨{layout_term}.toUTF8.data.toList, by decide⟩⟩
{code}
def subject : Subject := ⟨wire, revision, sources, packages, header, code,
  {printed}{value}⟩
{file_evidence}
{header_theorem}
theorem sourceDecoded : (ResourceSource.Wire.sourceCandidate wire).isOk = true := by
  rw [VastitasOracle.CertificatePackages.candidate_of_header (b := Source.headerWire) {header_match}]
  exact Source.decoded
theorem packageOwners : VastitasOracle.CertificatePackages.read wire = .ok packages := {graph_evidence}
def obligation : Prop := Valid subject
"
    ));
    if namespace == "BoxedCertificate" {
        // Keep type checking and evaluation in distinct kernel declarations.
        parts.push(
            "theorem typed : code.valid = true := kernel_rfl%
theorem evaluated : code.entryValue = some subject.value := kernel_rfl%
"
            .into(),
        );
    }
    out.push((
        "Authority".into(),
        module_source(
            namespace,
            &dependency,
            &parts.join("\n"),
            &["SourceOperators"],
        ),
    ));
    Ok(out)
}

/// The certificate module: `checked : goal` in `module`'s environment, with
/// its axioms printed.
pub(crate) fn certificate(proof: &str, module: &str, goal: &str) -> String {
    format!(
        "import {module}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
theorem checked : {goal} := {proof}
#print axioms checked
end VastitasProof
"
    )
}

/// The two helper modules of a flow certificate as `(phase, module,
/// source)`: `FlowEvaluation` proves the entry value and `FlowPrinting` the
/// printed bytes, in separate workers after `Authority`.
pub(crate) fn flow_helper_modules(
    model: &Json,
) -> Result<Vec<(&'static str, &'static str, String)>, String> {
    // Reduce repeated calls in the kernel. In Lean 4.35.0 cbv can generate an
    // ill-typed ite_true application for a StateT guard in this computation.
    let mut repeated_calls = false;
    for function in model.array_field("functions")? {
        for block in function.array_field("blocks")? {
            let mut calls = 0;
            for op in block.array_field("ops")? {
                let first = op
                    .as_array()
                    .and_then(<[Json]>::first)
                    .ok_or("invalid control-flow operation")?;
                calls += usize::from(first.as_str() == Some("invoke"));
            }
            repeated_calls |= calls > 1;
        }
    }
    let evaluation = if repeated_calls {
        "by decide +kernel"
    } else {
        "rfl"
    };
    let value = integer(model.field("value")?)?;
    let modules = [
        (
            "evaluation",
            "FlowEvaluation",
            "Authority",
            format!("theorem evaluated : code.entryValue = some ({value} : Int) := {evaluation}"),
        ),
        (
            "printing",
            "FlowPrinting",
            "FlowEvaluation",
            "theorem printed : code.print = subject.bytes :=\n  \
             VastitasOracle.FlowCertificate.printedLines code headerBytes lines rfl (by with_unfolding_all rfl)"
                .to_owned(),
        ),
    ];
    Ok(helper_sources(modules))
}

/// The three helper modules of a finite certificate as `(phase, module,
/// source)`. The kernel checks, runs and prints the module in three modules
/// after `Authority`. The proofs enter the export, so both checkers repeat
/// each computation.
pub(crate) fn finite_helper_modules(
    model: &Json,
) -> Result<Vec<(&'static str, &'static str, String)>, String> {
    let status = format!(
        "VastitasKernel.LLVM.ExitMain.statusOf ({} : Int)",
        integer(model.field("value")?)?
    );
    let modules = [
        (
            "typing",
            "FiniteTyping",
            "Authority",
            "theorem typed : code.valid = true := by decide +kernel".to_owned(),
        ),
        (
            "evaluation",
            "FiniteEvaluation",
            "FiniteTyping",
            format!(
                "theorem evaluated : code.entryStatus = some ({status}).toUInt32 := by decide +kernel"
            ),
        ),
        (
            "printing",
            "FinitePrinting",
            "FiniteEvaluation",
            "theorem printed : code.print = subject.bytes := by decide +kernel".to_owned(),
        ),
    ];
    Ok(helper_sources(modules))
}

/// The helper module of a storage certificate as `(phase, module, source)`.
/// The kernel checks the step graph of the module after `Authority`.
pub(crate) fn storage_helper_modules() -> Vec<(&'static str, &'static str, String)> {
    helper_sources([(
        "graph",
        "StorageGraph",
        "Authority",
        "theorem graphChecked : VastitasKernel.MidIR.StorageEffects.validGraph code.steps = true := \
         by decide +kernel"
            .to_owned(),
    )])
}

/// The helper module of an exit-status entry or a Bool dispatch as
/// `(phase, module, source)`. The kernel compares the module's status with
/// the value and prints it after `Authority`.
pub(crate) fn entry_helper_modules(
    model: &Json,
) -> Result<Vec<(&'static str, &'static str, String)>, String> {
    let status = format!(
        "VastitasKernel.LLVM.ExitMain.statusOf ({} : Int)",
        integer(model.field("value")?)?
    );
    let (module, evaluated, printed) = match model.get("kind").and_then(Json::as_str) {
        Some("entry") => (
            "EntryPrinting",
            format!("code.status = {status}"),
            "VastitasKernel.LLVM.ExitMain.print code",
        ),
        Some("dispatch") => (
            "DispatchPrinting",
            format!("VastitasKernel.LLVM.DispatchBool.evaluate code = ({status}).toUInt32"),
            "VastitasKernel.LLVM.DispatchBool.print code",
        ),
        _ => return Err("expected an exit-status entry or a Bool dispatch".into()),
    };
    Ok(helper_sources([(
        "printing",
        module,
        "Authority",
        format!(
            "theorem evaluated : {evaluated} := by decide +kernel\n\
             theorem printed : {printed} = subject.bytes := by decide +kernel"
        ),
    )]))
}

/// The helper module of a library without `main` as `(phase, module,
/// source)`. After `Authority`, the kernel compares the body lines of a boxed
/// exact library or prints a table module.
pub(crate) fn library_helper_modules(
    model: &Json,
) -> Result<Vec<(&'static str, &'static str, String)>, String> {
    let printed = |module: &str| {
        format!(
            "theorem printed : VastitasKernel.LLVM.{module}.print code = subject.bytes := \
             by decide +kernel"
        )
    };
    let (module, theorem) = match model.get("kind").and_then(Json::as_str) {
        Some("library") => (
            "LibraryPrinting",
            "theorem linesChecked : VastitasOracle.LibraryCertificate.libraryLines code = lines := \
             by decide +kernel"
                .to_owned(),
        ),
        Some("forward") => ("ForwardPrinting", printed("ForwardCall")),
        Some("lookup") => ("LookupPrinting", printed("TableSwitch")),
        Some("binary") => ("BinaryPrinting", printed("BinaryTable")),
        _ => return Err("expected a library without main".into()),
    };
    Ok(helper_sources([("printing", module, "Authority", theorem)]))
}

/// The helper modules of a flow, finite, storage, entry, dispatch or library
/// model, or none.
pub(crate) fn helper_modules(
    model: &Json,
) -> Result<Vec<(&'static str, &'static str, String)>, String> {
    match model.get("kind").and_then(Json::as_str) {
        Some("flow") => flow_helper_modules(model),
        Some("finite") => finite_helper_modules(model),
        Some("storage") => Ok(storage_helper_modules()),
        Some("entry" | "dispatch") => entry_helper_modules(model),
        Some("library" | "forward" | "lookup" | "binary") => library_helper_modules(model),
        _ => Ok(Vec::new()),
    }
}

fn helper_sources<const N: usize>(
    modules: [(&'static str, &'static str, &'static str, String); N],
) -> Vec<(&'static str, &'static str, String)> {
    modules
        .into_iter()
        .map(|(phase, module, dependency, theorem)| {
            (
                phase,
                module,
                format!(
                    "import {dependency}
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
{theorem}
end VastitasProof
"
                ),
            )
        })
        .collect()
}

#[cfg(test)]
pub(super) mod tests {
    use super::super::decode::{declaration_modules, parse_json};
    use super::*;
    use sha2::Digest as _;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    const FLAT_FIXTURES: [&str; 5] = [
        "boxed-program",
        "branch-flow",
        "chunked-program",
        "entry-status",
        "boxed-library",
    ];
    const PACKAGE_FIXTURES: [&str; 10] = [
        "package-dependency",
        "package-width",
        "package-rows",
        "finite-lookup",
        "storage-payloads",
        "source-request",
        "assembled-bool",
        "unary-lookup",
        "binary-lookup",
        "static-call",
    ];

    /// A private directory removed when the test ends.
    pub(crate) struct Scratch(pub(crate) PathBuf);

    impl Scratch {
        pub(crate) fn new(label: &str) -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vastitas-generate-{}-{label}-{n}",
                std::process::id()
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Self(dir.canonicalize().unwrap())
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    pub(crate) fn fixture(name: &str) -> Json {
        let path = format!(
            "{}/tests/fixtures/verification/{name}.json",
            env!("CARGO_MANIFEST_DIR")
        );
        parse_json(&fs::read_to_string(path).unwrap()).unwrap()
    }

    pub(crate) fn text(value: &Json) -> String {
        value.as_str().unwrap().to_owned()
    }

    pub(crate) fn file_name(value: &Json) -> Vec<u8> {
        match value {
            Json::Str(name) => name.as_bytes().to_vec(),
            Json::Arr(items) => items.iter().map(|b| b.as_u64().unwrap() as u8).collect(),
            _ => panic!("invalid file name"),
        }
    }

    /// The physical inputs that the reference recorded.
    pub(crate) fn recorded_inputs(fixture: &Json) -> PhysicalInputs {
        let inputs = fixture.field("physical_inputs").unwrap();
        let graph = inputs.field("graph").unwrap();
        PhysicalInputs {
            files: inputs
                .array_field("files")
                .unwrap()
                .iter()
                .map(|file| PhysicalFile {
                    name: file_name(file.field("name").unwrap()),
                    offset: file.field("offset").unwrap().as_u64().unwrap(),
                    text: text(file.field("text").unwrap()),
                })
                .collect(),
            entry: inputs.field("entry").unwrap().as_u64().unwrap() as usize,
            graph: PackageGraph {
                file: text(graph.field("file").unwrap()),
                root: text(graph.field("root").unwrap()),
                legacy_geometry: graph.field("legacy_geometry").unwrap().clone(),
                packages: graph
                    .array_field("packages")
                    .unwrap()
                    .iter()
                    .map(|row| {
                        let row = row.as_array().unwrap();
                        PackageOwner {
                            path: text(&row[0]),
                            name: text(&row[1]),
                            version: text(&row[2]),
                            dependencies: row[3]
                                .as_array()
                                .unwrap()
                                .iter()
                                .map(|edge| {
                                    let edge = edge.as_array().unwrap();
                                    (text(&edge[0]), text(&edge[1]))
                                })
                                .collect(),
                        }
                    })
                    .collect(),
            },
        }
    }

    pub(crate) fn assert_same(
        generated: &[(String, String)],
        expected: &[(String, String)],
        label: &str,
    ) {
        let names =
            |modules: &[(String, String)]| modules.iter().map(|m| m.0.clone()).collect::<Vec<_>>();
        assert_eq!(names(generated), names(expected), "{label}: module names");
        for ((name, generated), (_, expected)) in generated.iter().zip(expected) {
            if generated != expected {
                let line = generated
                    .lines()
                    .zip(expected.lines())
                    .position(|(a, b)| a != b)
                    .unwrap_or(generated.lines().count().min(expected.lines().count()));
                panic!(
                    "{label}: {name} differs at line {}:\n  rust:   {:?}\n  python: {:?}",
                    line + 1,
                    generated.lines().nth(line),
                    expected.lines().nth(line)
                );
            }
        }
    }

    pub(crate) fn pairs(value: &Json) -> Vec<(String, String)> {
        value
            .as_array()
            .unwrap()
            .iter()
            .map(|pair| {
                let [name, text_value] = pair.as_array().unwrap() else {
                    panic!("expected [name, text]")
                };
                (text(name), text(text_value))
            })
            .collect()
    }

    /// A program with exact declarations or realizations has a request, its
    /// package walk scans every text with it, and a flat program with one
    /// is outside the certified fragment.
    #[test]
    fn requests_scan_every_text_of_package_programs() {
        let input = |name: &str| {
            let fixture = fixture(name);
            let publication = parse_json(fixture.str_field("publication").unwrap()).unwrap();
            let wire = publication
                .field("revision")
                .unwrap()
                .field("input")
                .unwrap()
                .clone();
            (recorded_inputs(&fixture), wire)
        };
        let (inputs, wire) = input("source-request");
        assert!(has_request(&wire));
        assert!(!has_request(&input("storage-payloads").1));
        assert!(!has_request(&input("source-package").1));
        assert_eq!(
            source_texts(&inputs, false, true).unwrap_err(),
            "public source proof scans exact declarations and realizations only in package programs"
        );
        // A quiet text counts only toward the budget of a request.
        let mut wide = inputs.clone();
        let offset = wide
            .files
            .iter()
            .map(|file| file.offset + file.text.len() as u64)
            .max()
            .unwrap();
        wide.files.push(PhysicalFile {
            name: b"source_request@0.1.0/src/quiet.vast".to_vec(),
            offset,
            text: format!("// {}\n", "q".repeat(SCANNED_BYTES)),
        });
        assert!(quiet(&wide.files.last().unwrap().text));
        assert_eq!(source_texts(&wide, true, false).unwrap().len(), 4);
        assert!(
            source_texts(&wide, true, true)
                .unwrap_err()
                .contains(&format!("scans at most {SCANNED_BYTES} bytes of texts"))
        );
    }

    /// Generates every module from the recorded inputs and compares it with
    /// the reference's text.
    pub(crate) fn check_generation(name: &str, fixture: &Json, inputs: &PhysicalInputs) {
        let publication = parse_json(fixture.str_field("publication").unwrap()).unwrap();
        let model = parse_json(fixture.str_field("model").unwrap()).unwrap();
        let revision = publication.field("revision").unwrap();
        let llvm = publication.field("llvm").unwrap();
        let source_texts: Vec<String> = fixture
            .array_field("source_texts")
            .unwrap()
            .iter()
            .map(text)
            .collect();
        if fixture.field("require_source_program").unwrap() == &Json::Bool(true) {
            let manifest = fixture.get("manifest") == Some(&Json::Bool(true));
            assert_eq!(
                super::source_texts(
                    inputs,
                    manifest,
                    super::has_request(revision.field("input").unwrap())
                )
                .unwrap(),
                source_texts,
                "{name}"
            );
        }
        let mut modules = declaration_modules(revision.field("input").unwrap()).unwrap();
        modules.extend(
            authority_modules(
                revision,
                &model,
                fixture.str_field("target_triple").unwrap(),
                fixture.str_field("data_layout").unwrap(),
                llvm.str_field("ir").unwrap().as_bytes(),
                inputs,
                &source_texts,
            )
            .unwrap(),
        );
        assert_same(&modules, &pairs(fixture.field("modules").unwrap()), name);
        let kind = model.get("kind").and_then(Json::as_str);
        // Python records (phase, module, text); name each pair by phase and module.
        let helpers: Vec<(String, String)> = helper_modules(&model)
            .unwrap()
            .into_iter()
            .map(|(phase, module, text)| (format!("{phase} {module}"), text))
            .collect();
        let recorded_helpers: Vec<(String, String)> = fixture
            .array_field("helper_modules")
            .unwrap()
            .iter()
            .map(|triple| {
                let triple = triple.as_array().unwrap();
                (
                    format!("{} {}", text(&triple[0]), text(&triple[1])),
                    text(&triple[2]),
                )
            })
            .collect();
        let expected_helpers = match kind {
            Some("flow") => 2,
            Some("finite") => 3,
            Some("storage" | "entry" | "dispatch") => 1,
            Some("library" | "forward" | "lookup" | "binary") => 1,
            _ => 0,
        };
        assert_eq!(recorded_helpers.len(), expected_helpers);
        assert_same(&helpers, &recorded_helpers, name);
        let recorded = fixture.field("certificate").unwrap();
        let (mut module, mut proof, mut goal) = match kind {
            Some("flow") => ("FlowPrinting", FLOW_PROOF.to_owned(), GOAL),
            Some("finite") => ("FinitePrinting", FINITE_PROOF.to_owned(), GOAL),
            Some("storage") => ("StorageGraph", STORAGE_PROOF.to_owned(), GOAL),
            Some("entry") => ("EntryPrinting", ENTRY_PROOF.to_owned(), GOAL),
            Some("dispatch") => ("DispatchPrinting", ENTRY_PROOF.to_owned(), GOAL),
            Some("library") => ("LibraryPrinting", LIBRARY_PROOF.to_owned(), GOAL),
            Some("forward") => ("ForwardPrinting", TABLE_PROOF.to_owned(), GOAL),
            Some("lookup") => ("LookupPrinting", TABLE_PROOF.to_owned(), GOAL),
            Some("binary") => ("BinaryPrinting", TABLE_PROOF.to_owned(), GOAL),
            _ => ("Authority", PROOF.to_owned(), GOAL),
        };
        if fixture.field("require_source_program").unwrap() == &Json::Bool(true) {
            (module, proof, goal) = (
                "SourceProgram",
                format!("⟨publicSource, {proof}⟩"),
                "VastitasProof.sourceObligation",
            );
        }
        let goal = goal.rsplit('.').next().unwrap();
        assert_eq!(recorded.str_field("module").unwrap(), module);
        assert_eq!(recorded.str_field("proof").unwrap(), proof);
        assert_eq!(recorded.str_field("goal").unwrap(), goal);
        assert_eq!(
            certificate(&proof, module, goal),
            recorded.str_field("text").unwrap()
        );
    }

    /// The physical inputs of the fixture's own request.
    pub(crate) fn wire_inputs(fixture: &Json) -> PhysicalInputs {
        let publication = parse_json(fixture.str_field("publication").unwrap()).unwrap();
        let revision = publication.field("revision").unwrap();
        physical_inputs(revision.field("input").unwrap()).unwrap()
    }

    #[test]
    fn flat_fixtures_match_python() {
        for name in FLAT_FIXTURES {
            let fixture = fixture(name);
            let inputs = wire_inputs(&fixture);
            assert_eq!(inputs, recorded_inputs(&fixture), "{name}: physical inputs");
            check_generation(name, &fixture, &inputs);
        }
    }

    /// Sixty one-line functions and `main` fill two chunks of function rows
    /// of at most `FUNCTION_CHUNK_BYTES` and two chunks of printed lines of
    /// at most `LINE_CHUNK_BYTES` (#1061). The certificate assembles both.
    #[test]
    fn instruction_pieces_keep_ssa_offsets_and_the_literal_llvm_section() {
        // The first two slots are parameters. The result is in the last
        // piece, whose only instruction uses a slot from the preceding one.
        let count = 2 * OPS_PER_PIECE;
        let ops = (0..=count)
            .map(|i| format!(r#"["apply","int_add",[0,{}]]"#, i + 1))
            .collect::<Vec<_>>()
            .join(",");
        let f = parse_json(&format!(
            r#"{{"params":["Int","Int"],"result":"Int","ops":[{ops}],"slot":{}}}"#,
            count + 2
        ))
        .unwrap();
        let modules = printed_function(7, 13, &f, r#""actual LLVM""#).unwrap();
        assert_eq!(modules.len(), 4);
        for (j, (name, body)) in modules[..3].iter().enumerate() {
            assert_eq!(*name, format!("LLVMOps7_{j}"));
            let start = 2 + j * OPS_PER_PIECE;
            assert!(body.contains(&format!(
                "BoxedLines.spell 13 {} {start} ops7_{j}",
                count + 2
            )));
            assert!(body.contains(&format!("[0, {}]", start - 1)));
        }
        let (name, assembled) = &modules[3];
        assert_eq!(name, "LLVMLines7");
        assert!(assembled.contains("ops7_0 ++ (ops7_1 ++ (ops7_2))"));
        assert_eq!(assembled.matches("BoxedLines.append").count(), 2);
        assert!(assembled.contains(r#"linesChunk7 : List String := boxed_lines% ["actual LLVM"]"#));
        assert!(assembled.contains("functionsLines llvmFns7 13 = linesChunk7"));
    }

    #[test]
    fn chunked_program_splits_rows_and_lines() {
        use super::super::decode::FUNCTION_CHUNK_BYTES;
        let fixture = fixture("chunked-program");
        let modules: Vec<(String, String)> = fixture
            .array_field("modules")
            .unwrap()
            .iter()
            .map(|pair| {
                let pair = pair.as_array().unwrap();
                (text(&pair[0]), text(&pair[1]))
            })
            .collect();
        let named = |prefix: &str| -> Vec<&(String, String)> {
            modules
                .iter()
                .filter(|(name, _)| name.starts_with(prefix))
                .collect()
        };
        let sum = |text: &str, prefix: &str| -> usize {
            text.lines()
                .filter(|line| line.starts_with(prefix))
                .map(str::len)
                .sum()
        };
        let rows = named("SourceChunk0_");
        assert_eq!(rows.len(), 2);
        for (_, text) in &rows {
            assert!(sum(text, "def fnRow") <= FUNCTION_CHUNK_BYTES);
            assert!(text.contains(".Unobserved ["));
        }
        let package = &named("SourcePackage0")[0].1;
        assert!(package.contains(".residual "));
        assert!(package.contains(".module_unobserved "));
        assert!(package.contains(".unobserved_append fnChunk0_0Plain fnChunk0_1Plain"));
        let lines = named("LLVMLines");
        assert_eq!(lines.len(), 2);
        let publication = parse_json(fixture.str_field("publication").unwrap()).unwrap();
        let ir = publication.field("llvm").unwrap().str_field("ir").unwrap();
        assert!(ir.len() > LINE_CHUNK_BYTES);
        assert!(
            lines[1]
                .1
                .contains("theorem printedChunk1 : ExactProgram.functionsLines llvmFns1 ")
        );
        let (_, authority) = modules.last().unwrap();
        assert!(authority.contains("⟨header, ⟨llvmFns0 ++ (llvmFns1)⟩, 60⟩"));
        assert!(authority.contains(
            "(VastitasOracle.BoxedCertificate.lines_append printedChunk0 kernel_rfl% printedChunk1)"
        ));
        assert!(
            fixture
                .field("certificate")
                .unwrap()
                .str_field("text")
                .unwrap()
                .contains("linesChecked")
        );
    }

    #[test]
    fn package_fixtures_match_python() {
        for name in PACKAGE_FIXTURES {
            let fixture = fixture(name);
            let inputs = wire_inputs(&fixture);
            assert_eq!(inputs, recorded_inputs(&fixture), "{name}: physical inputs");
            check_generation(name, &fixture, &inputs);
        }
    }

    #[test]
    fn library_terms_fail_closed() {
        let item = |text: &str| parse_json(text).unwrap();
        let library = r#"{"kind": "library", "params": ["Nat", "Int"], "result": "Int",
            "steps": [["nat", "5"], ["apply", "nat_sub", [0, 2]], ["compare", "Int", "exact.le.v1", 1, 1]],
            "slot": 3, "value": null}"#;
        assert_eq!(
            library_fields(&item(library)).unwrap(),
            "[.nat, .int], .int, [(.nat (5)), (.apply (.nat .sub) [0, 2]), \
             (.compare .int .le 1 1)], 3"
        );
        for (from, to) in [
            ("[\"Nat\", \"Int\"]", "[\"Nat\", \"Real\"]"),
            ("\"result\": \"Int\"", "\"result\": 1"),
            ("[\"nat\", \"5\"]", "[\"nat\", \"-5\"]"),
            ("[\"nat\", \"5\"]", "[\"invoke\", 0, []]"),
            ("[\"nat\", \"5\"]", "[\"bool\", true]"),
            ("\"slot\": 3", "\"slot\": -3"),
            ("\"params\": [\"Nat\", \"Int\"]", "\"params\": {}"),
        ] {
            assert!(library.contains(from), "{from}");
            let edited = item(&library.replacen(from, to, 1));
            assert!(library_fields(&edited).is_err(), "{to}");
        }
        let forward = item(r#"{"kind": "forward", "outputs": [1, 0, 4095], "value": null}"#);
        assert_eq!(
            table_fields(&forward).unwrap(),
            "header, [1, 0, 4095], by decide"
        );
        for bad in ["[4096]", "[-1]", "[\"1\"]", "{}"] {
            let model = item(&format!(r#"{{"kind": "forward", "outputs": {bad}}}"#));
            assert!(table_fields(&model).is_err(), "{bad}");
        }
        let mut long = forward.clone();
        if let Json::Obj(fields) = &mut long {
            fields.insert(
                "outputs".into(),
                Json::Arr(vec![Json::Int("0".into()); 4097]),
            );
        }
        assert_eq!(
            table_fields(&long).unwrap_err(),
            "a table has at most 4096 rows"
        );
        // The helper module prints the module of its kind, and nothing else
        // has a library helper.
        let helpers = library_helper_modules(&forward).unwrap();
        assert_eq!(
            (helpers[0].0, helpers[0].1),
            ("printing", "ForwardPrinting")
        );
        assert!(helpers[0].2.contains(
            "theorem printed : VastitasKernel.LLVM.ForwardCall.print code = subject.bytes"
        ));
        assert!(library_helper_modules(&item(r#"{"kind": "entry"}"#)).is_err());
    }

    #[test]
    fn entry_and_dispatch_terms_fail_closed() {
        let item = |text: &str| parse_json(text).unwrap();
        assert_eq!(status_byte(&item("255")).unwrap(), "255");
        for bad in ["256", "-1", "\"7\"", "true", "1.5"] {
            assert!(status_byte(&item(bad)).is_err(), "{bad}");
        }
        let dispatch = item(
            r#"{"kind": "dispatch", "public": false, "selected": "argument",
                "siblings": [false, true], "argument": true, "yes": 42, "no": 7}"#,
        );
        assert_eq!(
            dispatch_fields(&dispatch).unwrap(),
            "false, DispatchBool.Body.argument, [(DispatchBool.Body.constant false), \
             (DispatchBool.Body.constant true)], by decide, true, 42, 7"
        );
        let edited = |from: &str, to: &str| {
            let text = r#"{"kind": "dispatch", "public": false, "selected": "argument",
                "siblings": [false, true], "argument": true, "yes": 42, "no": 7}"#;
            assert!(text.contains(from), "{from}");
            item(&text.replacen(from, to, 1))
        };
        for (from, to) in [
            ("\"public\": false", "\"public\": 0"),
            ("\"selected\": \"argument\"", "\"selected\": \"arg\""),
            ("\"selected\": \"argument\"", "\"selected\": 1"),
            ("[false, true]", "[false, \"argument\", 0]"),
            ("[false, true]", "{}"),
            ("\"argument\": true", "\"argument\": \"true\""),
            ("\"yes\": 42", "\"yes\": 256"),
            ("\"no\": 7", "\"no\": -7"),
            (", \"no\": 7", ""),
        ] {
            assert!(dispatch_fields(&edited(from, to)).is_err(), "{to}");
        }
        let mut many = dispatch.clone();
        if let Json::Obj(fields) = &mut many {
            fields.insert("siblings".into(), Json::Arr(vec![Json::Bool(false); 4097]));
        }
        assert_eq!(
            dispatch_fields(&many).unwrap_err(),
            "a dispatch has at most 4096 sibling methods"
        );
        // The helper module states the status and printed bytes of its kind.
        let entry = item(r#"{"kind": "entry", "value": "-3"}"#);
        let helpers = entry_helper_modules(&entry).unwrap();
        assert_eq!(helpers.len(), 1);
        assert_eq!((helpers[0].0, helpers[0].1), ("printing", "EntryPrinting"));
        assert!(helpers[0].2.contains(
            "theorem evaluated : code.status = VastitasKernel.LLVM.ExitMain.statusOf (-3 : Int)"
        ));
        assert!(entry_helper_modules(&item(r#"{"kind": "entry", "value": "03"}"#)).is_err());
        assert!(entry_helper_modules(&item(r#"{"kind": "finite", "value": "3"}"#)).is_err());
    }

    #[test]
    fn finite_terms_check_names_literals_and_forms() {
        let item = |text: &str| parse_json(text).unwrap();
        assert_eq!(
            finite_instr(&item(
                r#"["binary", "s", "add", "word", ["reg", "x"], ["lit", 4294967295]]"#
            ))
            .unwrap(),
            ".binary \"s\" .add .word (.reg \"x\") (.literal 4294967295)"
        );
        assert_eq!(
            finite_instr(&item(
                r#"["call", "r", "bit", "f1", [["word", ["reg", "a_1"]]]]"#
            ))
            .unwrap(),
            ".call \"r\" .bit \"f1\" [⟨.word, (.reg \"a_1\")⟩]"
        );
        assert_eq!(
            finite_exit(&item(
                r#"["switch", ["reg", "k"], "miss", [[0, "c0"], [7, "c7"]]]"#
            ))
            .unwrap(),
            ".switch (.reg \"k\") \"miss\" [(0, \"c0\"), (7, \"c7\")]"
        );
        let function = item(
            r#"{"name": "main", "internal": false, "result": "word", "params": [],
                "blocks": [{"label": "start", "ops": [], "exit": ["ret", "word", ["lit", 0]]}]}"#,
        );
        assert_eq!(
            finite_function(&function).unwrap(),
            "⟨\"main\", false, .word, [], [⟨\"start\", [], .ret ⟨.word, (.literal 0)⟩⟩]⟩"
        );
        for bad in [
            r#"["binary", "s", "sub", "word", ["reg", "x"], ["lit", 1]]"#,
            r#"["binary", "s", "add", "i64", ["reg", "x"], ["lit", 1]]"#,
            r#"["binary", "s", "add", "word", ["reg", "x"], ["lit", 4294967296]]"#,
            r#"["binary", "s", "add", "word", ["reg", "x"], ["lit", -1]]"#,
            r#"["binary", "s", "add", "word", ["reg", "x"], ["lit", "1"]]"#,
            r#"["compare", "c", "slt", "word", ["reg", "x"], ["lit", 1]]"#,
            r#"["compare", "1c", "eq", "word", ["reg", "x"], ["lit", 1]]"#,
            r#"["compare", "c\"", "eq", "word", ["reg", "x"], ["lit", 1]]"#,
            r#"["phi", "p", "word", [[["reg", "x"]]]]"#,
            r#"["call", "r", "word", "", []]"#,
            r#"["load", "r", "word", ["reg", "x"]]"#,
        ] {
            assert!(finite_instr(&item(bad)).is_err(), "accepted {bad}");
        }
        let long = format!(r#"["jump", "{}"]"#, "a".repeat(65));
        for bad in [
            long.as_str(),
            r#"["jump", "é"]"#,
            r#"["branch", ["lit", 1], "yes"]"#,
            r#"["switch", ["reg", "k"], "miss", [[0, "c0", 1]]]"#,
            r#"["ret", ["lit", 0]]"#,
            r#"["unreachable"]"#,
        ] {
            assert!(finite_exit(&item(bad)).is_err(), "accepted {bad}");
        }
        assert!(finite_exit(&item(&format!(r#"["jump", "{}"]"#, "a".repeat(64)))).is_ok());
        let function = item(
            r#"{"name": "main", "internal": 0, "result": "word", "params": [], "blocks": []}"#,
        );
        assert!(finite_function(&function).is_err());
    }

    #[test]
    fn instructions_reject_malformed_steps() {
        let step = |text: &str| parse_json(text).unwrap();
        assert_eq!(
            instruction(&step(r#"["int", "-7"]"#)).unwrap(),
            ".primitive (.int (-7))"
        );
        assert_eq!(
            flow_op(&step(r#"["apply", "nat_to_int", [0]]"#)).unwrap(),
            ".exact (.apply .natToInt [0])"
        );
        assert_eq!(
            flow_op(&step(r#"["compare", "Int", "exact.le.v1", 1, 2]"#)).unwrap(),
            ".exact (.compare .int .le 1 2)"
        );
        assert_eq!(flow_op(&step(r#"["or", 3, 4]"#)).unwrap(), ".boolOr 3 4");
        let error = instruction(&step(r#"["nat", "-1"]"#)).unwrap_err();
        assert_eq!(error, "negative natural literal");
        for bad in [
            r#"["nat", "01"]"#,
            r#"["int", "-0"]"#,
            r#"["int", "+1"]"#,
            r#"["int", ""]"#,
            r#"["int", 5]"#,
            r#"["apply", "int_pow", [0, 1]]"#,
            r#"["apply", "int_add", [0, -1]]"#,
            r#"["apply", "int_add", [0, true]]"#,
            r#"["apply", "int_add", "01"]"#,
            r#"["invoke", 1.0, []]"#,
            r#"["compare", "Int", 0, 1]"#,
            r#"{"op": "nat"}"#,
        ] {
            assert!(instruction(&step(bad)).is_err(), "accepted {bad}");
        }
        for bad in [
            r#"["compare", "Int", "exact.cmp.v1", 1, 2]"#,
            r#"["compare", "Bool", "exact.eq.v1", 1, 2]"#,
            r#"["bool", 1]"#,
            r#"["xor", 1, 2]"#,
        ] {
            assert!(flow_op(&step(bad)).is_err(), "accepted {bad}");
        }
        let block = step(r#"{"params": ["Int"], "ops": [], "exit": ["jump", [1, [0], 2]]}"#);
        assert!(flow_block(&block).is_err());
        let block = step(r#"{"params": ["Float"], "ops": [], "exit": ["ret", 0]}"#);
        assert!(flow_block(&block).is_err());
        let block = step(
            r#"{"params": ["Bool"], "ops": [["bool", true]], "exit": ["branch", 1, [2, []], [3, [1]]]}"#,
        );
        assert_eq!(
            flow_block(&block).unwrap(),
            "⟨[.bool], [.boolean true], .branch 1 ⟨2, []⟩ ⟨3, [1]⟩⟩"
        );
    }

    #[test]
    fn authority_rejects_noncanonical_bytes_and_models() {
        let fixture = fixture("boxed-program");
        let publication = parse_json(fixture.str_field("publication").unwrap()).unwrap();
        let model = parse_json(fixture.str_field("model").unwrap()).unwrap();
        let revision = publication.field("revision").unwrap();
        let ir = publication.field("llvm").unwrap().str_field("ir").unwrap();
        let inputs = recorded_inputs(&fixture);
        let run = |data: &[u8], model: &Json| {
            authority_modules(revision, model, "t", "l", data, &inputs, &[])
        };
        assert!(run(ir.as_bytes(), &model).is_ok());
        let error = run(b"target triple\n", &model).unwrap_err();
        assert_eq!(error, "incomplete printed header");
        let error = run(b"a\nb\nc\n", &model).unwrap_err();
        assert_eq!(error, "noncanonical body delimiters");
        let error = run(&[ir.as_bytes(), b"x"].concat(), &model).unwrap_err();
        assert_eq!(error, "noncanonical body delimiters");
        let mut fields = model.as_object().unwrap().clone();
        fields.insert("value".into(), Json::Str("007".into()));
        assert_eq!(
            run(ir.as_bytes(), &Json::Obj(fields)).unwrap_err(),
            "invalid integer literal"
        );
        let mut fields = model.as_object().unwrap().clone();
        fields.insert("entry".into(), Json::Int("-1".into()));
        assert_eq!(
            run(ir.as_bytes(), &Json::Obj(fields)).unwrap_err(),
            "invalid SSA index"
        );
        let mut duplicated = inputs.clone();
        duplicated.files.push(duplicated.files[0].clone());
        assert!(
            authority_modules(revision, &model, "t", "l", ir.as_bytes(), &duplicated, &[]).is_err()
        );
        let mut legacy = inputs.clone();
        legacy.graph.legacy_geometry = Json::Null;
        let error =
            authority_modules(revision, &model, "t", "l", ir.as_bytes(), &legacy, &[]).unwrap_err();
        assert_eq!(error, "invalid compatibility profile");
    }

    #[test]
    fn flow_helpers_reduce_repeated_calls_in_the_kernel() {
        let model = parse_json(
            r#"{"kind": "flow", "value": "-3", "functions": [{"result": "Int", "blocks": [
                {"params": [], "ops": [["invoke", 1, []], ["int", "1"], ["invoke", 1, []]], "exit": ["ret", 2]}]}]}"#,
        )
        .unwrap();
        let modules = flow_helper_modules(&model).unwrap();
        assert!(
            modules[0]
                .2
                .contains("code.entryValue = some (-3 : Int) := by decide +kernel")
        );
        let model =
            parse_json(r#"{"value": "1", "functions": [{"blocks": [{"ops": [[]]}]}]}"#).unwrap();
        assert!(flow_helper_modules(&model).is_err());
    }

    #[test]
    fn text_helpers_match_python() {
        assert_eq!(packed_chars("ab"), "(unpackChars 256 2 25185)");
        assert_eq!(packed_chars("aé"), "(unpackChars 2097152 2 488636513)");
        assert_eq!(packed_chars(""), "(unpackChars 256 0 0)");
        let planets = format!("{}{}", "🪐".repeat(50), "é".repeat(3));
        assert_eq!(
            packed_chars(&planets),
            "(unpackChars 2097152 53 12362644850769490153892573594617320097302567049511420028093308906871048573310394111710948099918556300755860030033910906244674179645043396608379802371514251265428809381432225813044635358970504310826432289613588363780412420743886560361997977135184891080115983781067401105056194240504034418378957801088853063900548508703888928307018384)"
        );
        assert_eq!(
            packed_chars(&"x".repeat(128)),
            "(unpackChars 256 128 84597323993520748599026126625365869817316563714932074011025920544815376849647512062451048151721193421703583002292420403604136361795019587055457614418576058530714302788171993071201044518233456056213215506863532126512070909337629591281841463783918699841576710910393552112916351029872807672863697096293752535160)"
        );
        assert_eq!(slot_numeral("aλ"), "0x77800062");
        assert_eq!(
            slot_numeral("λab界c"),
            "0x32000000000000754d0003180018800000003bc"
        );
        let wide = slot_numeral(&"a界😀".repeat(40));
        assert_eq!(wide.len(), 1666);
        assert!(wide.ends_with("000000000000001f601000000000000ea9a00062"));
        assert_eq!(
            format!("{:x}", sha2::Sha256::digest(wide.as_bytes())),
            "c92a4fbd2533b48878c8a683f4be1b80c23cb7aa237d99980a6f3dd56b088718"
        );
        let chars: Vec<char> = "a'\"\\\n".chars().collect();
        assert_eq!(
            chars_literal(&chars),
            "['a', '\\'', '\\\"', '\\\\', '\\u000a']"
        );
        assert_eq!(
            string_literal(&"0123456789".repeat(6)),
            "((\"012345678901234\" ++ \"567890123456789\") ++ (\"012345678901234\" ++ \"567890123456789\"))"
        );
    }
}
