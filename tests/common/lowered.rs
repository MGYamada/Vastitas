//! The LLVM modules that the kernel prints: their functions and their calls of
//! the runtime.
use serde_json::Value;

/// The LLVM module that the built kernel prints for a request with an entry.
pub struct Lowered {
    pub ir: String,
    /// The parts of the runtime that the program links.
    pub runtime: Vec<String>,
}

/// Lower `request` in the kernel mode that a build uses.
#[track_caller]
pub fn lowered(request: impl std::borrow::Borrow<Value>) -> Lowered {
    let build = ["llvm-build", super::LLVM_TRIPLE, super::LLVM_LAYOUT];
    let response = super::kernel_with_args(request, &build);
    assert_eq!(response["ok"], true, "{response}");
    Lowered {
        ir: response["llvm"]["ir"].as_str().unwrap().to_owned(),
        runtime: serde_json::from_value(response["llvm"]["runtime"].clone()).unwrap(),
    }
}

impl Lowered {
    pub fn links(&self, part: &str) -> bool {
        self.runtime.iter().any(|name| name == part)
    }

    /// The instructions that call `function`, in the order of the module.
    pub fn calls(&self, function: &str) -> Vec<&str> {
        let callee = format!(" @{function}(");
        self.ir
            .lines()
            .filter(|line| line.contains(" call ") && line.contains(&callee))
            .collect()
    }

    pub fn count(&self, function: &str) -> usize {
        self.calls(function).len()
    }

    /// The text of each function that the program defines besides `main`. A
    /// program with reverse sites keeps every Core function, so the function
    /// `vq_f<id>` at the index `id` has the Core id `id`. The backward functions
    /// that the kernel generates for the sites (#623) follow the source ones.
    pub fn functions(&self) -> Vec<&str> {
        self.ir
            .split("\ndefine internal ")
            .skip(1)
            .map(|text| text.split_once("\n}\n").unwrap().0)
            .collect()
    }

    /// The decimal digits of the integer constant that `register` of `function` holds.
    pub fn integer(&self, function: &str, register: &str) -> Option<String> {
        let load = format!("  {register} = call ptr @vastitas_int_decimal_v1(ptr ");
        let constant = function.lines().find_map(|line| line.strip_prefix(&load))?;
        let start = format!("{} = ", constant.strip_suffix(')').unwrap());
        let line = self
            .ir
            .lines()
            .find(|line| line.starts_with(&start))
            .unwrap();
        let digits = line.split('"').nth(1).unwrap();
        Some(digits.strip_suffix("\\00").unwrap().to_owned())
    }

    /// How many times the program calls the primitive `name`.
    pub fn uses(&self, name: &str) -> usize {
        uses(&self.primitives(&self.ir), name)
    }

    /// The calls of the geometry runtime in `text`, a part of the module.
    pub fn primitives<'a>(&'a self, text: &'a str) -> Vec<Primitive<'a>> {
        text.lines()
            .filter(|line| line.contains(" call ") && line.contains(" @vastitas_primitive_"))
            .map(|line| {
                let (result, call) = line.trim_start().split_once(" = call ").unwrap();
                let (_, operands) = call.split_once("_v1(ptr @p").unwrap();
                let operands = operands.strip_suffix(')').unwrap();
                let mut words = operands.split(", ");
                let constant = format!("@p{} = ", words.next().unwrap());
                let count = words.next().unwrap().strip_prefix("i32 ").unwrap();
                // Each argument follows the tag of its type.
                let arguments: Vec<_> = words
                    .skip(1)
                    .step_by(2)
                    .map(|argument| argument.split_once(' ').unwrap().1)
                    .collect();
                assert_eq!(arguments.len().to_string(), count, "{line}");
                let data = self
                    .ir
                    .lines()
                    .find_map(|line| line.strip_prefix(&constant)?.split('"').nth(1))
                    .unwrap();
                let data = data.strip_suffix("\\00").unwrap();
                let code = data.split(' ').next().unwrap();
                Primitive {
                    name: PRIMITIVES[code.parse::<usize>().unwrap()],
                    data,
                    result,
                    arguments,
                }
            })
            .collect()
    }
}

/// One call of the geometry runtime: the operation, its constant data, which
/// starts with the code of the operation, and the registers of the call.
#[derive(Debug)]
pub struct Primitive<'a> {
    pub name: &'static str,
    pub data: &'a str,
    pub result: &'a str,
    pub arguments: Vec<&'a str>,
}

pub fn uses(calls: &[Primitive], name: &str) -> usize {
    calls.iter().filter(|call| call.name == name).count()
}

/// The operations of `VastitasKernel.PrimitiveCall`, in the order of their codes.
const PRIMITIVES: [&str; 52] = [
    "descriptor",
    "baseObject",
    "origin",
    "identity",
    "dimension",
    "compose",
    "apply",
    "relativeMap",
    "relativeCompose",
    "relativeView",
    "relativeEqual",
    "relativePair",
    "relativeIntPoint",
    "relativeCoefficient",
    "smoothMap",
    "smoothCompose",
    "smoothEqual",
    "smoothIntPoint",
    "smoothComposite",
    "smoothApply",
    "fiberVector",
    "fiberAt",
    "fiberEqual",
    "fiberPairing",
    "fiberComponent",
    "pullback saved",
    "pullback recomputed",
    "differential",
    "linearize",
    "backward",
    "transform",
    "averageAt",
    "frameEncode vector",
    "frameEncode covector",
    "frameDecode vector",
    "frameDecode covector",
    "frameMatrix",
    "frameTransition",
    "frameApply",
    "frameCoapply",
    "frameCompose",
    "frameEntry",
    "frameEqual",
    "annihilates",
    "actionEntry",
    "onBranch",
    "branchDifferential",
    "branchProjector",
    "jacobianStep",
    "pack",
    "packageWitness",
    "packageField",
];

/// The program with the failure code `k` of every `verdict` call replaced by
/// `2^(k - 1)`. The failures `m` that it shows then name exactly the failed
/// observations, as the bits of `m`, so two sets of failures never show the
/// same number. The codes must be exactly `1..=count`, each used once.
pub fn failure_mask(main: &str, count: u32) -> String {
    let mut masked = String::new();
    let mut codes = Vec::new();
    let mut rest = main;
    while let Some(at) = rest.find("verdict(") {
        let open = at + "verdict".len();
        masked.push_str(&rest[..open]);
        if rest[..at].ends_with("fn ") {
            // The helper's definition, not a call.
            rest = &rest[open..];
            continue;
        }
        // The code is the last argument, before the call's closing parenthesis.
        let (mut depth, mut comma, mut close) = (0, None, None);
        for (i, c) in rest[open..].char_indices() {
            match c {
                '(' => depth += 1,
                ')' if depth == 1 => {
                    close = Some(open + i);
                    break;
                }
                ')' => depth -= 1,
                ',' if depth == 1 => comma = Some(open + i),
                _ => {}
            }
        }
        let (comma, close) = (comma.unwrap(), close.unwrap());
        let code: u32 = rest[comma + 1..close].trim().parse().unwrap();
        codes.push(code);
        masked.push_str(&rest[open..=comma]);
        masked.push_str(&format!(" {}", 1u64 << (code - 1)));
        rest = &rest[close..];
    }
    masked.push_str(rest);
    codes.sort_unstable();
    assert_eq!(codes, (1..=count).collect::<Vec<_>>());
    super::checked_replace(&masked, "if failures == 0 { 0 } else { 1 }", "failures")
}
