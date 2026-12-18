//! Emitted Lean modules: their definitions and the functions the kernel
//! generates for reverse sites.

/// The definitions of an emitted Lean module in order, as `(name, text)`
/// pairs. A package structure following a literal begins a new declaration.
pub fn lean_definitions(source: &str) -> Vec<(&str, &str)> {
    let starts: Vec<usize> = source
        .match_indices("\ndef ")
        .map(|(at, _)| at + 1)
        .collect();
    starts
        .iter()
        .enumerate()
        .map(|(index, &start)| {
            let text = &source[start..starts.get(index + 1).copied().unwrap_or(source.len())];
            let text = text
                .split_once(
                    "
structure ",
                )
                .map_or(text, |(body, _)| body);
            let name = text["def ".len()..].split([' ', '\n']).next().unwrap();
            (name, text)
        })
        .collect()
}
/// The id of a generated Lean function `f_<id>`.
pub fn lean_function_id(name: &str) -> Option<usize> {
    name.strip_prefix("f_")?.parse().ok()
}
/// Whether a definition of an emitted Lean module declares a literal that
/// its calls share: `basis_<k>`, `matrix_<k>`, `map_<k>` or `jacobian_<k>`.
pub fn lean_shared_literal(name: &str) -> bool {
    ["basis_", "matrix_", "map_", "jacobian_"]
        .iter()
        .any(|kind| {
            name.strip_prefix(kind)
                .is_some_and(|index| index.parse::<usize>().is_ok())
        })
}
/// The backward functions that the kernel generates for the reverse sites of
/// an emitted module (#623), given the number of source functions: the
/// definitions `f_<id>` with an id past every source function's. A module
/// declares its shared literals before its functions. The test fails unless
/// the generated functions come first among the functions.
#[track_caller]
pub fn generated_reverse_functions(source: &str, functions: usize) -> Vec<(&str, &str)> {
    let definitions = lean_definitions(source);
    let literals = definitions
        .iter()
        .take_while(|(name, _)| lean_shared_literal(name))
        .count();
    let definitions = &definitions[literals..];
    let generated = definitions
        .iter()
        .take_while(|(name, _)| lean_function_id(name).is_some_and(|id| id >= functions))
        .count();
    assert!(
        definitions[generated..]
            .iter()
            .all(|(name, _)| lean_function_id(name).is_none_or(|id| id < functions)),
        "generated functions must precede the source functions:\n{source}"
    );
    definitions[..generated].to_vec()
}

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
