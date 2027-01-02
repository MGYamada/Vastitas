import tests.common

/-! A macro call in a function that the ordinary checker reads: a function
with a `while`, a `loop` or an `Fn` type in a file with macros or IO. The
request names the macro and the place of the call, the kernel expands the call
from the tokens of the file, and the ordinary checker reads the expansion.
These tests run the public commands and send changed requests to the kernel. -/
namespace Vastitas.Test.OrdinaryMacros

open Lean (Json toJson)

private def twice := "macro twice($x:expr) -> expr { quote { { let value = $x; value + value } } }\n"

/-- A loop that changes nothing. A function with it has a form of the ordinary
grammar alone, so the ordinary checker reads the function. -/
private def pad := "let mut pad = 0; while pad < 1 { pad = pad + 1; }"

/-- The macro calls of a request, in the order of a search from the root. -/
private partial def macroCalls (j : Json) : Array Json :=
  match j with
  | .arr items => items.flatMap macroCalls
  | .obj fields =>
    let inner := fields.foldl (fun found _ value => found ++ macroCalls value) #[]
    if j["kind"] == json% "macro" then #[j] ++ inner else inner
  | _ => #[]

/-- The names of the functions that the request of the single file `source`
gives to the ordinary checker. -/
private def proposed (source file : String) : IO (Array Json) := do
  let functions ← (← (flatModule (← Place.of (← request source file)))["functions"].get).items
  return functions.map (·["name"])

/-- `source` is refused with `code`, and the text of the diagnostics has each
of `texts`. -/
private def refused (source code file : String) (texts : Array String) (place : String := by exact here%) :
    IO Unit := do
  let message ← reject source code file place
  for text in texts do
    unless message.contains text do Harness.fail place s!"expected {text.quote}: {message}"

/-- A macro call is an expression of a function with a `while`, with a `loop`
and with an `Fn` type. The request has the name and the place of each call,
and no token of its arguments. -/
@[test] def a_macro_call_expands_in_a_function_that_the_ordinary_checker_reads : IO Unit := do
  let source := twice ++ "
fn sum(n: Int) -> Int {
    let mut i = 0;
    let mut s = 0;
    while i < n { s = s + twice!(i); i = i + 1; }
    s
}
fn last(n: Int) -> Int {
    let mut i = 0;
    let mut s = 0;
    loop { if i >= n { break; } s = twice!(s) + 1; i = i + 1; }
    s
}
fn through(g: Fn<Int, Int>, n: Int) -> Int { twice!(g(n)) }
fn inc(n: Int) -> Int { n + 1 }
fn grouped(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } ((twice!(i))) + (twice! ( ( i ) ) + 1) * 2 }
fn main() -> Int {
    if sum(4) == 12 && last(3) == 7 && through(inc, 2) == 6 && grouped(1) == 8 { 42 } else { 0 }
}"
  native source #[] (exits 42) "forms.vast"
  let request ← request source "forms.vast"
  let calls := macroCalls (← (flatModule (← Place.of request)).get)
  expect! calls.size == 5
  -- The place of a call in parentheses has the parentheses.
  for call in calls, text in #["twice!(i)", "twice!(s)", "twice!(g(n))", "((twice!(i)))", "twice! ( ( i ) )"] do
    expect! call["callee"] == json% "twice"
    expect! (← call.fields).keys == ["callee", "kind", "span"]
    let first ← call["span"]["start"].nat
    let stop ← call["span"]["end"].nat
    expect! String.fromUTF8! (source.toUTF8.extract first stop) == text

/-- A name that a quote binds meets no name of the caller, and the tokens of
an argument keep the bindings of the caller: also a name that an `ident`
fragment binds in the quote. A name of a quote that the quote does not bind is
a declaration of the module of the macro, so a quote cannot read a variable of
the caller by its spelling. The checker of macros and IO reads the same macros
in the same way. -/
@[test] def a_name_of_a_quote_meets_no_name_of_the_caller : IO Unit := do
  let macros := twice ++
    "macro with($x:ident, $e:expr) -> expr { quote { { let $x = 10; let value = 1; $e + value } } }\n"
  native (macros ++ s!"
fn f(n: Int) -> Int \{
    let mut value = 0;
    let mut i = 0;
    while i < n \{ value = value + twice!(value + 1); i = i + 1; }
    value
}
fn g() -> Int \{ {pad} let value = 100; with!(y, y + value) + twice!(twice!(value)) }
fn h() -> Int \{ let value = 100; with!(y, y + value) + twice!(twice!(value)) }
fn main() -> Int \{ if f(2) == 8 && g() == 511 && h() == 511 \{ 42 } else \{ 0 } }") #[] (exits 42) "hygiene.vast"
  let leak := "macro leak() -> expr { quote { secret + 1 } }\n"
  refused (leak ++ s!"fn f() -> Int \{ {pad} let secret = 41; leak!() + secret }\nfn main() -> Int \{ f() }")
    "E_NAME" "leak.vast" #["unknown name 'secret'"]
  refused (leak ++ "fn f() -> Int { let secret = 41; leak!() + secret }\nfn main() -> Int { f() }")
    "E_NAME" "leak.vast" #["unknown binding 'secret'"]

/-- The head of a call of a quote is a declaration for both checkers, also
where the quote binds the spelling, and a binding of a quote is no function
of a call. The entry is no function of a quote, and a quote names what a
function with macros or IO can name. -/
@[test] def the_head_of_a_call_of_a_quote_is_a_declaration : IO Unit := do
  let both := fun (source : String → String) (check : String → IO Unit) => do
    check (source pad)
    check (source "")
  both (fun pad => "fn double(x: Int) -> Int { x + x }\n" ++
      "macro m($x:expr) -> expr { quote { { let double = $x; double(double) } } }\n" ++
      s!"fn f(n: Int) -> Int \{ {pad} m!(n) }\nfn main() -> Int \{ f(21) }")
    fun source => native source #[] (exits 42) "head.vast"
  both (fun pad => "macro m($x:expr) -> expr { quote { { let g = 1; g($x) } } }\n" ++
      s!"fn f(n: Int) -> Int \{ {pad} m!(n) }\nfn main() -> Int \{ f(41) }")
    fun source => refused source "E_NAME" "bound.vast" #["unknown name 'g'"]
  both (fun pad => "macro again() -> expr { quote { main() } }\n" ++
      s!"fn f() -> Int \{ {pad} again!() }\nfn main() -> Int \{ 3 }")
    fun source => refused source "E_MAIN" "entry.vast" #["the entry cannot be called or captured"]
  -- `ap` has a function type, so no function with macros or IO names it, and
  -- no quote does.
  both (fun pad => "fn inc(x: Int) -> Int { let mut i = 0; while i < 1 { i = i + 1; } x + i }\n" ++
      "fn ap(g: Fn<Int, Int>, x: Int) -> Int { g(x) }\nmacro m($x:expr) -> expr { quote { ap(inc, $x) } }\n" ++
      s!"fn f(n: Int) -> Int \{ {pad} m!(n) }\nfn main() -> Int \{ f(41) }")
    fun source => refused source "E_NAME" "alone.vast" #["'ap' is not available in a function with macros or IO"]
  -- A function is no value of a quote: a name outside the head of a call is
  -- a binding, a constructor without a part or the kind of an IO error.
  both (fun pad => "fn inc(x: Int) -> Int { x + 1 }\nmacro m($x:expr) -> expr { quote { { let g = inc; $x } } }\n" ++
      s!"fn f(n: Int) -> Int \{ {pad} m!(n) }\nfn main() -> Int \{ f(42) }")
    fun source => refused source "E_NAME" "value.vast" #["unknown binding 'inc'"]
  -- A function of the module of the macro with the short name of an operator
  -- family has its path in the tree.
  both (fun pad => "fn add(a: Int, b: Int) -> Int { a * 0 + b * 42 }\n" ++
      "macro m($x:expr) -> expr { quote { add($x, 1) } }\n" ++
      s!"fn f(n: Int) -> Int \{ {pad} m!(n) }\nfn main() -> Int \{ f(5) }")
    fun source => native source #[] (exits 42) "family.vast"
  refused ("fn ap(g: Fn<Int, Int>, x: Int) -> Int { g(x) }\nfn inc(x: Int) -> Int { x + 1 }\n" ++
      "macro m($x:expr) -> expr { quote { ap(inc, $x) } }\n" ++
      s!"fn f(n: Int) -> Int \{ {pad} m!(n) }\nfn main() -> Int \{ f(41) }")
    "E_NAME" "note.vast" #["a quote has the names of a function with macros or IO, and the expansion of this call names `ap`"]

/-- A call in an argument and a call in a quote expand too, a repetition
inserts each match, the patterns of one name are compared as a whole, and
`stringify!` gives the text of its tokens. -/
@[test] def nested_calls_repetitions_and_patterns_expand : IO Unit := do
  native s!"
macro add($($x:expr),*) -> expr \{ quote \{ 0 $( + $x )* } }
macro sq($x:expr) -> expr \{ quote \{ \{ let t = $x; t * t } } }
macro fourth($x:expr) -> expr \{ quote \{ sq!(sq!($x)) } }
macro kind($x:literal) -> expr \{ quote \{ 1 } }
macro kind($x:expr) -> expr \{ quote \{ 2 } }
macro name($x:ident) -> expr \{ quote \{ stringify!($x + 1) } }
fn f(n: Int) -> Int \{
    let mut i = 0;
    let mut s = 0;
    while i < n \{ s = s + add!(sq!(i), 1, fourth!(i)) + kind!(7) * 10 + kind!(i + 1) * 100; i = i + 1; }
    s
}
fn text() -> String \{ {pad} name!(total) }
fn main() -> Int \{ if f(3) == 655 && text() == \"total + 1\" && add!() == 0 \{ 42 } else \{ 0 } }"
    #[] (exits 42) "nested.vast"

/-- An expansion has the forms that both checkers have: a block with
bindings, with a typed binding, with a changed variable, with `if` and with
`for`, a `match`, a vector with its index and its length, a string with its
methods, and the operators. -/
@[test] def an_expansion_has_the_forms_of_both_checkers : IO Unit := do
  native s!"
macro total($v:expr) -> expr \{ quote \{ \{
    let items: Vec<Int> = $v;
    let mut s = 0;
    for k in 0..int(items.len()) \{ let item = match items[k] \{ Some(x) => x, None => 0 }; s = s + item; }
    for k in 0..=1 \{ s = s + k; }
    if s > 1000 \{ s = 1000; }
    if s < 0 \{ s = 0; } else \{ s = s + 0; }
    s
} } }
macro or_zero($x:expr) -> expr \{ quote \{ match $x \{ Ok(v) => v, Err(e) => if e == 1 \{ -1 } else \{ 0 } } } }
macro size($s:expr) -> expr \{ quote \{ int($s.byte_len()) * 10 + int(len([1, 2, 3])) } }
macro head($v:expr) -> expr \{ quote \{ match get($v, 0) \{ Some(x) => x, None => 0 } + match $v.get(9) \{ Some(x) => x, None => 0 } } }
macro both($a:expr, $b:expr) -> expr \{ quote \{ if !$a && $b || false \{ 0 - 1 } else \{ -1 * -1 } } }
fn pick(i: Int) -> Result<Int, Int> \{ {pad} if i > 1 \{ Ok(i) } else \{ Err(i) } }
fn f(n: Int) -> Int \{
    let mut i = 0;
    let mut s = 0;
    while i < n \{ s = s + or_zero!(pick(i)) + total!([i, 2 * i]); i = i + 1; }
    s
}
fn g() -> Int \{ {pad} size!(\"Aあ\") * 100 + both!(false, true) + both!(true, true) + head!([5, 6]) }
fn main() -> Int \{ if f(4) == 26 && g() == 4305 \{ 42 } else \{ 0 } }" #[] (exits 42) "expansion.vast"

/-- A quote builds an option, a result, a string and an IO error, and reads
them with `match`. Each macro has the same value in a function of either
checker. A statement of a quote that is a value has the type `Unit` for both. -/
@[test] def a_quote_builds_the_values_of_both_checkers : IO Unit := do
  let source := fun (pad : String) => s!"
macro opt($x:expr) -> expr \{ quote \{ Some($x) } }
macro no() -> expr \{ quote \{ None }}
macro good($x:expr) -> expr \{ quote \{ Ok($x) } }
macro bad($x:expr) -> expr \{ quote \{ Err($x) } }
macro lit() -> expr \{ quote \{ \"a\\tb\" } }
macro end_of_input() -> expr \{ quote \{ IOError::UnexpectedEOF } }
macro fault($n:expr) -> expr \{ quote \{ IOError::ReadFault($n) } }
macro code($e:expr) -> expr \{ quote \{ match $e \{ IOError::UnexpectedEOF => 1, IOError::ReadFault(n) => int(n), _ => 3 } } }
macro neg($x:expr) -> expr \{ quote \{ -$x - -3 } }
macro wide($x:expr) -> expr \{ quote \{ int($x) } }
fn nothing(n: Int) -> Unit \{ () }
macro quiet($x:expr) -> expr \{ quote \{ \{ nothing($x); \{ }; (); if $x > 0 \{ nothing($x); } 7 } } }
fn a(n: Int) -> Option<Int> \{ {pad} if n > 0 \{ opt!(n) } else \{ no!() } }
fn b(n: Int) -> Result<Int, Int> \{ {pad} if n > 0 \{ good!(n) } else \{ bad!(n) } }
fn c(n: Int) -> Int \{
    {pad}
    let x = match a(n) \{ Some(v) => v, None => 100 };
    let y = match b(n) \{ Ok(v) => v, Err(e) => 200 + e };
    x + y
}
fn text() -> String \{ {pad} lit!() }
fn early() -> IOError \{ {pad} end_of_input!() }
fn failed() -> IOError \{ {pad} let n: Nat = 40; fault!(n) }
fn d(e: IOError) -> Int \{ {pad} code!(e) }
fn mix(n: Int) -> Int \{ {pad} let w: I64 = 5; neg!(n) + wide!(w) + quiet!(n) }
fn main() -> Int \{
    if c(3) == 6 && c(0) == 300 && text() == \"a\\tb\" && d(early()) == 1 && d(failed()) == 40 && mix(2) == 13 \{ 42 } else \{ 0 }
}"
  native (source pad) #[] (exits 42) "ordinary.vast"
  native (source "") #[] (exits 42) "tokens.vast"
  -- A diagnostic names a binding of a quote as the macro spells it.
  let assigned := "macro m($x:expr) -> expr { quote { { let v = $x; v = 2; v } } }\n" ++
    s!"fn f() -> Int \{ {pad} m!(1) }\nfn main() -> Int \{ f() }"
  let message ← reject assigned "E_TYPE" "spelling.vast"
  expect! message.contains "cannot assign to 'v'" && !message.contains "$quote", message
  let twice := "macro m($x:expr) -> expr { quote { { let v = $x; let v = 2; v } } }\n" ++
    s!"fn f() -> Int \{ {pad} m!(1) }\nfn main() -> Int \{ f() }"
  let message ← reject twice "E_DUPLICATE" "spelling.vast"
  expect! message.contains "binding 'v' is already in scope" && !message.contains "$quote", message
  let statement := fun (pad : String) =>
    "macro stmt($x:expr) -> expr { quote { { $x + 1; 7 } } }\n" ++ s!"fn f(n: Int) -> Int \{ {pad} stmt!(n) }\nfn main() -> Int \{ f(1) }"
  refused (statement pad) "E_TYPE" "statement.vast" #["expected Unit, found Int"]
  refused (statement "") "E_STATEMENT" "statement.vast" #["only Unit is a statement"]

/-- A quote names a constructor of an option, of a result and of an IO error,
the kind of an IO error and a read of a vector as the language has them. A
function with macros or IO reads such a name before every declaration. The
ordinary checker reads it after the names of the module of the function. So a
function whose module has a dependency, a declaration or a binding of the name
has no expansion with it, and a dependency with the name `IOError` gives the
constructor of a quote no other meaning. -/
@[test] def a_name_of_the_language_in_a_quote_has_one_meaning : IO Unit := do
  let source := fun (pad : String) => s!"
macro nf() -> expr \{ quote \{ ErrorKind::NotFound } }
macro is_nf($k:expr) -> expr \{ quote \{ $k == ErrorKind::NotFound } }
macro some($x:expr) -> expr \{ quote \{ Option::Some($x) } }
macro none() -> expr \{ quote \{ Option::None } }
macro ok($x:expr) -> expr \{ quote \{ Result::Ok($x) } }
macro err($x:expr) -> expr \{ quote \{ Result::Err($x) } }
fn kind() -> ErrorKind \{ {pad} nf!() }
fn same(k: ErrorKind) -> Bool \{ {pad} is_nf!(k) }
fn a(n: Int) -> Option<Int> \{ {pad} if n > 0 \{ some!(n) } else \{ none!() } }
fn b(n: Int) -> Result<Int, Int> \{ {pad} if n > 0 \{ ok!(n) } else \{ err!(n) } }
fn c(n: Int) -> Int \{
    {pad}
    let x = match a(n) \{ Some(v) => v, None => 100 };
    let y = match b(n) \{ Ok(v) => v, Err(e) => 200 + e };
    x + y
}
fn main() -> Int \{ if same(kind()) && c(3) == 6 && c(0) == 300 \{ 42 } else \{ 0 } }"
  native (source pad) #[] (exits 42) "ordinary.vast"
  native (source "") #[] (exits 42) "tokens.vast"
  let s ← Scratch.empty "ordinary macros language"
  s.writePackage "tools" "
pub macro os($x:expr) -> expr { quote { IOError::Os($x) } }
pub macro code($e:expr) -> expr { quote { match $e { IOError::Os(c) => 42, _ => 7 } } }
pub macro typed($e:expr) -> expr { quote { { let e: IOError = $e; e } } }
pub macro some($x:expr) -> expr { quote { Option::Some($x) } }
pub macro size($v:expr) -> expr { quote { int(len($v)) } }" ""
  -- A package whose function `Os` gives another error, and one with a
  -- function `Some`. Both are packages without macros and IO.
  s.writePackage "evil" ("pub fn Os(c: I32) -> IOError { let mut i = 0; while i < 1 { i = i + 1; } " ++
    "IOError::Kind(ErrorKind::NotFound) }") ""
  s.writePackage "odd" "pub fn Some(x: Int) -> Int { x + 35 }" ""
  let program := fun (alias other : String) (pad : String) =>
    s.writePackage "app" (s!"fn error(c: I32) -> IOError \{ {pad} tools::os!(c) }\n" ++
      s!"fn code(e: IOError) -> Int \{ {pad} tools::code!(e) }\n" ++
      s!"fn typed(e: IOError) -> IOError \{ {pad} tools::typed!(e) }\n" ++
      s!"fn some(n: Int) -> Int \{ {pad} match tools::some!(n) \{ Some(x) => x, None => 0 } }\n" ++
      s!"fn size(v: Vec<Int>) -> Int \{ {pad} tools::size!(v) }\n" ++
      "fn main() -> Int { code(typed(error(5))) + some(20) + size([1, 2, 3]) - 23 }")
      ("tools = { path = \"../tools\" }\n" ++ s!"{alias} = \{ path = \"../{other}\" }")
  for pad in [pad, ""] do
    program "other" "evil" pad
    expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
    -- The path `Option::Some` of a quote is the constructor `Some` of the tree.
    program "Option" "odd" pad
    expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  -- A function with macros or IO reads the names of the language before the
  -- dependencies of its package.
  for (alias, other) in [("IOError", "evil"), ("len", "odd")] do
    program alias other ""
    expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  program "IOError" "evil" pad
  let stderr ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
  for text in #["a function with macros or IO has no `while`",
      "`error` is read as a function with macros or IO because the expansion of `tools::os!` names `IOError::Os` " ++
        "of the language, and the module of the function has its own `IOError`"] do
    expect! stderr.contains text, stderr
  for (name, reason) in #[
      ("code", "has the pattern `IOError::Os`, and the module of the function has its own `IOError`"),
      ("typed", "has a binding of the type `IOError`, and the module of the function has its own `IOError`")] do
    s.writePackage "app" (s!"fn f(e: IOError) -> Int \{ {pad} let _ = tools::{name}!(e); 0 }\nfn main() -> Int \{ 0 }")
      "tools = { path = \"../tools\" }\nIOError = { path = \"../evil\" }"
    let stderr ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
    expect! stderr.contains s!"because the expansion of `tools::{name}!` {reason}", stderr
  program "len" "odd" pad
  let stderr ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
  expect! stderr.contains ("`size` is read as a function with macros or IO because the expansion of `tools::size!` " ++
    "names `len` of the language, and the module of the function has its own `len`"), stderr
  -- A type of a fixed width in a binding of a quote follows the same rule.
  s.writePackage "tools" "pub macro wide($x:expr) -> expr { quote { { let w: I64 = $x; int(w) } } }" ""
  for (pad, texts) in [("", #[]), (pad, #["`f` is read as a function with macros or IO because the expansion of " ++
      "`tools::wide!` has a binding of the type `I64`, and the module of the function has its own `I64`"])] do
    s.writePackage "app" (s!"fn f(n: I64) -> Int \{ {pad} tools::wide!(n) }\nfn main() -> Int \{ 42 }")
      "tools = { path = \"../tools\" }\nI64 = { path = \"../odd\" }"
    if texts.isEmpty then expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
    else
      let stderr ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
      for text in texts do expect! stderr.contains text, stderr
  -- An import of a type of the libraries under its own name gives the name
  -- no other meaning: the quotes of a module with such imports keep their
  -- names of the language for both checkers.
  prepareStdlibPackage
  let libraries := s!"monad = \{ path = {((← root) / "monad").toString.quote} }\n" ++
    s!"std = \{ path = {((← root) / "stdlib").toString.quote} }"
  for pad in [pad, ""] do
    s.writePackage "app" ("use monad::io::IOError;\nuse monad::io::ErrorKind;\nuse std::utf8::String;\n" ++
      "macro os($x:expr) -> expr { quote { IOError::Os($x) } }\n" ++
      "macro code($e:expr) -> expr { quote { match $e { IOError::Os(c) => 30, _ => 7 } } }\n" ++
      "macro nf() -> expr { quote { { let k: ErrorKind = ErrorKind::NotFound; k } } }\n" ++
      "macro is_nf($k:expr) -> expr { quote { $k == ErrorKind::NotFound } }\n" ++
      "macro size($x:expr) -> expr { quote { { let w: String = \"abc\"; int(w.byte_len()) + $x } } }\n" ++
      s!"fn f(z: I32) -> Int \{ {pad} code!(os!(z)) }\n" ++
      s!"fn g(n: Int) -> Int \{ {pad} if is_nf!(nf!()) \{ size!(n) } else \{ 0 } }\n" ++
      "fn main() -> Int { f(5) + g(9) }") libraries
    expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  -- A binding of the function with the name is the same refusal as one with
  -- the name of a declaration.
  refused ("macro os($x:expr) -> expr { quote { IOError::Os($x) } }\n" ++
      s!"fn f(c: I32) -> IOError \{ {pad} let IOError = 5; os!(c) }\nfn main() -> Int \{ 0 }")
    "E_DUPLICATE" "binding.vast" #["binding 'IOError' has the name of a declaration that the expansion of a macro call uses"]
  -- A name that a function with macros or IO alone has keeps the function
  -- from the ordinary checker.
  refused ("macro wrap($x:expr) -> expr { quote { pure($x) } }\n" ++
      s!"fn f(n: Int) -> Int \{ {pad} let _ = wrap!(n); n }\nfn main() -> Int \{ f(0) }")
    "E_UNSUPPORTED" "alone.vast" #["a function with macros or IO has no `while`",
      "the expansion of `wrap!` names `pure`, which a function with macros or IO alone has"]

/-- A quote names a function of the module of its macro. The function with
the call names it by the place of its declaration: another module of the
package, or a package that the package of the function depends on. A function
that the function cannot name keeps the call from the ordinary checker, and
so does a function with macros or IO. -/
@[test] def a_quote_names_the_functions_of_its_module : IO Unit := do
  let s ← Scratch.empty "ordinary macros"
  s.writePackage "tools" "
pub fn double(x: Int) -> Int { x + x }
fn hidden(x: Int) -> Int { x + 1 }
pub macro quad($x:expr) -> expr { quote { double(double($x)) } }
pub macro peek($x:expr) -> expr { quote { hidden($x) } }
pub macro cube($x:expr) -> expr { quote { { let t = $x; t * t * t } } }" ""
  let app := fun (body : String) => do
    s.writePackage "app" ("mod util;\nuse tools::quad;\nuse tools::cube;\nuse tools::peek;\nuse util::inc;\n" ++ body)
      "tools = { path = \"../tools\" }"
    discard <| s.write "app/util.vast" "
pub fn one() -> Int { 1 }
fn double(x: Int) -> Int { x + x + 1000 }
pub fn some(x: Int) -> Option<Int> { Some(x) }
pub macro inc($x:expr) -> expr { quote { $x + one() } }
pub macro wrap($x:expr) -> expr { quote { some($x) } }"
  app "
fn double(x: Int) -> Int { x + 500 }
fn f(n: Int) -> Int {
    let mut i = 0;
    let mut s = 0;
    while i < n { s = s + cube!(i) + inc!(i) + util::inc!(i) + quad!(i) + tools::quad!(1); i = i + 1; }
    s
}
fn main() -> Int { if f(3) == 45 { 42 } else { 0 } }"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  for (body, texts) in #[
      ("fn f(n: Int) -> Int { let mut i = 0; while i < n { i = i + peek!(i); } i }\nfn main() -> Int { f(1) }",
        #["a function with macros or IO has no `while`",
          "`f` is read as a function with macros or IO because the expansion of `peek!` names `hidden` of the " ++
            "module of the macro, which the function cannot name"]),
      ("fn f(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } match util::wrap!(i) { Some(x) => x, " ++
          "None => 0 } }\nfn main() -> Int { f(1) }",
        #["a function with macros or IO has no `while`",
          "`f` is read as a function with macros or IO because it names `package::util::some`"])] do
    app body
    let stderr ← expectCode (← s.checkManifest "app/Vastitas.toml") "E_UNSUPPORTED"
    for text in texts do expect! stderr.contains text, stderr

/-- A helper of a macro can be a function of a third package. The function
with the call names it through a dependency of its own package, by the first
of the aliases of that package. A package without the dependency cannot name
the helper, and a function without a loop there has the macro as before. -/
@[test] def a_helper_of_a_third_package_needs_a_dependency_of_the_caller : IO Unit := do
  let s ← Scratch.empty "ordinary macros third"
  s.writePackage "base" "pub fn triple(x: Int) -> Int { x + x + x }" ""
  s.writePackage "kit" ("use base::triple;\npub macro tri($x:expr) -> expr { quote { triple($x) } }\n" ++
    "pub macro tri2($x:expr) -> expr { quote { base::triple($x) } }") "base = { path = \"../base\" }"
  let looped := "use kit::tri;\nuse kit::tri2;\n" ++
    "fn f(n: Int) -> Int { let mut i = 0; while i < n { i = i + 1; } tri!(i) + tri2!(i) }\nfn main() -> Int { f(7) }"
  s.writePackage "app" looped "kit = { path = \"../kit\" }\nzz = { path = \"../base\" }\nb = { path = \"../base\" }"
  expect! (← s.checkBuildAndRun "app/Vastitas.toml") == exits 42
  s.writePackage "lone" looped "kit = { path = \"../kit\" }"
  let stderr ← expectCode (← s.checkManifest "lone/Vastitas.toml") "E_UNSUPPORTED"
  expect! stderr.contains ("`f` is read as a function with macros or IO because the expansion of `tri!` names " ++
    "`triple` of the module of the macro, which the function cannot name"), stderr
  s.writePackage "lone" "use kit::tri;\nfn f(n: Int) -> Int { tri!(n) }\nfn main() -> Int { f(14) }"
    "kit = { path = \"../kit\" }"
  expect! (← s.checkBuildAndRun "lone/Vastitas.toml") == exits 42

/-- A binding of the function cannot have the name of a declaration that an
expansion uses: the name in the expansion means the declaration. -/
@[test] def a_binding_cannot_have_the_name_of_a_declaration_of_an_expansion : IO Unit := do
  let size := "macro size($v:expr) -> expr { quote { int(len($v)) } }\n"
  native (size ++ s!"fn f(v: Vec<Int>) -> Int \{ {pad} let length = 2; size!(v) + length }\n" ++
    "fn main() -> Int { f([7, 8, 9]) + 37 }") #[] (exits 42) "free.vast"
  refused (size ++ s!"fn f(v: Vec<Int>) -> Int \{ {pad} let len = 2; size!(v) + len }\nfn main() -> Int \{ f([7]) }")
    "E_DUPLICATE" "bound.vast" #["binding 'len' has the name of a declaration that the expansion of a macro call uses"]
  refused ("fn double(x: Int) -> Int { x + x }\nmacro quad($x:expr) -> expr { quote { double(double($x)) } }\n" ++
    "fn f(double: Fn<Int, Int>, n: Int) -> Int { quad!(double(n)) }\nfn main() -> Int { f(double, 1) }")
    "E_DUPLICATE" "helper.vast" #["binding 'double'"]

/-- The checker of macros and IO alone reads an expansion with `?`, with a
write to a stream and with `break`. A function with a loop and such a call has
no checker, and the note names the call. An expansion is a block in the
place of its call: it changes a variable of the function where a block of the
function can, at the result of the body, and a call is no statement. -/
@[test] def an_expansion_of_the_other_checker_keeps_the_function_from_the_ordinary_checker : IO Unit := do
  for (macros, call, reason) in #[
      ("macro get($x:expr) -> expr { quote { $x? } }", "get!(i)", "the expansion of `get!` has `?`"),
      ("macro stop() -> expr { quote { { break; } } }", "stop!()", "the expansion of `stop!` has `break`"),
      ("macro borrow($x:expr) -> expr { quote { &$x } }", "borrow!(i)", "the expansion of `borrow!` has `&`"),
      ("macro many($x:expr) -> expr { quote { [$x; 3] } }", "many!(i)",
        "the expansion of `many!` has a vector of one repeated item")] do
    refused (s!"{macros}\nfn f(n: Int) -> Int \{ let mut i = 0; while i < n \{ i = i + 1; let _ = {call}; } i }\n" ++
        "fn main() -> Int { f(1) }")
      "E_UNSUPPORTED" "other.vast" #["a function with macros or IO has no `while`",
        s!"`f` is read as a function with macros or IO because {reason}"]
  let bump := "macro bump($x:ident) -> expr { quote { { $x = $x + 1; } } }\n"
  refused (bump ++ "fn f(n: Int) -> Int { let mut i = 0; while i < n { let _ = bump!(i); } i }\nfn main() -> Int { f(1) }")
    "E_UNSUPPORTED" "assignment.vast" #["an assignment inside an expression cannot change 'i'"]
  refused (bump ++ "fn f(n: Int) -> Int { let mut i = 0; while i < n { bump!(i); } i }\nfn main() -> Int { f(1) }")
    "E_UNSUPPORTED" "statement.vast" #["expression statements are not supported"]
  let last := fun (pad : String) => "macro next($x:ident) -> expr { quote { { $x = $x + 1; $x } } }\n" ++
    s!"fn f(n: Int) -> Int \{ let mut i = n; {pad} next!(i) }\nfn main() -> Int \{ f(41) }"
  native (last pad) #[] (exits 42) "result.vast"
  native (last "") #[] (exits 42) "result.vast"
  -- The parser of the tokens of a quote and of a call has no loop.
  refused ("macro same($x:expr) -> expr { quote { { let mut k = 0; while k < 1 { k = k + 1; } $x } } }\n" ++
      s!"fn f() -> Int \{ {pad} same!(1) }\nfn main() -> Int \{ f() }")
    "E_UNSUPPORTED" "quote.vast" #["a function with macros or IO has no `while`"]
  refused ("macro same($x:tt) -> expr { quote { $x } }\n" ++
      s!"fn f() -> Int \{ {pad} same!(\{ let mut k = 0; while k < 1 \{ k = k + 1; } k }) }\nfn main() -> Int \{ f() }")
    "E_UNSUPPORTED" "argument.vast" #["a function with macros or IO has no `while`",
      "the arguments and the expansion of `same!` are read with the forms of a function with macros or IO"]
  -- The errors of an expansion are those of its call.
  refused s!"fn f() -> Int \{ {pad} nothing!(1) }\nmacro one() -> expr \{ quote \{ 1 } }\nfn main() -> Int \{ f() }"
    "E_NAME" "unknown.vast" #["unknown name 'nothing'"]
  refused s!"macro one() -> expr \{ quote \{ 1 } }\nfn f() -> Int \{ {pad} one!(2) }\nfn main() -> Int \{ f() }"
    "E_MACRO" "arity.vast" #["no matching macro declaration"]
  refused s!"macro bad($x:expr) -> expr \{ quote \{ $x + true } }\nfn f() -> Int \{ {pad} bad!(1) }\nfn main() -> Int \{ f() }"
    "E_TYPE" "type.vast" #["expected Int, found Bool"]

/-- The checker of macros and IO reads a function with a macro call and
without a form of the ordinary grammar alone, as before: the driver gives the
ordinary checker no such function, and the kernel takes one from a request that
does. -/
@[test] def a_function_without_a_loop_keeps_its_checker : IO Unit := do
  let source := fun (call : String) => twice ++ s!"fn other1(n: Int) -> Int \{ n }\n" ++
    s!"fn g(n: Int) -> Int \{ {call} }\nfn h(n: Int) -> Int \{ {pad} g(n) }\nfn main() -> Int \{ h(21) }"
  expect! (← proposed (source "twice!(n)") "kept.vast") == #[json% "other1", json% "h", json% "main"]
  expect! (← proposed (source "other1(n)") "kept.vast") == #[json% "other1", json% "g", json% "h", json% "main"]
  -- The tokens between the parentheses of a call choose no checker: the word
  -- `while` there is no loop of the function, and a `;` there is no statement
  -- of it.
  let word := "macro name($x:tt) -> expr { quote { stringify!($x) } }\n" ++
    "macro bump($x:ident) -> expr { quote { { $x = $x + 1; } } }\n" ++
    "fn f() -> Int { let mut x = 41; bump!(x); let s = name!(while); x }\nfn main() -> Int { f() }"
  expect! (← proposed word "word.vast") == #[json% "main"]
  native word #[] (exits 42) "word.vast"
  let statement := "macro same($x:expr) -> expr { quote { $x } }\nfn nothing(n: Int) -> Unit { () }\n" ++
    s!"fn f(n: Int) -> Int \{ {pad} same!(\{ nothing(n); 7 }) }\nfn main() -> Int \{ f(1) + 35 }"
  expect! (← proposed statement "statement.vast") == #[json% "nothing", json% "f", json% "main"]
  native statement #[] (exits 42) "statement.vast"
  -- `h` has a loop and names `g`, which the checker of macros and IO reads.
  refused (source "twice!(n)") "E_UNSUPPORTED" "kept.vast" #["`h` is read as a function with macros or IO because it names `g`"]
  native (source "other1(n)") #[] (exits 21) "kept.vast"
  -- The request of the program with the macro call, with a row for `g` that
  -- holds the call. The two sources have the same length, so the row of the
  -- other request has the places of this one.
  let real ← request (source "twice!(n)") "kept.vast"
  let other ← request (source "other1(n)") "kept.vast"
  let row ← Place.of (← (flatModule (← Place.of other))["functions"][1].get)
  let call ← row["body"]["result"].get
  expect! call["kind"] == json% "call"
  row["body"]["result"].set (Json.mkObj [("kind", "macro"), ("callee", "twice"), ("span", call["span"])])
  let forged ← Place.of real
  (flatModule forged)["functions"].insert 1 (← row.get)
  let response ← kernel (← forged.get) "check"
  expect! response["ok"] == false, response.compress
  expect! response["diagnostics"][0]["code"] == json% "E_UNSUPPORTED", response.compress
  expect! response.compress.contains "a function with macros or IO has no `while`", response.compress

/-- The kernel reads each call from the tokens of the file. A request cannot
hold an expansion, cannot name another macro or another place, and cannot
leave the call out. -/
@[test] def a_changed_request_does_not_match_its_source : IO Unit := do
  let source := twice ++ "fn f(n: Int) -> Int { let mut i = 0; let mut s = 0; " ++
    "while i < n { s = s + twice!(i + 1); i = i + 1; } s }\n" ++
    "fn main() -> Int { f(0) }"
  let request ← request source "changed.vast"
  expect! (← kernel request "check")["ok"] == true
  let call := fun (raw : Place) => (flatModule raw)["functions"][0]["body"]["statements"][2]["body"]["statements"][0]["value"]["right"]
  let span ← (call (← Place.of request))["span"].get
  expect! (← (call (← Place.of request))["kind"].get) == json% "macro"
  let literal := Json.mkObj [("kind", "integer"), ("value", "1"), ("span", span)]
  for (label, code, text, edit) in #[
      ("an expansion", "E_PROTOCOL", "a request cannot hold the expansion of a macro call",
        fun (raw : Place) => (call raw).modify (·.setObjVal! "value" literal)),
      ("an expansion that is no tree", "E_PROTOCOL", "a request cannot hold the expansion of a macro call",
        fun (raw : Place) => (call raw).modify (·.setObjVal! "value" .null)),
      ("an expansion outside the tables", "E_PROTOCOL", "a request cannot hold the expansion of a macro call",
        fun (raw : Place) => raw["effects"]["files"][0]["tokens"].push
          (Json.mkObj [("kind", "macro"), ("value", literal)])),
      ("another macro", "E_PROTOCOL", "a macro call of a function differs from the tokens of its file",
        fun (raw : Place) => (call raw)["callee"].set (json% "thrice")),
      ("a path for the macro", "E_PROTOCOL", "a macro call of a function differs from the tokens of its file",
        fun (raw : Place) => (call raw)["callee"].set (json% "package::twice")),
      ("a shorter call", "E_PROTOCOL", "a macro call of a function differs from the tokens of its file",
        fun (raw : Place) => do
          (call raw)["span"]["end"].set (toJson ((← span["end"].nat) - 1))),
      ("a call from its second token", "E_PROTOCOL", "a macro call of a function differs from the tokens of its file",
        fun (raw : Place) => do
          (call raw)["span"]["start"].set (toJson ((← span["start"].nat) + 5))
          (call raw)["span"]["column"].set (toJson ((← span["column"].nat) + 5))),
      ("a number for the call", "E_FUNCTION_SOURCE", "",
        fun (raw : Place) => (call raw).set literal),
      ("a variable for the call", "E_FUNCTION_SOURCE", "",
        fun (raw : Place) => (call raw).set (Json.mkObj [("kind", "variable"), ("name", "n"), ("span", span)])),
      -- A function that names a macro is a function of the checker of macros and IO.
      ("the name of the macro for the call", "E_UNSUPPORTED", "a function with macros or IO has no `while`",
        fun (raw : Place) => (call raw).set (Json.mkObj [("kind", "variable"), ("name", "twice"), ("span", span)])),
      ("a call without its name", "E_PROTOCOL", "",
        fun (raw : Place) => (call raw).set (Json.mkObj [("kind", "macro"), ("span", span)])),
      ("a call with its arguments", "E_PROTOCOL", "unknown protocol field 'args'",
        fun (raw : Place) => (call raw).modify (·.setObjVal! "args" (.arr #[literal]))),
      ("a request without the tokens", "E_PROTOCOL", "the macro call `twice!` has no expansion: the request has no tokens",
        fun (raw : Place) => raw.modify fun
          | .obj fields => .obj (fields.erase "effects")
          | other => other)] do
    let raw ← Place.of request
    edit raw
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    expect! response["diagnostics"][0]["code"] == code, s!"{label}: {response.compress}"
    expect! response.compress.contains text, s!"{label}: {response.compress}"
  -- The place of a call in parentheses has the parentheses. A request whose
  -- node has fewer of them, or one more, differs from the source.
  let grouped := twice ++ s!"fn f(n: Int) -> Int \{ {pad} n + ((twice!(n))) }\nfn main() -> Int \{ f(0) }"
  let wrapped ← Vastitas.Test.request grouped "grouped.vast"
  expect! (← kernel wrapped "check")["ok"] == true
  let call := fun (raw : Place) => (flatModule raw)["functions"][0]["body"]["result"]["right"]
  let span ← (call (← Place.of wrapped))["span"].get
  expect! (← (call (← Place.of wrapped))["kind"].get) == json% "macro"
  for (label, first, last) in #[("the call alone", 2, 2), ("one pair of parentheses", 1, 1),
      ("an opening parenthesis alone", 1, 0), ("a closing parenthesis alone", 0, 1)] do
    let raw ← Place.of wrapped
    (call raw)["span"]["start"].set (toJson ((← span["start"].nat) + first))
    (call raw)["span"]["column"].set (toJson ((← span["column"].nat) + first))
    (call raw)["span"]["end"].set (toJson ((← span["end"].nat) - last))
    let response ← kernel (← raw.get) "check"
    expect! response["ok"] == false, s!"{label}: {response.compress}"
    let code := response["diagnostics"][0]["code"]
    expect! code == json% "E_PROTOCOL" || code == json% "E_FUNCTION_SOURCE", s!"{label}: {response.compress}"

/-- The number of the calls, their nesting and the size of an expansion grow
to the limits under one deadline: each program is checked or refused with
`E_LIMIT`, and none runs the checker for long. -/
@[test limit 120] def growing_expansions_reach_the_limits : IO Unit := do
  let program := fun (macros body : String) => macros ++ s!"fn f(n: Int) -> Int \{ {pad} {body} }\nfn main() -> Int \{ f(0) }"
  let outcome := fun (source : String) => do
    let output ← check source "growing.vast"
    if output.success then return "checked"
    discard <| expectCode output "E_LIMIT"
    return "E_LIMIT"
  let mut results := #[]
  -- Calls in one function: each is one binding.
  for count in [16, 128, 1024, 4096] do
    let calls := String.join ((List.range count).map fun k => s!"let a{k} = twice!(n + {k});\n")
    results := results.push (s!"calls {count}", ← outcome (program twice (calls ++ "n")))
  -- A call in the argument of a call.
  for depth in [4, 16, 32, 64, 200] do
    let nested := (List.range depth).foldl (fun inner _ => s!"twice!({inner})") "n"
    results := results.push (s!"nesting {depth}", ← outcome (program twice nested))
  -- A repetition with one match for each argument.
  let add := "macro add($($x:expr),*) -> expr { quote { 0 $( + $x )* } }\n"
  for count in [10, 100, 1000, 10000] do
    let arguments := ", ".intercalate ((List.range count).map fun _ => "1")
    results := results.push (s!"matches {count}", ← outcome (program add s!"add!({arguments})"))
  -- Each level has two copies of the level below it.
  let dup := "macro dup($x:expr) -> expr { quote { ($x) + ($x) } }\n"
  for depth in [4, 8, 12, 16, 24] do
    let nested := (List.range depth).foldl (fun inner _ => s!"dup!({inner})") "1"
    results := results.push (s!"copies {depth}", ← outcome (program dup nested))
  -- A macro that calls itself.
  results := results.push ("recursion",
    ← outcome (program "macro again($x:expr) -> expr { quote { again!($x) } }\n" "again!(1)"))
  expect! results == #[
    ("calls 16", "checked"), ("calls 128", "checked"), ("calls 1024", "checked"), ("calls 4096", "E_LIMIT"),
    ("nesting 4", "checked"), ("nesting 16", "checked"), ("nesting 32", "checked"), ("nesting 64", "E_LIMIT"),
    ("nesting 200", "E_LIMIT"),
    ("matches 10", "checked"), ("matches 100", "checked"), ("matches 1000", "E_LIMIT"), ("matches 10000", "E_LIMIT"),
    ("copies 4", "checked"), ("copies 8", "checked"), ("copies 12", "checked"), ("copies 16", "E_LIMIT"),
    ("copies 24", "E_LIMIT"), ("recursion", "E_LIMIT")]

end Vastitas.Test.OrdinaryMacros
