"""The tests of a checkout, as scripts/check_spec.py reads them.

`lean_tests` finds the `@[test]` declarations of a file of `tests/`, and
`python_tests` the test methods of a unittest module, each with whether it may
not run as written. `python_shadows` tells whether a directory holds a module
whose name the standard library uses.
"""
import ast
from dataclasses import dataclass
import importlib.machinery
from pathlib import Path
import re
import sys


LEAN_RAW = re.compile(r'r(#*)"')
LEAN_CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'")
LEAN_TEST = re.compile(r'^@\[test(?P<ignored> ignore "")?(?: limit \d+)?\]\s+'
                       r"def (?P<name>[A-Za-z_]\w*) : IO Unit :=", re.MULTILINE)


def lean_blank(source):
    """Remove the comments and the contents of string literals, and keep the
    code inside an interpolated string. Keep newlines."""
    out, i, n = [], 0, len(source)
    # The strings around the position: the depth of the braces in each
    # interpolation that is open.
    braces = []

    def word_before(index):
        return index > 0 and (source[index - 1].isalnum() or source[index - 1] in "_'!?»")

    def string(index, interpolated):
        """Read the rest of a string. Return the index after it, or after the
        brace that opens an interpolation."""
        while index < n:
            char = source[index]
            if char == "\\":
                index += 2
                continue
            if char == '"':
                out.append('"')
                return index + 1
            if char == "{" and interpolated:
                out.append('" ')
                braces.append(0)
                return index + 1
            if char == "\n":
                out.append(char)
            index += 1
        return n

    while i < n:
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = n if end < 0 else end
        elif source.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if source.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif source.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    out.append("\n" if source[i] == "\n" else "")
                    i += 1
        elif not word_before(i) and (raw := LEAN_RAW.match(source, i)):
            end = source.find('"' + raw.group(1), raw.end())
            end = n if end < 0 else end + 1 + len(raw.group(1))
            out.append('""' + "\n" * source.count("\n", i, end))
            i = end
        elif not word_before(i) and (char := LEAN_CHAR.match(source, i)):
            out.append("''")
            i = char.end()
        elif source[i] == '"':
            out.append('"')
            i = string(i + 1, source[max(0, i - 2):i] in ("s!", "m!", "f!"))
        elif braces and source[i] == "}" and braces[-1] == 0:
            braces.pop()
            out.append(' "')
            i = string(i + 1, True)
        else:
            if braces and source[i] in "{}":
                braces[-1] += 1 if source[i] == "{" else -1
            out.append(source[i])
            i += 1
    return "".join(out)


@dataclass
class LeanTest:
    ignored: bool = False
    conditional: bool = False


def lean_tests(source):
    """Map the name of each test to its LeanTest. A test is a declaration
    `def name : IO Unit :=` at the start of a line, right after the attribute
    `@[test]`, which may say `ignore "reason"` and `limit seconds`. The
    declaration is conditional when it reads the platform to return at once.
    Lean reads nothing after `#exit`."""
    text = re.split(r"^#exit\b", lean_blank(source), maxsplit=1, flags=re.MULTILINE)[0]
    found = {}
    for match in LEAN_TEST.finditer(text):
        body = re.split(r"^\S", text[match.end():], maxsplit=1, flags=re.MULTILINE)[0]
        conditional = re.search(r"\bPlatform\.\w+ (?:do|then) return\b", re.sub(r"\s+", " ", body)) is not None
        found[match["name"]] = LeanTest(match["ignored"] is not None, conditional)
    return found


# Names that a test module must leave bound to unittest's own objects.
UNITTEST_NAMES = {"IsolatedAsyncioTestCase", "TestCase", "unittest"}
# Names whose use in a module may keep unittest from running its test methods
# as written, or make a failure pass.
PYTHON_SKIPS = {"SkipTest", "__unittest_expecting_failure__", "__unittest_skip__", "expectedFailure", "load_tests",
                "skip", "skipIf", "skipTest", "skipUnless"}
# Names and attributes through which code can rebind, create or delete what the check reads.
PYTHON_DYNAMIC_NAMES = {"__builtins__", "__import__", "builtins", "compile", "delattr", "eval", "exec", "globals",
                        "importlib", "locals", "setattr", "vars"}
PYTHON_DYNAMIC_ATTRIBUTES = {"__bases__", "__builtins__", "__class__", "__delattr__", "__dict__", "__mro__",
                             "__setattr__", "modules"}
# Methods through which a test class can replace how unittest calls its tests.
PYTHON_HARNESS = {"__call__", "__getattr__", "__getattribute__", "__init__", "__init_subclass__", "__new__", "debug",
                  "run"}


def python_skips(source):
    """Whether a module names a member of PYTHON_SKIPS anywhere, in any use, or
    uses a name of PYTHON_DYNAMIC_NAMES or an attribute of
    PYTHON_DYNAMIC_ATTRIBUTES."""
    return any(isinstance(node, ast.Name) and (node.id in PYTHON_SKIPS or node.id in PYTHON_DYNAMIC_NAMES)
               or isinstance(node, ast.Attribute) and (node.attr in PYTHON_SKIPS
                                                       or node.attr in PYTHON_DYNAMIC_ATTRIBUTES)
               or isinstance(node, ast.alias) and (node.name.split(".")[-1] in PYTHON_SKIPS
                                                   or node.name.split(".")[0] in PYTHON_DYNAMIC_NAMES)
               or isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.name in PYTHON_SKIPS
               for node in ast.walk(ast.parse(source)))


def python_bindings(module):
    """(name, node) for each name that the module binds or unbinds, in any scope."""
    for node in ast.walk(module):
        if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            yield node.id, node
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            yield node.name, node
        elif isinstance(node, ast.alias):
            yield node.asname or node.name.split(".")[0], node
        elif isinstance(node, ast.ExceptHandler) and node.name:
            yield node.name, node
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            yield from ((name, node) for name in node.names)
        elif isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
            yield node.name, node
        elif isinstance(node, ast.MatchMapping) and node.rest:
            yield node.rest, node


def python_tests(source):
    """(class, method) of the test methods of the unittest test cases of a
    module, mapped to whether unittest may skip them, not run them as written,
    or expect them to fail.

    A test case is a module-level class whose bases are `unittest.TestCase`,
    `unittest.IsolatedAsyncioTestCase`, those names imported from unittest, or
    other test cases of the module. Every test of the module counts as not run
    when `python_skips` holds; when anything other than these classes and the
    plain imports `import unittest` and `from unittest import ...` binds or
    unbinds a class name or a name of UNITTEST_NAMES, in any form and scope,
    or a star import from any module but unittest may; when a class name is
    used as a value rather than as a base; when code assigns or deletes an
    attribute or item of a class or of a name of UNITTEST_NAMES, or deletes
    any attribute; and when a test case or one of its methods has a decorator,
    a test case has keywords such as `metaclass`, or one defines a method of
    PYTHON_HARNESS. A test name that a class body assigns or deletes rather
    than defines, and an `async def` test of a class that is no
    IsolatedAsyncioTestCase, which unittest never awaits, count as not run
    too."""
    module = ast.parse(source)
    classes = {node.name: node for node in module.body if isinstance(node, ast.ClassDef)}
    kinds = {"TestCase", "IsolatedAsyncioTestCase", "unittest.TestCase", "unittest.IsolatedAsyncioTestCase"}

    def base_names(node):
        return [f"unittest.{base.attr}" if isinstance(base, ast.Attribute) and isinstance(base.value, ast.Name)
                and base.value.id == "unittest" else base.id if isinstance(base, ast.Name) else "?"
                for base in node.bases]

    def test_case(name, wanted=kinds, seen=()):
        node = classes.get(name)
        return node is not None and name not in seen and bool(node.bases) and all(
            base in kinds or base in classes and test_case(base, kinds, seen + (name,))
            for base in base_names(node)) and any(
            base in wanted or base in classes and test_case(base, wanted, seen + (name,)) for base in base_names(node))

    def methods(name, seen=()):
        """Each test name of the class, mapped to "sync", "async" or "unknown"
        when the class body assigns or deletes it."""
        node = classes.get(name)
        if node is None or name in seen:
            return {}
        found = {}
        for base in reversed(base_names(node)):
            found.update(methods(base, seen + (name,)))
        for item in node.body:
            if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)) and item.name.startswith("test"):
                found[item.name] = "async" if isinstance(item, ast.AsyncFunctionDef) else "sync"
            elif isinstance(item, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Delete)):
                targets = item.targets if isinstance(item, (ast.Assign, ast.Delete)) else [item.target]
                for target in targets:
                    for leaf in ast.walk(target):
                        if isinstance(leaf, ast.Name) and leaf.id.startswith("test"):
                            found[leaf.id] = "unknown"
        return found

    definitions = {id(node) for node in classes.values() if node.name not in UNITTEST_NAMES}
    imports = {id(alias) for node in ast.walk(module) if isinstance(node, ast.Import)
               for alias in node.names if alias.name == "unittest" and alias.asname is None}
    imports |= {id(alias) for node in ast.walk(module)
                if isinstance(node, ast.ImportFrom) and node.module == "unittest" and not node.level
                for alias in node.names if alias.asname is None}
    rebinds = any((name in classes or name in UNITTEST_NAMES or name == "*") and id(node) not in definitions | imports
                  for name, node in python_bindings(module))

    def root(node):
        while isinstance(node, (ast.Attribute, ast.Subscript)):
            node = node.value
        return node.id if isinstance(node, ast.Name) else None

    changes = any(isinstance(target, (ast.Attribute, ast.Subscript)) and (
        root(target) in classes or root(target) in UNITTEST_NAMES or isinstance(node, ast.Delete))
        for node in ast.walk(module) if isinstance(node, (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Delete))
        for target in (node.targets if isinstance(node, (ast.Assign, ast.Delete)) else [node.target]))
    bases = {id(base) for node in classes.values() for base in node.bases}
    aliases = any(isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load) and node.id in classes
                  and id(node) not in bases for node in ast.walk(module))
    cases = [node for name, node in classes.items() if test_case(name)]
    harness = any(node.decorator_list or node.keywords or any(
        isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef))
        and (item.decorator_list or item.name in PYTHON_HARNESS) for item in node.body) for node in cases)
    skips = python_skips(source) or rebinds or changes or aliases or harness
    return {(name, method): skips or kind == "unknown"
            or kind == "async" and not test_case(name, {"IsolatedAsyncioTestCase", "unittest.IsolatedAsyncioTestCase"})
            for name in classes if test_case(name) for method, kind in methods(name).items()}


PYTHON_STARTUP = {"sitecustomize", "usercustomize"}


def python_shadows(directory):
    """Whether `directory` holds a module or package whose name a module of the
    standard library, or Python's start-up, uses: a file with a suffix of
    `importlib.machinery.all_suffixes()`, or `NAME/__init__.py`."""
    names = sys.stdlib_module_names | PYTHON_STARTUP
    suffixes = tuple(importlib.machinery.all_suffixes())
    try:
        entries = list(Path(directory).iterdir())
    except OSError:
        return False
    return any(entry.name.split(".")[0] in names and (
        entry.is_file() and entry.name.endswith(suffixes)
        or entry.is_dir() and (entry / "__init__.py").exists()) for entry in entries)
