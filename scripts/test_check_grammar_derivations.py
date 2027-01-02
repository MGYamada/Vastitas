"""Regressions for the derivation logic of scripts/check_grammar_derivations.py; no compiler needed."""
from pathlib import Path
import stat
import sys
import tempfile
import textwrap
import unittest

import book_grammar
import check_grammar_derivations as derivations
from check_grammar_derivations import Case, Node


GRAMMAR = book_grammar.load()


def expression(*parts):
    """An Expression node of an operator chain: operands and operators alternate, grouped to the right."""
    if len(parts) == 1:
        operand = parts[0]
        return operand if isinstance(operand, Node) else Node("Expression", [Node("PathExpression", [operand])])
    left, operator, *rest = parts
    return Node("Expression", [Node("OperatorExpression", [
        expression(left), Node("BinaryOperator", [operator]), expression(*rest)])])


class DerivationTests(unittest.TestCase):
    def test_the_derivation_is_fixed_by_the_seed(self):
        first = [case.program for case in derivations.derive_cases(GRAMMAR, 40, seed=3)[0]]
        second = [case.program for case in derivations.derive_cases(GRAMMAR, 40, seed=3)[0]]
        other = [case.program for case in derivations.derive_cases(GRAMMAR, 40, seed=4)[0]]
        self.assertEqual(first, second)
        self.assertNotEqual(first, other)

    def test_the_texts_parse_and_take_every_option_that_the_contexts_reach(self):
        cases, deriver = derivations.derive_cases(GRAMMAR)
        self.assertEqual(len(cases), derivations.COUNT)
        for case in cases:
            self.assertIsNone(GRAMMAR.parse(case.program), case.program)
        used, total = deriver.coverage(derivations.CONTEXTS)
        self.assertEqual(used, total)
        self.assertGreater(total, 700)
        reached = {node.name for case in cases for node in case.tree.nodes()}
        self.assertEqual({name for name in deriver.heights if name != "SourceFile"} - reached, set())
        # Goals come first and lie in manifest mode; the free texts take every context.
        goals = [case for case in cases if case.goal]
        self.assertTrue(goals and all(case.context.mode == "manifest" for case in goals))
        self.assertEqual({case.context for case in cases if not case.goal}, set(derivations.CONTEXTS))

    def test_free_texts_keep_the_depth_bound(self):
        toy = book_grammar.Grammar(book_grammar.read_productions(
            (book_grammar.ROOT / "docs" / book_grammar.GRAMMAR_CHAPTER).read_text().replace(
                "SourceFile -> Item* | EffectItem+", "SourceFile -> Item* | EffectItem+\nNest -> `(` Nest `)` | `(` `)` | Nest Nest")))
        deriver = derivations.Deriver(toy, seed=1, depth=4)

        def depth(node):
            return 1 + max((depth(child) for child in node.children if isinstance(child, Node)), default=0)

        self.assertTrue(all(depth(deriver.derive("Nest")) <= 5 for _ in range(200)))

    def test_a_goal_reaches_its_node_and_option(self):
        deriver = derivations.Deriver(GRAMMAR, seed=5)
        tree = deriver.derive("Item", goal=("node", "Fraction"))
        self.assertIn("Fraction", {node.name for node in tree.nodes()})
        key = next(key for key, (owner, _) in deriver.points.items() if owner == "PullbackMode")
        tree = deriver.derive("Item", goal=("point", key, 1))
        self.assertIn("recomputed", list(tree.leaves()))
        self.assertTrue(deriver.covered(("point", key, 1)))

    def test_except_and_token_classes_derive_their_tokens(self):
        deriver = derivations.Deriver(GRAMMAR, seed=2)
        endpoints = {" ".join(deriver.derive("Endpoint").leaves()) for _ in range(300)}
        self.assertNotIn("Base", endpoints)
        self.assertTrue(any(e.startswith("Base ( ") and "::" in e for e in endpoints))
        for name in ("INTEGER_LITERAL", "FLOAT_LITERAL"):
            for _ in range(50):
                token = deriver.token(name)
                self.assertTrue(GRAMMAR.matches(name, token), token)

    def test_render_gives_the_place_of_each_node(self):
        tree = Node("Statement", [Node("LetStatement", ["let", "a", "=", Node("Expression", ["1"]), ";"]),
                                  Node("Tail", ["b"])])
        text, places = derivations.render(tree)
        self.assertEqual(text, "let a = 1 ;\nb")
        self.assertEqual(places[id(tree.children[1])], (2, 1))
        self.assertEqual(places[id(tree.children[0].children[3])], (1, 9))
        for context in derivations.CONTEXTS:
            program = context.program(text)
            line, column = context.position(2, 1)
            self.assertTrue(program.splitlines()[line - 1][column - 1:].startswith("b"), context)
            line, column = context.position(1, 9)
            self.assertTrue(program.splitlines()[line - 1][column - 1:].startswith("1 ;"), context)


class RuleTests(unittest.TestCase):
    def names(self, tree, mode="manifest"):
        return [rule.name for rule, _, _ in derivations.applicable(tree, mode, GRAMMAR)]

    def test_chained_comparisons(self):
        self.assertEqual(self.names(expression("a", "<", "b", "+", "c", "<", "d")), ["chained comparison"])
        self.assertEqual(self.names(expression("a", "<", "b", "&&", "c", "<", "d")), [])
        grouped = Node("Expression", [Node("GroupedExpression", ["(", expression("a", "<", "b"), ")"])])
        self.assertEqual(self.names(expression(grouped, "==", "c")), [])
        unary = Node("Expression", [Node("OperatorExpression", [Node("UnaryOperator", ["!"]),
                                                                expression("a", "<", "b")])])
        self.assertEqual(self.names(expression(unary, "<", "c")), ["chained comparison"])

    def test_the_operands_before_the_second_comparison_come_first(self):
        tree = expression("a", "<", "b", "+", "c", "<", "d")
        ((_, place, _),) = derivations.applicable(tree, "manifest", GRAMMAR)
        self.assertEqual(list(place.leaves()), ["d"])

    def test_the_block_after_a_negative_key_comes_before_the_error(self):
        block = Node("BlockExpression", ["{", expression("a"), expression("b"), "}"])
        for sign, place in (([], "newmath"), (["-"], "b")):
            tree = Node("Expression", [Node("NewmathExpression", ["newmath", *sign, "X", block])])
            ((_, node, _),) = derivations.applicable(tree, "flat", GRAMMAR)
            self.assertEqual(next(iter(node.leaves())), place)
        self.assertEqual(self.names(tree), [])

    def test_newmath_and_float_blocks_do_not_nest(self):
        def form(name, *words):
            return lambda inner: Node("Expression", [Node(name, [*words, Node("BlockExpression", ["{", inner, "}"])])])

        newmath, floats = form("NewmathExpression", "newmath", "3"), form("FloatExpression", "float", "NativeFast")
        function = form("LambdaExpression", "fn", "(", ")", "->", "Int")
        leaf, name = expression("a"), "newmath and float blocks in each other"
        for tree, broken in ((newmath(floats(leaf)), True), (floats(newmath(leaf)), True), (floats(floats(leaf)), False),
                             (newmath(newmath(leaf)), False), (floats(function(newmath(leaf))), False)):
            self.assertEqual(self.names(tree), [name] if broken else [])

    def test_floating_point_forms_need_manifest_mode(self):
        block = Node("BlockExpression", ["{", expression("a"), "}"])
        for tree, name in (
                (Node("Expression", [Node("FloatExpression", ["float", "NativeFast", block])]),
                 "floating-point block in flat mode"),
                (Node("Expression", [Node("LiteralExpression", ["1.5"])]), "floating-point literal in flat mode"),
                (Node("Type", [Node("RepresentedType", ["F64", "<", "RR", ">"])]),
                 "represented scalar type in flat mode")):
            self.assertEqual(self.names(tree), [])
            self.assertEqual(self.names(tree, "flat"), [name])
        for word in ("1", "true"):
            self.assertEqual(self.names(Node("Expression", [Node("LiteralExpression", [word])]), "flat"), [])

    def test_a_realization_without_let_begins_with_no_other_statement(self):
        name = "realization that begins like another statement"
        for leaves, broken in ((["value", "::", "f"], True), (["contract", "::", "f"], True),
                               (["f", "::", "value"], False), (["let", "x", "=", "value", "::", "f"], False)):
            tree = Node("ResourceStatement", [Node("RealizationStatement", [*leaves, "(", ")"])])
            self.assertEqual(self.names(tree), [name] if broken else [])

    def test_no_call_takes_a_conditional_without_a_value(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def conditional(yes, no):
            return Node("IfExpression", ["if", expression("c"), yes, "else", no])

        unit = Node("Expression", [Node("LiteralExpression", ["(", ")"])])
        empty, value, statement = block(), block(expression("a")), block(Node("Statement", ["a", ";"]))
        for callee, broken in ((conditional(empty, empty), True), (conditional(block(unit), statement), True),
                               (conditional(empty, conditional(statement, empty)), True),
                               (conditional(empty, value), False), (conditional(value, empty), False),
                               (conditional(empty, conditional(empty, value)), False)):
            call = Node("CallExpression", [Node("Expression", [callee]), "(",
                                           Node("CallArguments", [expression("a"), ",", expression("b")]), ")"])
            self.assertEqual(self.names(Node("Expression", [call])),
                             ["arguments after a conditional without a value"] if broken else [])

    def test_only_a_comma_after_a_valueless_float_statement_forms_a_tuple(self):
        def call(result, *args):
            block = Node("BlockExpression", ["{", *result, "}"])
            callee = Node("Expression", [Node("FloatExpression", ["float", "NativeFast", block])])
            return Node("Expression", [Node("CallExpression", [callee, "(", Node("CallArguments", list(args)), ")"])])

        pair = [expression("x"), ",", expression("y")]
        invalid = call([], *pair)
        block = Node("BlockExpression", ["{", invalid, "}"])
        self.assertEqual(self.names(block), ["tuple after a floating-point statement"])
        self.assertEqual(self.names(call([], expression("x"))), [])
        self.assertEqual(self.names(call([expression("f")], *pair)), [])
        self.assertEqual(self.names(Node("Initializer", [invalid])), [])
        self.assertEqual(self.names(invalid, "flat"), ["floating-point block in flat mode"])

    def test_generic_alone_is_no_callee_of_a_bound_action(self):
        def binding(*path):
            action = Node("StdIOAction", [Node("Path", [Node("PathSegment", [part]) if part != "::" else part
                                                        for part in path]), "(", ")"])
            return Node("StdIOBinding", ["let", "x", "=", action, ";"])
        name = "generic alone as the callee of an action that a let binds"
        self.assertEqual(self.names(binding("generic")), [name])
        self.assertEqual(self.names(binding("generic", "::", "f")), [])
        self.assertEqual(self.names(binding("f")), [])
        self.assertEqual(self.names(binding("generic").children[3]), [])

    def test_a_result_in_a_loop_begins_with_no_exit(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def loop(*children):
            return Node("Expression", [Node("LoopExpression", ["loop", block(*children)])])

        name = "result in a loop that begins with break or continue"
        result = expression("continue", "+", "a")
        nested = Node("Expression", [block(expression("break"))])
        function = Node("Expression", [Node("LambdaExpression", ["fn", "(", ")", "->", "Int", block(result)])])
        for tree, broken in ((loop(result), True), (loop(nested), True), (loop(expression("a", "+", "continue")), False),
                             (Node("Expression", [block(result)]), False), (loop(function), False),
                             (Node("WhileStatement", ["while", nested, block()]), False)):
            self.assertEqual(self.names(tree), [name] if broken else [])

    def test_a_type_with_arguments_is_no_selector_without_them(self):
        name = "type name with arguments alone as a selector"
        for leaves, broken in ((["Pair"], True), (["Morphism"], True), (["Nat"], False), (["Any"], False),
                               (["Pointed", "::", "x"], False)):
            tree = Node("MethodParameter", ["a", ":", Node("Path", leaves)])
            self.assertEqual(self.names(tree), [name] if broken else [])

    def test_type_names_are_no_families(self):
        def indexed(*leaves):
            return Node("IndexedType", [*leaves[:2], Node("IndexedArguments", list(leaves[2:-1])), leaves[-1]])

        self.assertEqual(self.names(Node("IndexedType", ["Point", "<", ">"])),
                         ["type name as the family of an indexed type"])
        self.assertEqual(self.names(indexed("Point", "<", "X", ",", "Y", ">")), [])
        self.assertEqual(self.names(indexed("Pair", "<", "Bool", ">")), ["type name as the family of an indexed type"])
        self.assertEqual(self.names(indexed("Object", "<", "a", "::", "b", ",", "c", ">")), [])
        self.assertEqual(self.names(indexed("Object", "<", "a", ",", "b", ",", ">")),
                         ["type name as the family of an indexed type"])
        self.assertEqual(self.names(indexed("Shape", "<", "X", ">")), [])
        image = ("M", "::", "T", "<", "X", ">")
        self.assertEqual(self.names(indexed("Hom", "<", "C", ",", *image, ",", "M", "::", "T", "<", *image, ">", ">")), [])
        self.assertEqual(self.names(indexed("Hom", "<", *image, ",", "X", ",", "Y", ">")),
                         ["type name as the family of an indexed type"])

    def test_a_path_that_begins_with_a_type_name_in_flat_mode(self):
        tree = Node("Type", [Node("IndexedType", ["Nat", "::", Node("PathSegment", ["F"]), "<", ">"])])
        self.assertEqual(self.names(tree), [])
        self.assertEqual(self.names(tree, "flat"), ["path that begins with a type name in a type in flat mode",
                                                    "indexed type in flat mode"])
        other = Node("Type", [Node("IndexedType", ["x", "::", Node("PathSegment", ["F"]), "<", ">"])])
        self.assertEqual(self.names(other, "flat"), ["indexed type in flat mode"])

    def test_flat_mode_rules(self):
        path = Node("Path", [Node("PathSegment", ["a"]), "::", Node("PathSegment", ["generic"])])
        tree = Node("Item", ["pub", Node("VisibleItem", [Node("SubtypeDeclaration", ["subtype", "S", "<:", path, ";"])])])
        self.assertEqual(self.names(tree), [])
        self.assertEqual(self.names(tree, "flat"), [
            "pub in flat mode", "path in a selector, a parent or a subtype in flat mode",
            "generic as a path segment in flat mode"])
        used = Node("Item", [Node("VisibleItem", [Node("UseDeclaration", ["use", path, ";"])])])
        self.assertEqual(self.names(used, "flat"), ["item of manifest mode in flat mode",
                                                    "generic as a path segment in flat mode"])


    def test_stream_methods_need_a_callback_and_a_declared_receiver(self):
        shown = Node("Statement", [Node("ShowStatement", [
            "let", "x", "=", "log", ".", "show_or_exit", "(", expression("a"), ")", ";"])])
        printed = Node("Statement", [Node("PrintlnStatement", [
            "out", ".", "write_line_or_exit", "(", expression("a"), ")", ";"])])
        block = Node("BlockExpression", ["{", shown, printed, expression("x"), "}"])
        rejected = ["show_or_exit outside the top level of a callback",
                    "write_line_or_exit outside the statements of a callback"]
        for mode in ("flat", "manifest"):
            self.assertEqual(self.names(shown, mode), rejected[:1])
            self.assertEqual(self.names(printed, mode), rejected[1:])
            self.assertEqual(self.names(block, mode), rejected)
            nested = Node("BlockExpression", ["{", Node("Expression", [block]), "}"])
            for kind in ("StdIOAction", "StreamCallback"):
                self.assertEqual(self.names(Node(kind, [block]), mode), [])
                self.assertEqual(self.names(Node(kind, [nested]), mode), rejected)

    def test_write_line_in_the_loops_and_conditionals_of_a_callback(self):
        def statement(name, *children):
            return Node("Statement", [Node(name, list(children))])

        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def conditional():
            branches = Node("IfExpression", ["if", expression("a"), block(printed), "else", block(printed)])
            return Node("Expression", [Node("PrimaryExpression", [branches])])

        def callback(stmt):
            return Node("StreamCallback", ["fn", "write", block(stmt)])

        printed = statement("PrintlnStatement", "out", ".", "write_line_or_exit", "(", expression("a"), ")", ";")
        loop = statement("WhileStatement", "while", expression("a"), block(printed))
        misplaced = "write_line_or_exit outside the statements of a callback"
        for accepted in (loop, statement("IfStatement", "if", expression("a"), block(loop)),
                         statement("WhileStatement", "while", expression("a"), block(conditional())),
                         statement("LetStatement", "let", "x", "=", Node("LoopExpression", ["loop", block(printed)]), ";")):
            self.assertEqual(self.names(callback(accepted)), [])
        grouped = Node("Expression", [Node("GroupedExpression", ["(", conditional(), ")"])])
        for refused in (statement("WhileStatement", "while", expression("a"), block(grouped)),
                        statement("LetStatement", "let", "x", "=", conditional(), ";"),
                        statement("WhileStatement", "while", Node("Expression", [block(printed)]), block())):
            self.assertEqual(self.names(callback(refused)), [misplaced])
        self.assertEqual(self.names(Node("Item", [loop])), [misplaced])

    def test_exits_belong_to_the_statements_of_a_loop(self):
        def statement(name, *children):
            return Node("Statement", [Node(name, list(children))])

        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])
        leave = statement("BreakStatement", "break", ";")
        misplaced = "break or continue outside a loop"
        self.assertEqual(self.names(leave), [misplaced])
        # `break [` outside a loop is an item of a name, so the parser can refuse the brackets.
        brackets = Node("Expression", [Node("VectorExpression", ["[", "]"])])
        for value, codes in ((expression("a"), {"E_UNSUPPORTED"}), (brackets, derivations.PARSE_CODES)):
            found = derivations.applicable(statement("BreakStatement", "break", value, ";"), "manifest", GRAMMAR)
            self.assertEqual({frozenset(c) for rule, _, c in found if rule.name == misplaced}, {frozenset(codes)})
        self.assertEqual(self.names(statement("IfStatement", "if", expression("a"), block(leave))), [misplaced])
        self.assertEqual(self.names(statement("WhileStatement", "while", expression("a"), block(leave))), [])
        # A block inside an expression is no part of the loop around it.
        value = statement("LetStatement", "let", "x", "=", Node("Expression", [block(leave)]), ";")
        self.assertEqual(self.names(statement("WhileStatement", "while", expression("a"), block(value))), [misplaced])
        after = statement("WhileStatement", "while", expression("a"), block(leave, leave))
        self.assertEqual(self.names(after), ["statement that no path reaches"])
        opened = statement("UnpackStatement", "unpack", expression("a"), "as")
        self.assertEqual(self.names(statement("IfStatement", "if", expression("a"), block(opened))),
                         ["unpack in a loop body or an if statement"])
        self.assertEqual(self.names(opened), [])
        rules = {rule.name: rule for rule in derivations.RULES}
        self.assertTrue(rules[misplaced].optional and rules["statement that no path reaches"].optional)

    def test_a_match_belongs_to_the_checker_that_reads_its_function(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def match(subject, *patterns):
            arms = []
            for pattern in patterns:
                arms += [Node("MatchCase", [Node("Pattern", list(pattern)), "=>", expression("a")]), ","]
            return Node("Expression", [Node("MatchExpression", ["match", subject, "{", *arms, "}"])])

        def function(*body, binders=(), result=("Int",)):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                "fn", "f", *binders, "(", ")", "->", Node("Type", list(result)), block(*body)])])])])
        shared = ("match, ?, an option type, a result type, a vector, an integer type of a fixed width, an error type "
                  "or a string that the checker of macros and IO reads")
        plain = match(expression("b"), ["true"], ["false"])
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        option = Node("OptionType", ["Option", "<", "Nat", ">"])
        # The wrapper of an expression has no loop, and neither has a function without one.
        self.assertEqual(self.names(plain), [shared])
        self.assertEqual(self.names(function(plain)), [shared])
        self.assertEqual(self.names(function(expression("a"), result=(option,))), [shared])
        # A loop, a finite binder and an `Fn` type keep the function with the ordinary checker.
        self.assertEqual(self.names(function(loop, plain)), [])
        self.assertEqual(self.names(function(plain, binders=("<", "X", ":", "C", ">"))), [])
        fn = Node("Type", [Node("FunctionType", ["Fn", "<", "Int", ",", option, ">"])])
        self.assertEqual(self.names(fn), [])
        self.assertEqual(self.names(Node("Type", [option])), [shared])
        # `for` is a form of both grammars, and `self::loop` is a path.
        counted = Node("Statement", [Node("ForStatement", ["for", "i", "in", expression("a"), "..", expression("b"), block()])])
        self.assertEqual(self.names(function(counted, plain)), [shared])
        self.assertEqual(self.names(function(expression("self", "+", "c"), plain)), [shared])
        # Flat mode keeps a function with `pub` or a path from the ordinary grammar.
        path = Node("Statement", [Node("WhileStatement", ["while", Node("Expression", [
            Node("PathExpression", ["a", "::", "b"])]), block()])])
        self.assertEqual(self.names(function(path, plain)), [])
        self.assertEqual(self.names(function(path, plain), "flat"),
                         ["path in an expression or a method name in flat mode", shared])
        # Another item of a file with these forms belongs to the other grammar.
        self.assertEqual(self.names(Node("Item", [Node("VisibleItem", [Node("MethodDeclaration", [
            "fn", "f", "(", ")", "->", Node("Type", [option]), block(loop)])])])), [shared])
        rule = next(rule for rule in derivations.RULES if rule.name == shared)
        self.assertTrue(rule.optional and rule.replaces)
        ((_, _, codes),) = derivations.applicable(plain, "manifest", GRAMMAR)
        self.assertEqual(codes, derivations.PARSE_CODES)

    def test_a_vector_belongs_to_the_checker_that_reads_its_function(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def function(*body, result=("Int",)):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                "fn", "f", "(", ")", "->", Node("Type", list(result)), block(*body)])])])])
        shared = ("match, ?, an option type, a result type, a vector, an integer type of a fixed width, an error type "
                  "or a string that the checker of macros and IO reads")
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        vector = Node("VectorType", ["Vec", "<", "Int", ">"])
        forms = [Node("Expression", [Node("VectorExpression", ["[", expression("a"), ",", expression("b"), "]"])]),
                 Node("Expression", [Node("VectorExpression", ["[", "]"])]),
                 Node("Expression", [Node("ItemExpression", [expression("a"), "[", expression("b"), "]"])]),
                 Node("Expression", [Node("ItemExpression", [expression("a"), ".", "get", "(", expression("b"), ")"])]),
                 Node("Expression", [Node("LengthExpression", [expression("a"), ".", "len", "(", ")"])])]
        for form in forms:
            with self.subTest(form=" ".join(form.leaves())):
                # Without a loop the function is one of the other grammar, which has its own vectors.
                self.assertEqual(self.names(form), [shared])
                self.assertEqual(self.names(function(form)), [shared])
                self.assertEqual(self.names(function(loop, form)), [])
        self.assertEqual(self.names(function(expression("a"), result=(vector,))), [shared])
        self.assertEqual(self.names(function(loop, expression("a"), result=(vector,))), [])
        self.assertEqual(self.names(Node("Type", [vector])), [shared])
        # An option of a vector is one type of both grammars.
        option = Node("OptionType", ["Option", "<", vector, ">"])
        self.assertEqual(self.names(function(loop, expression("a"), result=(option,))), [])
        self.assertEqual(self.names(function(expression("a"), result=(option,))), [shared])

    def test_a_fixed_width_type_belongs_to_the_checker_that_reads_its_function(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def function(*body, result=("Int",)):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                "fn", "f", "(", ")", "->", Node("Type", list(result)), block(*body)])])])])
        shared = ("match, ?, an option type, a result type, a vector, an integer type of a fixed width, an error type "
                  "or a string that the checker of macros and IO reads")
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        for name in ("I64", "I32", "U8", "USize", "U64"):
            with self.subTest(name=name):
                fixed = Node("FixedWidthType", [name])
                # Without a loop the function is one of the other grammar, which has its own types of this name.
                self.assertEqual(self.names(function(expression("a"), result=(fixed,))), [shared])
                self.assertEqual(self.names(function(loop, expression("a"), result=(fixed,))), [])
                self.assertEqual(self.names(Node("Type", [fixed])), [shared])
                option = Node("OptionType", ["Option", "<", fixed, ">"])
                self.assertEqual(self.names(function(loop, expression("a"), result=(option,))), [])
                self.assertEqual(self.names(function(expression("a"), result=(option,))), [shared])

    def test_an_error_type_belongs_to_the_checker_that_reads_its_function(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def function(*body, result=("Int",)):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                "fn", "f", "(", ")", "->", Node("Type", list(result)), block(*body)])])])])
        shared = ("match, ?, an option type, a result type, a vector, an integer type of a fixed width, an error type "
                  "or a string that the checker of macros and IO reads")
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        for name in ("ErrorKind", "UTF8Error", "IOError"):
            with self.subTest(name=name):
                error = Node("ErrorType", [name])
                # Without a loop the function is one of the other grammar, which has its own types of this name.
                self.assertEqual(self.names(function(expression("a"), result=(error,))), [shared])
                self.assertEqual(self.names(function(loop, expression("a"), result=(error,))), [])
                self.assertEqual(self.names(Node("Type", [error])), [shared])
                part = Node("ResultType", ["Result", "<", Node("ResultPart", ["Int"]), ",",
                                           Node("ResultPart", [error]), ">"])
                self.assertEqual(self.names(function(loop, expression("a"), result=(part,))), [])
                self.assertEqual(self.names(function(expression("a"), result=(part,))), [shared])

    def test_a_string_belongs_to_the_checker_that_reads_its_function(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def function(*body, result=("Int",)):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                "fn", "f", "(", ")", "->", Node("Type", list(result)), block(*body)])])])])
        shared = ("match, ?, an option type, a result type, a vector, an integer type of a fixed width, an error type "
                  "or a string that the checker of macros and IO reads")
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        string = Node("StringType", ["String"])
        # Without a loop the function is one of the other grammar, which has its own string type.
        self.assertEqual(self.names(function(expression("a"), result=(string,))), [shared])
        self.assertEqual(self.names(function(loop, expression("a"), result=(string,))), [])
        self.assertEqual(self.names(Node("Type", [string])), [shared])
        option = Node("OptionType", ["Option", "<", string, ">"])
        self.assertEqual(self.names(function(loop, expression("a"), result=(option,))), [])
        self.assertEqual(self.names(function(expression("a"), result=(option,))), [shared])
        # A literal and each method are forms of both grammars.
        literal = Node("Expression", [Node("StringExpression", ['"a\\0b"'])])
        for form in (literal,
                     Node("Expression", [Node("StringExpression", [expression("s"), ".", "byte_len", "(", ")"])]),
                     Node("Expression", [Node("StringExpression", [expression("s"), ".", "scalar_len", "(", ")"])]),
                     Node("Expression", [Node("StringExpression", [expression("s"), ".", "is_boundary", "(",
                                                                   expression("i"), ")"])])):
            self.assertEqual(self.names(form), [shared])
            self.assertEqual(self.names(function(form)), [shared])
            self.assertEqual(self.names(function(loop, form)), [])

    def test_a_question_mark_belongs_to_the_checker_that_reads_its_function(self):
        def propagation(value):
            return Node("Expression", [Node("PropagationExpression", [value, "?"])])

        def function(*body):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                "fn", "f", "(", ")", "->", Node("Type", ["Int"]), Node("BlockExpression", ["{", *body, "}"])])])])])
        shared = ("match, ?, an option type, a result type, a vector, an integer type of a fixed width, an error type "
                  "or a string that the checker of macros and IO reads")
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), Node("BlockExpression", ["{", "}"])])])
        self.assertEqual(self.names(propagation(expression("r"))), [shared])
        self.assertEqual(self.names(function(propagation(expression("r")))), [shared])
        self.assertEqual(self.names(function(loop, propagation(expression("r")))), [])
        # The text `a < b? < c` has two comparisons, also where the tree puts the first one before the `?`.
        less = Node("BinaryOperator", ["<"])
        first = Node("Expression", [Node("OperatorExpression", [expression("a"), less, expression("b")])])
        for postfix in (propagation(first),
                        Node("Expression", [Node("ItemExpression", [first, "[", expression("i"), "]"])]),
                        Node("Expression", [Node("LengthExpression", [first, ".", "len", "(", ")"])]),
                        Node("Expression", [Node("StringExpression", [first, ".", "byte_len", "(", ")"])])):
            chain = Node("Expression", [Node("OperatorExpression", [postfix, less, expression("c")])])
            self.assertEqual(self.names(function(loop, chain)), ["chained comparison"])
            self.assertEqual(self.names(function(loop, postfix)), [])
        literal = Node("Expression", [Node("StringExpression", ['"a"'])])
        self.assertEqual(derivations.operator_chain(literal), [])

    def test_a_macro_call_belongs_to_the_checker_that_reads_its_function(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def function(*body, head=("fn", "f")):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                *head, "(", ")", "->", Node("Type", ["Int"]), block(*body)])])])])

        def call(*tokens, path=("m",)):
            return Node("Expression", [Node("MacroCallExpression", [
                Node("PathExpression", list(path)), "!", "(", *(Node("TokenTree", [token]) for token in tokens),
                ")"])])
        name = "macro call that the checker of macros and IO reads"
        rule = next(rule for rule in derivations.RULES if rule.name == name)
        self.assertTrue(rule.optional and rule.replaces)
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        # With a loop the function is one of the ordinary grammar, which reads the call.
        self.assertEqual(self.names(function(loop, call("a"))), [])
        self.assertEqual(self.names(function(call("a"))), [name])
        self.assertEqual(self.names(call("a")), [name])
        # A word of a loop between the parentheses of a call is no loop of the function.
        self.assertEqual(self.names(function(call("while"))), [name])
        self.assertEqual(self.names(function(call("loop", "a"))), [name])
        self.assertEqual(self.names(function(loop, call("while"))), [])
        # A finite binder and a type `Fn<…>` are forms of the ordinary grammar alone too.
        self.assertEqual(self.names(function(call("a"), head=("fn", "f", "<", "n", ":", "N", ">"))), [])
        lambda_value = Node("Expression", [Node("LambdaExpression", [
            "fn", "(", "g", ":", Node("Type", ["Fn", "<", "Int", ",", "Int", ">"]), ")", "->", "Int", block()])])
        self.assertEqual(self.names(function(Node("Statement", [Node("LetStatement", ["let", "h", "=", lambda_value, ";"])]),
                                             call("a"))), [])
        # Flat mode keeps a function with `pub` or with a path from the ordinary checker.
        self.assertIn(name, self.names(function(loop, call("a", path=("a", "::", "m"))), "flat"))
        self.assertEqual(self.names(function(loop, call("a", path=("a", "::", "m")))), [])
        self.assertEqual(self.names(function(loop, call("a")), "flat"), [])
        # A call of the grammar of macros and IO is no form of this rule.
        effect = Node("EffectItem", [Node("EffectFunction", ["fn", "f", "(", ")", "->", "Int", "{", Node("MacroCall", [
            Node("Path", ["m"]), "!", "(", ")"]), "}"])])
        self.assertEqual(self.names(effect), [])
        self.assertEqual(list(derivations.outside_macro_calls(function(loop, call("while", "b")))),
                         ["fn", "f", "(", ")", "->", "Int", "{", "while", "a", "{", "}", "m", "!", "}"])

    def test_a_library_type_before_a_path_separator_selects_the_other_grammar(self):
        def expression(*tokens):
            return Node("Expression", list(tokens))
        name = "type of a library with macros or IO before ::"
        rule = next(rule for rule in derivations.RULES if rule.name == name)
        self.assertTrue(rule.optional and rule.replaces)
        self.assertEqual(self.names(expression("SeekFrom", "::", "a")), [name])
        self.assertEqual(self.names(expression("a", "+", "File", "::", "b")), [name])
        # A later segment of a path selects it too.
        self.assertEqual(self.names(expression("a", "::", "SeekFrom", "::", "b")), [name])
        # The name alone, the name as the last segment and another name select nothing.
        self.assertEqual(self.names(expression("SeekFrom", "+", "a")), [])
        self.assertEqual(self.names(expression("a", "::", "SeekFrom")), [])
        self.assertEqual(self.names(expression("Foo", "::", "a")), [])

    def test_a_library_module_after_a_path_separator_selects_the_other_grammar(self):
        def expression(*tokens):
            return Node("Expression", list(tokens))
        name = "module of a library with macros or IO after ::"
        rule = next(rule for rule in derivations.RULES if rule.name == name)
        self.assertTrue(rule.optional and rule.replaces)
        self.assertEqual(self.names(expression("a", "::", "io", "(", "b", ")")), [name])
        self.assertEqual(self.names(expression("a", "+", "b", "::", "fs", "::", "c")), [name])
        # The name alone, the name as the first segment and another name select nothing.
        self.assertEqual(self.names(expression("io", "+", "a")), [])
        self.assertEqual(self.names(expression("io", "::", "a")), [])
        self.assertEqual(self.names(expression("a", "::", "b")), [])

    def test_a_result_type_belongs_to_the_checker_that_reads_its_function(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])
        def expression(*tokens):
            return Node("Expression", list(tokens))
        def function(*body, result=("Int",)):
            return Node("Item", [Node("VisibleItem", [Node("Function", [Node("OrdinaryFunction", [
                "fn", "f", "(", ")", "->", Node("Type", list(result)), block(*body)])])])])
        shared = ("match, ?, an option type, a result type, a vector, an integer type of a fixed width, an error type "
                  "or a string that the checker of macros and IO reads")
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        part = Node("ResultPart", ["Int"])
        result = Node("ResultType", ["Result", "<", part, ",", Node("ResultPart", ["Nat"]), ">"])
        # Without a loop the function is one of the other grammar, which has its own result type.
        self.assertEqual(self.names(function(expression("a"), result=(result,))), [shared])
        self.assertEqual(self.names(function(loop, expression("a"), result=(result,))), [])
        self.assertEqual(self.names(Node("Type", [result])), [shared])
        self.assertIn("ResultType", derivations.SHARED_FORMS)

    def test_one_expression_in_brackets_after_a_conditional_reads_an_item(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def vector(*items):
            return Node("Expression", [Node("VectorExpression", ["[", *items, "]"])])

        def conditional(*rest):
            return Node("Statement", [Node("IfStatement", ["if", expression("a"), block(), *rest])])
        item = "one expression in brackets after a conditional"

        def names(tree):
            # Each text has a statement or a result after an `if`, which another rule names.
            return [name for name in self.names(tree) if name != "statement that no path reaches"]
        loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
        whole = conditional("else", block())
        chain = conditional("else", Node("IfStatement", ["if", expression("b"), block(), "else", block()]))
        one = vector(expression("k"))
        self.assertEqual(names(block(loop, whole, one)), [item])
        self.assertEqual(names(block(loop, chain, one)), [item])
        # An index and an operator after the brackets keep the first reading.
        read = Node("Expression", [Node("ItemExpression", [one, "[", expression("b"), "]"])])
        self.assertEqual(names(block(loop, whole, read)), [item])
        # A comma or no expression makes a vector, and so does another statement before the brackets.
        self.assertEqual(names(block(loop, whole, vector(expression("k"), ","))), [])
        self.assertEqual(names(block(loop, whole, vector(expression("k"), ",", expression("m")))), [])
        self.assertEqual(names(block(loop, whole, vector())), [])
        self.assertEqual(names(block(whole, loop, one)), [])
        # Without `else` at the end of the chain the `if` is a statement.
        self.assertEqual(names(block(loop, conditional(), one)), [])
        half = conditional("else", Node("IfStatement", ["if", expression("b"), block()]))
        self.assertEqual(names(block(loop, half, one)), [])
        # A floating-point block at the beginning of a statement follows the rule of the `if` with `else`.
        floating = Node("Statement", [Node("FloatExpression", ["float", "NativeFast", block()])])
        self.assertEqual(names(block(loop, floating, one)), [item])
        self.assertEqual(names(block(loop, floating, vector(expression("k"), ","))), [])
        self.assertEqual(names(block(loop, floating, vector())), [])
        rule = next(rule for rule in derivations.RULES if rule.name == item)
        self.assertTrue(rule.optional and not rule.replaces)
        found = derivations.applicable(block(loop, whole, one), "manifest", GRAMMAR)
        self.assertEqual([codes for rule, _, codes in found if rule.name == item], [derivations.PARSE_CODES])

    def test_a_match_begins_with_a_name_or_a_number_and_some_takes_a_pattern(self):
        def block(*children):
            return Node("BlockExpression", ["{", *children, "}"])

        def match(subject, *patterns):
            arms = []
            for pattern in patterns:
                arms += [Node("MatchCase", [Node("Pattern", list(pattern)), "=>", expression("a")]), ","]
            loop = Node("Statement", [Node("WhileStatement", ["while", expression("a"), block()])])
            return block(loop, Node("Expression", [Node("MatchExpression", ["match", subject, "{", *arms, "}"])]))
        subject = "match subject that begins with another token"
        grouped = Node("Expression", [Node("GroupedExpression", ["(", expression("b"), ")"])])
        negated = Node("Expression", [Node("OperatorExpression", [Node("UnaryOperator", ["!"]), expression("b")])])
        self.assertEqual(self.names(match(expression("b"), ["true"], ["false"])), [])
        self.assertEqual(self.names(match(expression("41"), ["x"])), [])
        self.assertEqual(self.names(match(expression("_b"), ["x"])), [])
        self.assertEqual(self.names(match(grouped, ["x"])), [subject])
        self.assertEqual(self.names(match(negated, ["x"])), [subject])
        self.assertEqual(self.names(match(expression("as"), ["x"])), [subject])
        nested = ["Some", "(", Node("Pattern", ["Some"]), ")"]
        bare = "Some, Ok or Err without a pattern"
        self.assertEqual(self.names(match(expression("b"), ["Some"], ["None"])), [bare])
        self.assertEqual(self.names(match(expression("b"), nested, ["None"])), [bare])
        self.assertEqual(self.names(match(expression("b"), ["Ok"], ["x"])), [bare])
        self.assertEqual(self.names(match(expression("b"), ["Err"], ["x"])), [bare])
        self.assertEqual(self.names(match(expression("b"), ["Ok", "(", Node("Pattern", ["Err"]), ")"], ["x"])), [bare])
        self.assertEqual(self.names(match(expression("b"), ["Ok", "(", Node("Pattern", ["x"]), ")"],
                                          ["Err", "(", Node("Pattern", ["y"]), ")"])), [])
        self.assertEqual(self.names(match(expression("b"), ["Some", "(", Node("Pattern", ["x"]), ")"], ["None"])), [])
        # A pattern of an IO error names the type before `::`, as a constructor of the other grammar does.
        qualifier = "type of a library with macros or IO before ::"
        self.assertEqual(self.names(match(expression("b"), ["IOError", "::", "x"], ["y"])), [qualifier])
        self.assertEqual(self.names(match(expression("b"), ["IOError", "::", "x", "(", Node("Pattern", ["z"]), ")"],
                                          ["y"])), [qualifier])
        self.assertEqual(self.names(match(expression("b"), ["Err", "(", Node("Pattern", ["IOError", "::", "x"]), ")"],
                                          ["y"])), [qualifier])
        def call(callee, argument):
            return Node("Expression", [Node("CallExpression", [
                callee, "(", Node("CallArguments", [argument]), ")"])])
        self.assertEqual(self.names(call(expression("Some"), expression("a"))), ["payload of Some"])
        self.assertEqual(self.names(call(expression("f"), expression("Some"))), [])
        self.assertEqual(self.names(call(expression("Some", "+", "b"), expression("a"))), [])


class VerdictTests(unittest.TestCase):
    RULE = derivations.RULES[0]

    def case(self, broken=()):
        context = derivations.CONTEXTS[3]
        return Case(0, context, Node("Statement"), "", "",
                    [(rule, place, frozenset({rule.code})) for rule, place in broken])

    def test_a_derived_text_gives_no_parse_code(self):
        self.assertIsNone(derivations.verdict(self.case(), [((2, 5), "E_NAME")]))
        self.assertIsNone(derivations.verdict(self.case(), []))
        self.assertEqual(derivations.verdict(self.case(), [((2, 5), "E_TYPE"), ((3, 1), "E_UNSUPPORTED")]),
                         "the compiler gives E_UNSUPPORTED")

    def test_a_text_that_breaks_a_rule_gives_its_code(self):
        broken = [(self.RULE, (2, 9))]
        self.assertIsNone(derivations.verdict(self.case(broken), [((2, 11), "E_PARSE")]))
        # An error of another class at or before the place stops the frontend there.
        self.assertIsNone(derivations.verdict(self.case(broken), [((2, 9), "E_RESERVED")]))
        self.assertIsNone(derivations.verdict(self.case(broken), [((1, 4), "E_LIMIT")]))
        self.assertIsNone(derivations.verdict(self.case(broken), [((2, 1), "E_TYPE"), ((3, 1), "E_NAME")]))
        for found in ([((3, 1), "E_RESERVED")], [((2, 10), "E_TYPE")], [(None, "E_PROTOCOL")], []):
            self.assertIn("the text breaks the rules (chained comparison) at 2:9",
                          derivations.verdict(self.case(broken), found), found)
        self.assertEqual(derivations.verdict(self.case(broken), [((1, 1), "E_UNSUPPORTED")]),
                         "the compiler gives E_UNSUPPORTED")

    def test_an_optional_rule_allows_its_code_without_requiring_it(self):
        # No rule of the Reference is optional since #533 round 2; one made here.
        optional = derivations.Rule("optional", "a place", "E_UNSUPPORTED", lambda tree, mode, grammar: (),
                                    optional=True)
        broken = [(optional, (2, 9))]
        self.assertIsNone(derivations.verdict(self.case(broken), []))
        self.assertIsNone(derivations.verdict(self.case(broken), [((2, 9), "E_UNSUPPORTED")]))
        self.assertEqual(derivations.verdict(self.case(broken), [((2, 9), "E_PARSE")]),
                         "the compiler gives E_PARSE")

    def test_a_rule_that_replaces_the_others_requires_no_diagnostic_of_theirs(self):
        replacing = derivations.Rule("replacing", "a place", "E_PARSE", lambda tree, mode, grammar: (),
                                     optional=True, replaces=True)
        broken = [(self.RULE, (2, 9)), (replacing, (2, 1))]
        for found in ([], [((3, 1), "E_NAME")], [((2, 30), "E_TYPE")], [((4, 2), "E_PARSE")]):
            self.assertIsNone(derivations.verdict(self.case(broken), found), found)
        self.assertEqual(derivations.verdict(self.case(broken), [((2, 9), "E_UNSUPPORTED")]),
                         "the compiler gives E_UNSUPPORTED")
        # Without that rule the first rule requires its code.
        self.assertIsNotNone(derivations.verdict(self.case(broken[:1]), [((3, 1), "E_NAME")]))

    def test_a_break_may_give_the_codes_of_the_rules_of_its_type(self):
        def pair(*arguments):
            leaves = ["Pair", "<", *arguments, ">"]
            tree = Node("Type", [Node("IndexedType", [*leaves[:2], Node("IndexedArguments", leaves[2:-1]), ">"])])
            return [(rule.name, codes) for rule, _, codes in derivations.applicable(tree, "manifest", GRAMMAR)]

        self.assertEqual(pair("a"), [("type name as the family of an indexed type", {"E_PARSE", "E_TYPE"})])
        context = derivations.CONTEXTS[6]
        family = next(rule for rule in derivations.RULES if rule.name == "type name as the family of an indexed type")
        broken = [(family, (1, 17), frozenset({"E_PARSE", "E_TYPE"}))]
        case = Case(0, context, Node("Type"), "", "", broken)
        self.assertIsNone(derivations.verdict(case, [((1, 22), "E_TYPE")]))
        self.assertIsNone(derivations.verdict(case, [((1, 22), "E_PARSE")]))
        self.assertIsNotNone(derivations.verdict(case, [((1, 22), "E_NAME")]))

    def test_diagnostics_are_read_with_their_places(self):
        stderr = textwrap.dedent("""
            src/main.vast:3:7: E_PARSE: expected `)`
            src/main.vast:3:1: note: here
            main.vast:4:2: E_TYPE: expected Int
            Vastitas.toml:1:1: E_PROTOCOL: Fn signatures contain only scalars
            E_USAGE: unknown option
            """)
        self.assertEqual(derivations.diagnostics(stderr), [
            ((3, 7), "E_PARSE"), ((4, 2), "E_TYPE"), (None, "E_PROTOCOL"), (None, "E_USAGE")])


class RunTests(unittest.TestCase):
    def test_the_compiler_runs_on_each_mode(self):
        with tempfile.TemporaryDirectory() as directory:
            compiler = Path(directory) / "fake-vastitas"
            compiler.write_text(textwrap.dedent(f"""\
                #!{sys.executable}
                import pathlib, sys
                target = pathlib.Path(sys.argv[-1])
                sys.stderr.write(f"{{target}}:1:1: E_NAME: {{' '.join(sys.argv[1:-1])}} "
                                 f"{{sorted(p.name for p in target.parent.iterdir())}}\\n")
                """))
            compiler.chmod(compiler.stat().st_mode | stat.S_IXUSR)
            work = Path(directory) / "work"
            work.mkdir()
            flat = Case(1, derivations.CONTEXTS[1], Node("Item"), "", "fn f() -> Int { 0 }\n", [])
            manifest = Case(2, derivations.CONTEXTS[0], Node("Item"), "", "fn f() -> Int { 0 }\n", [])
            self.assertEqual(derivations.run(str(compiler), flat, work),
                             (0, "main.vast:1:1: E_NAME: check ['main.vast']\n"))
            self.assertEqual(derivations.run(str(compiler), manifest, work),
                             (0, "Vastitas.toml:1:1: E_NAME: check --manifest-path ['Vastitas.toml', 'src']\n"))
            self.assertEqual((work / "case-2/src/main.vast").read_text(), "fn f() -> Int { 0 }\n")

    def test_a_crash_or_a_rejection_without_a_diagnostic_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            compiler = Path(directory) / "crashing-vastitas"
            compiler.write_text(textwrap.dedent(f"""\
                #!{sys.executable}
                import sys
                sys.stderr.write("thread 'main' panicked at src/driver.rs:1:1\\n")
                sys.exit(101)
                """))
            compiler.chmod(compiler.stat().st_mode | stat.S_IXUSR)
            work = Path(directory) / "work"
            work.mkdir()
            case = Case(1, derivations.CONTEXTS[1], Node("Item"), "", "fn f() -> Int { 0 }\n", [])
            status, stderr = derivations.run(str(compiler), case, work)
            self.assertEqual(status, 101)
            found = derivations.diagnostics(stderr)
            self.assertEqual(found, [])
            self.assertIsNone(derivations.verdict(case, found))
            self.assertIn("status 101", derivations.exit_problem(status, found))

    def test_the_exit_status_must_agree_with_the_diagnostics(self):
        found = [((1, 1), "E_NAME")]
        self.assertIsNone(derivations.exit_problem(0, []))
        self.assertIsNone(derivations.exit_problem(1, found))
        self.assertIn("no diagnostic", derivations.exit_problem(1, []))
        self.assertIn("signal 9", derivations.exit_problem(-9, []))
        self.assertIn("time-out", derivations.exit_problem(None, []))
        self.assertIn("status 2", derivations.exit_problem(2, found))


if __name__ == "__main__":
    unittest.main()
