"""Guard the experiment protocol against unsupported kernel commands and stale loops."""
import ast
import importlib.util
import re
import unittest
from pathlib import Path
from unittest.mock import patch

import native_programs

ROOT = Path(__file__).resolve().parents[1]
MEASUREMENT = ROOT / 'experiments/llvm_measurement.py'
spec = importlib.util.spec_from_file_location('numerical_measurement', MEASUREMENT)
measurement = importlib.util.module_from_spec(spec)
spec.loader.exec_module(measurement)


def check_actions(source):
    kernel = (ROOT / 'lean-kernel/Main.lean').read_text()
    simple = set(re.findall(r'\["([a-z-]+)"\] =>', kernel))
    guard = re.search(r'unless (mode == .*?) do', kernel)[1]
    targeted = set(re.findall(r'mode == "([a-z-]+)"', guard))
    seen = set()
    for node in ast.walk(ast.parse(source)):
        if not isinstance(node, (ast.List, ast.Tuple)) or len(node.elts) < 2:
            continue
        command = ast.unparse(node.elts[0])
        if command not in ('kernel', 'args.kernel') and not command.endswith("vastitas-kernel'"):
            continue
        operation = ast.literal_eval(node.elts[1])
        if operation not in simple | targeted:
            raise ValueError(f'unsupported kernel action {operation}')
        if operation in simple and len(node.elts) != 2:
            raise ValueError(f'extra arguments for {operation}')
        if operation in targeted and len(node.elts) != 4 and not (
                len(node.elts) == 3 and isinstance(node.elts[2], ast.Starred)):
            raise ValueError(f'missing LLVM target for {operation}')
        seen.add(operation)
    return seen


def checked_replace(text, old, new):
    if old not in text:
        raise AssertionError(f'{old!r} does not occur')
    return text.replace(old, new, 1)


def example_ir():
    calls = [('allocate', i) for i in range(3)] + [('gemm', 0)] + [('drop', i) for i in (2, 1, 0)]
    failed = len(calls) + 1
    blocks = ''.join(f'''; block ()
b{i}:
  %status{i} = call i32 @vq_storage_{op}(ptr %arena, i64 {buffer})
  %done{i} = icmp eq i32 %status{i}, 0
  br i1 %done{i}, label %e{i}_{i + 1}, label %e{i}_{failed}
e{i}_{i + 1}:
  br label %b{i + 1}
e{i}_{failed}:
  br label %b{failed}
''' for i, (op, buffer) in enumerate(calls))
    return ('target triple = "\\61"\ntarget datalayout = "\\62"\n; flow -> Status\n' + measurement.ENTRY + blocks +
            measurement.result_blocks(len(calls)) + measurement.MAIN)


class NumericalLLVM(unittest.TestCase):
    def test_generated_arithmetic_requires_separate_multiply_and_add(self):
        with patch.object(native_programs, 'run') as dump:
            def inspect(code):
                dump.return_value.stdout = code
                native_programs.check_no_contraction('runtime.o')
            for code in ('fmul s1, s0, s1\nfadd s0, s0, s1', 'mulsd %xmm1,%xmm0\naddsd %xmm0,%xmm2'):
                inspect(code)
                for op in ('fmadd', 'fnmsub', 'fmla.2d', 'vfmadd132sd', 'vfnmsub213ps'):
                    with self.subTest(op=op), self.assertRaisesRegex(ValueError, 'contracted'):
                        inspect(code + '\n' + op + ' operands')
            for code in ('', 'fmul', 'vaddps'):
                with self.assertRaisesRegex(ValueError, 'no floating'):
                    inspect(code)

    def test_observers_see_the_flat_entries_but_not_the_close_of_the_arena(self):
        runtime = '''define i32 @vstorage_drop(ptr %p0, i32 %p1) {
entry:
  ret i32 0
}

define void @vstorage_close(ptr %p0) {
entry:
  %v0 = call i32 @vstorage_drop(ptr %p0, i32 0)
  ret void
}

define i32 @vq_storage_drop(ptr %p0, i64 %p1) {
entry:
  %v0 = call i32 @vstorage_drop(ptr %p0, i32 0)
  ret i32 %v0
}
'''
        hooks = [('vstorage_drop', 'storage_drop_impl')]
        observed = measurement.interpose(runtime, hooks)
        close, entry = observed.index('@vstorage_close('), observed.index('@vq_storage_drop(')
        self.assertIn('declare i32 @vstorage_drop(ptr, i32)\ndefine i32 @storage_drop_impl(ptr %p0, i32 %p1) {',
                      observed[:close])
        self.assertIn('call i32 @storage_drop_impl(', observed[close:entry])
        self.assertNotIn('@vstorage_drop(', observed[close:entry])
        self.assertIn('call i32 @vstorage_drop(', observed[entry:])
        with self.assertRaisesRegex(ValueError, 'missing generated definition of vstorage_new'):
            measurement.interpose(runtime, [('vstorage_new', 'storage_new_impl')])

    def test_runners_use_the_kernel_command_parser(self):
        seen = set()
        for name in (*measurement.PROFILES, 'runtime_shapes', 'source_workspace'):
            source = (ROOT / 'experiments' / name / 'run.py').read_text()
            self.assertNotIn('lean_source', source)
            seen.update(check_actions(source))
        seen.update(check_actions(MEASUREMENT.read_text()))
        seen.update(check_actions((ROOT / 'scripts/check_numerical_harness.py').read_text()))
        self.assertIn('check-entry', seen)
        self.assertIn('llvm-build', seen)

    def test_unknown_and_incomplete_commands_fail(self):
        for call in ('[kernel, "emit"]', '[args.kernel, "nonexistent"]', '[kernel, "llvm-build"]'):
            with self.subTest(call=call), self.assertRaises(ValueError):
                check_actions('runner.run(' + call + ')')

    def test_kernel_and_native_target_remain_bound_to_the_handoff(self):
        kernel = {"lean": "4.35.0", "sources": "abc0123456789def"}
        checked = {"ok": True, "version": 10, "kernel": kernel}
        ir = example_ir()
        artifact = {"kind": "program", "triple": "a", "layout": "b",
                    "verification_endpoint": "modeled-llvm-bytes", "ir": ir}
        built = dict(checked, llvm=artifact)
        self.assertEqual(measurement.checked_ir(checked, built, 10, ir.encode()), ir)
        for change in ({"ok": 1}, {"version": 10.0}, {"version": 9}, {"kernel": None},
                       {"kernel": {}}, {"kernel": dict(kernel, lean="other")},
                       {"kernel": dict(kernel, sources="0" * 16)}, {"lean_source": ""}):
            for first, second in ((dict(checked, **change), built), (checked, dict(built, **change))):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    measurement.checked_ir(first, second, 10, ir.encode())
        for field in artifact:
            with self.subTest(field=field), self.assertRaises(ValueError):
                measurement.checked_ir(checked, dict(built, llvm=dict(artifact, **{field: "x"})),
                                       10, ir.encode())

    def test_loop_preserves_body_releases_and_failure_edges(self):
        ir = example_ir()
        result = measurement.instrument(ir, 'public_gemm')
        body = ir.split(measurement.ENTRY)[1].split(measurement.MAIN)[0]
        self.assertIn('define internal i32 @body_once(ptr %arena) {\n' + body, result)
        for name, arguments in (('once', ''), ('reuse', ', i32 %scope, i64 %reps, i8 %checking')):
            self.assertIn(f'  %status = call i32 @body_{name}(ptr %arena{arguments})\n'
                          '  call void @vstorage_delete(ptr %arena)\n  ret i32 %status\n', result)
        self.assertEqual(result.count('call void @vstorage_delete(ptr %arena)'), 2)
        loop = result.split('repeat:\n')[1].split('verified:\n')[0]
        self.assertEqual(loop.count('call i32 @vq_storage_'), 1)
        self.assertIn('@vq_storage_gemm(', loop)
        self.assertIn('label %e3_8', loop)

    def test_operation_and_cleanup_drift_fail_closed(self):
        for old, new in (('_gemm(', '_pack3('), ('_drop(ptr %arena, i64 1', '_drop(ptr %arena, i64 2'),
                         ('label %e0_8', 'label %e0_1'), ('e3_8:\n  br label %b8', 'e3_8:\n  br label %b4'),
                         ('  ret i32 1\n', '  ret i32 0\n'), ('  call void @vstorage_delete(ptr %arena)\n', '')):
            with self.subTest(old=old), self.assertRaises(ValueError):
                measurement.instrument(checked_replace(example_ir(), old, new), 'public_gemm')

    def test_workflows_pass_lake_compiler_to_all_harnesses(self):
        for name in ('public-gemm-experiment', 'tensor-packing-experiment',
                     'contraction-tree-experiment', 'openblas-workspace'):
            workflow = (ROOT / '.github/workflows' / (name + '.yml')).read_text()
            self.assertLess(workflow.index('uses: ./.github/actions/setup-llvm'), workflow.index('run: lake build'))
            probe = workflow.index('run: python3 scripts/check_llvm_host.py')
            self.assertLess(workflow.index('run: lake build'), probe)
            harness = ('python3 experiments/source_workspace/run.py' if name == 'openblas-workspace'
                       else 'uses: ./.github/actions/run-numerical-experiment')
            self.assertLess(probe, workflow.index(harness))
            if name != 'openblas-workspace':
                self.assertIn("'scripts/check_llvm_host.py'", workflow)
                self.assertIn("'tests/fixtures/llvm-cli/**'", workflow)
                self.assertIn('uses: ./.github/actions/run-numerical-experiment', workflow)
                workflow = (ROOT / '.github/actions/run-numerical-experiment/action.yml').read_text()
            self.assertIn('--frontend target/lake/release/vastitas', workflow)


if __name__ == '__main__':
    unittest.main()
