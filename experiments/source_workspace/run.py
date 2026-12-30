#!/usr/bin/env python3
"""Observe checked LLVM contraction trees, native arenas and exact backend event spans."""
import argparse
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import platform
import sys
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def module(name,path):
    spec = importlib.util.spec_from_file_location(name,path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


TREE = ROOT/'experiments/contraction_trees'
sys.path.insert(0, str(TREE))
import cases as fixtures
tree = module('source_workspace_tree', TREE/'run.py')
measurement = module('source_workspace_llvm', ROOT/'experiments/llvm_measurement.py')
backend_verify = module('source_workspace_backend_verify',ROOT/'experiments/openblas_workspace/verify.py')
packing = module('source_workspace_packing',HERE/'packing.py')


def streaming_cases():
    # A low-inner-dimension product with a 128/256 MiB real/complex output.
    # Reuse the public tree source, coordinate oracle and matched C algorithm.
    return [dict(case=f"streaming-{'complex' if scalar else 'f64'}-p{pad}",
                 i=512,k=2,j=2,a=64,b=512,scalar=scalar,pad=pad)
            for scalar,pad in itertools.product((0,1),(0,1))]


class Runner(tree.Runner):
    """Bind stdin-only kernel commands to the case that actually ran them."""
    context = None

    def run(self,args,**kwargs):
        entry = super().run(args, **kwargs)
        entry['context'] = self.context
        if 'env' in kwargs:
            entry['kernel'] = kwargs['env'].get('VASTITAS_KERNEL')
        if kwargs.get('input') is not None:
            data = kwargs['input'].encode()
            entry['stdin'] = {'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}
        return entry


def compile_programs(runner, case, root, frontend, kernel, stock, cc):
    """Use the same successful and deliberately failing programs for both backends."""
    modules = []
    for name in ('normal', 'failure'):
        work = root/name
        package = work/'package'
        runner.context = dict(case=case['case'], program=name)
        fixtures.write_package(case, package, fail_first_expect=name == 'failure')
        wire = tree.capture_wire(runner, frontend, package)
        modules.append(measurement.checked_build(runner, work, package, frontend, kernel, stock, cc,
                                                  wire, tree.PROTOCOL, expect_failure=name == 'failure'))
    runner.context = dict(case=case['case'], program='combined')
    ir = measurement.instrument_tree_failure(*modules)
    return measurement.compile_ir(runner, root, ir)


def observe(runner, case, root, obj, backend, prefix, cc, with_packing, repetitions):
    work = root/backend
    work.mkdir()
    runner.context = dict(case=case['case'], backend=backend)
    diagnostic = backend == 'diagnostic'
    shutil.copyfile(ROOT/'experiments/openblas_workspace/observer.h', work/'observer.h')
    if with_packing:
        shutil.copyfile(ROOT/'experiments/openblas_packing/observer.h', work/'packing_observer.h')
    flags = [*tree.FLAGS, '-I', HERE, f'-DSOURCE_WORKSPACE_DIAGNOSTIC={int(diagnostic)}',
             f'-DSOURCE_WORKSPACE_PACKING={int(with_packing)}']
    exe = measurement.build_probe(runner, work, TREE, fixtures.c_header(case),
                                  prefix, cc, flags, [obj, ROOT/'experiments/llvm_bench.c', HERE/'bridge.c'])
    runner.run(['nm', '-g', exe], phase='linked_symbols')
    runner.run(['otool', '-L', exe] if platform.system() == 'Darwin' else ['ldd', exe],
               phase='linked_libraries')
    for impl, scope, reps in [('failure', 0, 1)] + list(itertools.product(('generated', 'c'), (0, 1), repetitions)):
        execution = runner.run([exe, impl, scope, reps, 1], phase='source_workspace')
        parsed = [json.loads(line) for line in execution['stdout'].splitlines()]
        if len(parsed) != 2 + diagnostic * (1 + with_packing) or (impl != 'failure' and execution['stderr']):
            raise ValueError('Missing or unexpected observation stream')
        row = dict(case=case['case'], backend=backend, implementation=impl, scope=scope, repetitions=reps,
                   costs=parsed[0], calls=parsed[1], workspace=parsed[2] if diagnostic else None)
        if with_packing:
            row['packing'] = parsed[3] if diagnostic else None
        yield row


def check_backend(record_path,stock,diagnostic):
    reader = backend_verify.Reader(record_path)
    record = reader.json('record.json')
    is_packing = record.get('kind') == 'diagnostic-openblas-packing'
    if is_packing:
        packing.require(record.get('schema') == 2, 'source packing needs actual footprint calibration')
        packing.backend.verify_reader(reader)
    else:
        backend_verify.verify_reader(reader)
    for name,prefix in (('stock',stock),('diagnostic',diagnostic)):
        if tree.sha(prefix/'lib/libopenblas.a') != record['builds'][name]['archive_sha256']:
            raise ValueError('Backend archive is not the calibrated '+name+' build')
        for header in ('cblas.h','openblas_config.h'):
            if (prefix/'include'/header).read_bytes() != reader.read('inputs/'+name+'/include/'+header):
                raise ValueError('Backend header changed: '+name+'/'+header)
    for relative in ('observer.c','observer.h','wrappers.c','patch.py'):
        path = 'experiments/openblas_workspace/'+relative
        if tree.sha(ROOT/path) != record['repository']['inputs'][path]['sha256']:
            raise ValueError('Backend observer must be calibrated from the current exact source: '+relative)
    if is_packing:
        for relative in ('observer.c','observer.h','patch.py','calibrate.c'):
            path = 'experiments/openblas_packing/'+relative
            if tree.sha(ROOT/path) != record['repository']['inputs'][path]['sha256']:
                raise ValueError('Packing backend must use the current exact sources: '+relative)
    return reader,record


def main():
    if not __debug__: raise ValueError('Run without -O: inherited validation uses assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prefix',required=True,type=Path,help='the paired unchanged stock backend')
    parser.add_argument('--diagnostic-prefix',required=True,type=Path)
    parser.add_argument('--backend-record',required=True,type=Path,help='completed workspace or schema-2 packing calibration directory or ZIP')
    parser.add_argument('--output',required=True,type=Path)
    parser.add_argument('--frontend',type=Path,default=ROOT/'target/lake/release/vastitas')
    parser.add_argument('--kernel',type=Path,default=ROOT/'lean-kernel/.lake/build/bin/vastitas-kernel')
    parser.add_argument('--cc',default='cc',help='one compiler executable')
    profile = parser.add_mutually_exclusive_group()
    profile.add_argument('--smoke',action='store_true',help='tiny real/complex with/without padding; default all 12 cases')
    profile.add_argument('--streaming',action='store_true',help='four large-output cases; separate 1/2-repetition cost profile, no timing claim')
    parser.add_argument('--one-case',action='store_true',help='explicit debugging coverage, never a full record')
    args = parser.parse_args()
    out,stock,diagnostic = args.output.resolve(),args.prefix.resolve(),args.diagnostic_prefix.resolve()
    if out.is_relative_to(ROOT): raise ValueError('output must be outside the checkout')
    out.mkdir(parents=True,exist_ok=False)
    cc = shutil.which(args.cc)
    if not cc: raise ValueError('Compiler executable not found')
    reader,calibration = check_backend(args.backend_record,stock,diagnostic)
    with_packing = calibration['kind'] == 'diagnostic-openblas-packing'
    # Preserve the full successful calibration as a nested record; no archived
    # code is executed. The prefixes remain external, pinned by their hashes.
    calibration_dir = out/'backend-calibration'
    for name in sorted(reader.names):
        path = calibration_dir/name
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(reader.read(name))
    env = {k:os.environ[k] for k in ('PATH','HOME','ELAN_HOME','TMPDIR','SDKROOT','DEVELOPER_DIR','LANG') if k in os.environ}
    env.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',GOTO_NUM_THREADS='1',LEAN_NUM_THREADS='1',LC_ALL='C')
    runner = Runner(out,env)
    head = runner.run(['git','rev-parse','HEAD'])['stdout'].strip()
    status = runner.run(['git','status','--porcelain'])['stdout']
    runner.run(['git','diff','--binary','HEAD'])
    runner.run([cc,'--version'])
    inputs = {}
    directories = [HERE, TREE, ROOT/'experiments/openblas_workspace', ROOT/'lean-kernel/native',
                   ROOT/'lean-kernel/numerical', ROOT/'cli/Runtime']
    if with_packing: directories.append(ROOT/'experiments/openblas_packing')
    for directory in directories:
        for path in sorted(directory.rglob('*')):
            if path.is_file() and not {'.lake','__pycache__','results'}.intersection(path.relative_to(directory).parts):
                relative = path.relative_to(ROOT).as_posix()
                target = out/'source'/relative
                target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(path,target)
                inputs[relative] = tree.sha(path)
    for relative in ('examples/packages/numerical/contraction-tree/src/profiles/mod.vast',
                     'experiments/native_cleanup.py', 'scripts/kernel_protocol.py', 'lean-kernel/VastitasKernel/Protocol.lean',
                     'experiments/numerical_arena.h', 'scripts/native_programs.py', 'scripts/emit_runtime.lean',
                     'cli/Runtime.lean', 'experiments/llvm_measurement.py', 'experiments/llvm_bench.c',
                     'lean-toolchain', 'lean-kernel/lean-toolchain'):
        path = ROOT/relative
        target = out/'source'/relative
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(path,target)
        inputs[relative] = tree.sha(path)
    frontend, kernel = args.frontend.resolve(), args.kernel.resolve()
    external = {str(path): tree.sha(path) for path in
                (frontend, kernel, stock/'lib/libopenblas.a', diagnostic/'lib/libopenblas.a')}
    cases = streaming_cases() if args.streaming else fixtures.cases(args.smoke)
    if args.one_case: cases = cases[:1]
    repetitions = (1,2) if args.streaming else (1,2,17)
    tree.dump(out/'cases.json',cases)
    rows,failures = [],[]
    prefixes = {'stock': stock, 'diagnostic': diagnostic}
    for case in cases:
        root = out/'programs'/case['case']
        obj = compile_programs(runner, case, root, frontend, kernel, stock, cc)
        for backend, prefix in prefixes.items():
            for row in observe(runner, case, root, obj, backend, prefix, cc, with_packing, repetitions):
                (failures if row['implementation'] == 'failure' else rows).append(row)
    runner.context = None
    tree.dump(out/'observations.json', dict(rows=rows, failures=failures))
    if with_packing:
        packing_binding = packing.calibrate(runner, out, cc, prefixes, calibration, rows+failures)
    tree.verify_inputs(inputs)
    tree.verify_inputs(external)
    if runner.run(['git','rev-parse','HEAD'])['stdout'].strip()!=head or runner.run(['git','status','--porcelain'])['stdout']!=status:
        raise ValueError('Repository revision/status changed during measurement')
    tree.dump(out/'commands.json', runner.commands)
    binaries = {}
    for case in cases:
        for name in ('normal/canonical-program', 'failure/canonical-program', 'stock/bench', 'diagnostic/bench',
                     'instrumented.o'):
            path = out/'programs'/case['case']/name
            binaries[path.relative_to(out).as_posix()] = {'sha256': tree.sha(path), 'bytes': path.stat().st_size}
    files = {p.relative_to(out).as_posix():{'sha256':tree.sha(p),'bytes':p.stat().st_size}
             for p in sorted(out.rglob('*')) if p.is_file() and not '.lake' in p.relative_to(out).parts
             and not 'openblas_include' in p.relative_to(out).parts
             and p.relative_to(out).as_posix() not in binaries}
    record = {'schema':5,'wire_epoch':tree.PROTOCOL,'kind':'source-workspace-costs','head':head,'status':status,
              'selection':('debug-streaming-one' if args.one_case else 'streaming') if args.streaming else
                          'debug-one' if args.one_case else 'smoke' if args.smoke else 'full',
              'host':{'platform':platform.platform(),'cc':cc},'environment':env,
              'tools':{'frontend':str(args.frontend.resolve()),'kernel':str(args.kernel.resolve())},
              'inputs':inputs,'external_inputs':external,'backend_record':'backend-calibration',
              'backend_archives':{name:calibration['builds'][name]['archive_sha256'] for name in ('stock','diagnostic')},
              'prefixes':{'stock':str(stock),'diagnostic':str(diagnostic)},
              'claims':{'operation_timings':False,'total_heap':False,'backend_packing_bytes':False,
                        'native_refinement':False,'controlled_host':False,'source_execution_observed':True},
              'files':files,'binaries':binaries}
    if with_packing:
        record['packing'] = packing_binding
    tree.dump(out/'record.json',record)
    verifier = module('source_workspace_verify',HERE/'verify.py')
    summary = verifier.verify(out)
    print(json.dumps(summary,indent=2))


if __name__ == '__main__': main()
