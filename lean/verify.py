"""Check the distributed files and optionally compile and replay the Lean modules."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = '4.34.0'
MATHLIB = '5ed2965256430c3649e86755f9576b54eca72435'
MODULES = (
    'Packing', 'Noise', 'Band', 'Common', 'Model', 'Payload', 'Charge', 'Selectors',
    'Rows', 'Design', 'Expansion', 'Groups', 'ShieldTail', 'Adaptive', 'Paid', 'Pivotal',
    'Early', 'GuardExpansion', 'Skipping', 'Separation', 'Family', 'Cutoff',
)
PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(test, reason):
    if not test:
        raise SystemExit(reason)


def digest(path):
    h = sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def manifest():
    files = set()
    for line in (HERE / 'SHA256SUMS').read_text('utf-8').splitlines():
        expected, filename = line.split('  ', 1)
        file = HERE / filename
        check(file.parent == HERE and file.name not in files, 'Malformed manifest.')
        check(file.is_file() and digest(file) == expected, 'Check failed for ' + filename)
        files.add(file.name)
    check({'README.md', 'verify.py', 'lakefile.toml', 'lean-toolchain', 'kernel.txt',
           'Apache-2.0.txt', 'nanoda.json', 'readback.txt', 'replay.py', 'proof.ndjson.xz'}
          | {name + '.lean' for name in MODULES} <= files, 'Incomplete manifest.')
    print(f'PASS  {len(files)} files match SHA256SUMS.')


def targets(module):
    source = (HERE / (module + '.lean')).read_text('utf-8')
    check(not re.search(r'\b(sorry|admit|axiom|native_decide)\b', source),
          'Unexpected token in ' + module)
    names = re.findall(r'^#print axioms ([\w.]+)$', source, re.M)
    return [name if '.' in name else 'Route' + module + '.' + name for name in names]


def audit(output, expected):
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    check(sorted(t for t, _ in reports) == sorted(expected), 'Unexpected axiom report names.')
    for theorem, names in reports:
        check(set(names.split(', ')) <= PERMITTED, 'Unexpected axiom in ' + theorem)


def portable():
    manifest()
    toolchain = (HERE / 'lean-toolchain').read_text('utf-8').strip()
    check(toolchain == 'leanprover/lean4:v' + LEAN, 'Unexpected toolchain.')
    check(f'rev = "{MATHLIB}"' in (HERE / 'lakefile.toml').read_text('utf-8'),
          'Unexpected Mathlib revision.')
    log = (HERE / 'kernel.txt').read_text('utf-8')
    check('version ' + LEAN + ',' in log and MATHLIB in log, 'Unexpected build record.')
    names = []
    for module in MODULES:
        filename = module + '.lean'
        check(digest(HERE / filename) + '  ' + filename in log, 'Source differs from build record.')
        check('replaying ' + module in log, 'Missing replay line for ' + module)
        names.extend(targets(module))
    check(len(names) == len(set(names)) == 74, 'Unexpected number of declarations.')
    audit(log, names)
    print('PASS  22 source hashes and 74 recorded axiom reports. No type checking in this step.')


def run(args, env):
    result = subprocess.run(args, cwd=HERE, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
    print(result.stdout, end='', flush=True)
    result.check_returncode()
    return result.stdout


def build(bin_dir, mathlib, exporter=None):
    env = os.environ.copy()
    if bin_dir:
        env['PATH'] = str(bin_dir.resolve()) + os.pathsep + env.get('PATH', '')
    tools = [shutil.which(s, path=env.get('PATH', '')) for s in ('lean', 'leanchecker')]
    check(all(tools), 'Both lean and leanchecker must be on PATH or in --bin.')
    lean, checker = tools
    if mathlib:
        lib = mathlib.resolve()
        deps = lib / '.lake' / 'packages'
        check(deps.is_dir(), 'Expected a Mathlib checkout with Lake packages.')
        dirs = [x / '.lake' / 'build' / 'lib' / 'lean' for x in [lib] + sorted(deps.iterdir())]
        check(dirs[0].is_dir(), 'Expected built Mathlib modules.')
        path = [str(p) for p in dirs if p.is_dir()]
        if (lib / '.git').exists() and shutil.which('git'):
            rev = subprocess.check_output(['git', '-C', lib, 'rev-parse', 'HEAD'], text=True)
            check(rev.strip() == MATHLIB, 'Different Mathlib revision.')
    else:
        check(env.get('LEAN_PATH'), 'Use lake env or provide --mathlib.')
        path = env['LEAN_PATH'].split(os.pathsep)
    version = run([lean, '--version'], env)
    check('version ' + LEAN + ',' in version, 'Expected Lean ' + LEAN)
    with tempfile.TemporaryDirectory(prefix='dnf-replay-') as temp:
        env['LEAN_PATH'] = os.pathsep.join([temp] + path)
        for module in MODULES:
            source = module + '.lean'
            print(digest(HERE / source) + '  ' + source, flush=True)
            output = run([lean, '-j4', '-DwarningAsError=true', '-o',
                          Path(temp) / (module + '.olean'), source], env)
            audit(output, targets(module))
            replay = run([checker, '-v', module], env)
            check('replaying ' + module in replay, 'Missing replay confirmation.')
        if exporter:
            names = [s for m in MODULES for s in targets(m)]
            target = HERE / 'rebuilt.ndjson'
            check(not target.exists(), 'Move the previous rebuilt.ndjson before exporting.')
            with target.open('xb') as out:
                subprocess.run([exporter.resolve(), *MODULES, '--', *names],
                               env=env, cwd=HERE, stdout=out, check=True)
            print('Exported the new dependency closure to rebuilt.ndjson.')
    print('PASS  22 fresh Lean builds and kernel replays.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='compile and replay all modules')
    parser.add_argument('--bin', type=Path, help='directory containing lean and leanchecker')
    parser.add_argument('--mathlib', type=Path, help='path to an existing built Mathlib checkout')
    parser.add_argument('--exporter', type=Path, help='optional path to lean4export')
    args = parser.parse_args()
    if (args.bin or args.mathlib or args.exporter) and not args.lean:
        parser.error('--bin, --mathlib and --exporter require --lean')
    portable()
    if args.lean:
        build(args.bin, args.mathlib, args.exporter)
