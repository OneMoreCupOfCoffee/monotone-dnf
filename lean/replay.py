"""Check a compressed dependency export with Nanoda and run a rejection test."""
from argparse import ArgumentParser
from collections import Counter
import lzma
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from verify import HERE, MODULES, PERMITTED, check, portable, targets

NAMES = [s for module in MODULES for s in targets(module)]
CONTROL = 'RoutePacking.hit_bound'


def inspect(source):
    # Track the indexed Lean names needed for the declaration inventory.
    names, found, axioms = {0: ''}, Counter(), set()
    damaged = None
    with lzma.open(source, 'rb') as f:
        meta = json.loads(next(f))['meta']
        check(meta['lean']['version'] == '4.34.0', 'Unexpected Lean export version.')
        for i, raw in enumerate(f, 1):
            if not any(x in raw for x in (b'"in":', b'"thm":', b'"axiom":')):
                continue
            row = json.loads(raw)
            if 'in' in row and ('str' in row or 'num' in row):
                key = row.get('str', row.get('num'))
                part = key.get('str', key.get('i'))
                names[row['in']] = (names[key['pre']] + '.' + str(part)).lstrip('.')
            elif 'axiom' in row:
                axioms.add(names[row['axiom']['name']])
            elif 'thm' in row:
                name = names[row['thm']['name']]
                if name in NAMES:
                    found[name] += 1
                if name == CONTROL:
                    damaged = i
    check(axioms <= PERMITTED, f'Unexpected axiom inventory {axioms}.')
    check(found == Counter(NAMES), 'Missing or duplicate theorem in the export.')
    check(damaged is not None, 'No target for the negative control.')
    print('PASS  Export inventory contains all 26 targets. Axioms:', ', '.join(sorted(axioms)))
    return damaged


def replay(executable):
    portable()
    source = HERE / 'proof.ndjson.xz'
    index = inspect(source)
    cfg = json.loads((HERE / 'nanoda.json').read_text('utf-8'))
    check(set(cfg['permitted_axioms']) == PERMITTED and cfg['unpermitted_axiom_hard_error']
          and not cfg.get('unsafe_permit_all_axioms'), 'Unexpected axiom configuration.')
    check(cfg['pp_declars'] == NAMES, 'Readback targets differ.')
    check(cfg['pp_output_path'] == 'readback.txt' and cfg['export_file_path'] == 'proof.ndjson',
          'Unexpected replay paths.')
    tool = shutil.which(str(executable))
    check(tool is not None, 'Provide a path to nanoda_bin.')
    with tempfile.TemporaryDirectory(prefix='dnf-check-') as tmp:
        folder = Path(tmp)
        target = folder / 'proof.ndjson'
        readback = folder / 'readback.txt'
        (folder / 'nanoda.json').write_text(json.dumps(cfg), encoding='utf-8')
        readback.touch()
        with lzma.open(source, 'rb') as src, target.open('wb') as out:
            shutil.copyfileobj(src, out)
        command = [str(Path(tool).resolve()), 'nanoda.json']
        result = subprocess.run(command, cwd=folder, capture_output=True)
        check(result.returncode == 0 and b'no errors' in result.stdout + result.stderr,
              (result.stdout + result.stderr).decode('utf-8', 'replace')[:500])
        check(readback.read_text('utf-8') == (HERE / 'readback.txt').read_text('utf-8'),
              'Printed declarations differ from the recorded statements.')
        print('PASS  Nanoda replay and statement comparison.', flush=True)
        print((result.stdout + result.stderr).decode('utf-8', 'replace').strip())
        # Replace a proof by its proposition. The export format stays valid.
        with lzma.open(source, 'rb') as src, target.open('wb') as out:
            for i, raw in enumerate(src):
                if i == index:
                    row = json.loads(raw)
                    row['thm']['value'] = row['thm']['type']
                    raw = json.dumps(row, separators=(',', ':')).encode() + b'\n'
                out.write(raw)
        result = subprocess.run(command, cwd=folder, capture_output=True)
        message = result.stdout + result.stderr
        check(result.returncode != 0 and b'no errors' not in message,
              'The deliberately invalid proof escaped detection.')
        print(f'PASS  Nanoda rejected an altered proof of {CONTROL}.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('executable', nargs='?', default='nanoda_bin', help='Nanoda executable')
    replay(parser.parse_args().executable)
