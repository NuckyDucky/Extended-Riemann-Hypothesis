"""Replay the supplement without altering any saved output."""
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
INT = ['Axis', 'Strip', 'AltStrip', 'EllipseCheck']
BALL = ['StitchTest', 'DottiePair', 'RouteTest', 'PhaseTest', 'HighTie', 'FilterTest']


def replay(names):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for script in ROOT.glob('*.py'):
            shutil.copyfile(script, folder / script.name)
        if {'RouteTest', 'PhaseTest'}.intersection(names):
            names = ['DottiePair'] + [n for n in names if n != 'DottiePair']
        if {'FilterTest', 'PrimeWords'}.intersection(names):
            for name in ['coefficients', 'audit', 'Dip', 'Transport']:
                script = ROOT.parent / 'delta' / (name + '.py')
                shutil.copyfile(script, folder / script.name)

        def run(name, *args):
            print('Running', name, *args, flush=True)
            subprocess.run([sys.executable, '-B', name + '.py', *args],
                           cwd=folder, check=True, stdout=subprocess.DEVNULL)

        for name in names:
            if name in ('FilterTest', 'PrimeWords') and not (folder/'powers.csv').exists():
                run('coefficients')
                run('audit')
            run(name)
            if name == 'HighTie':
                run(name, '--verify')
            report = folder / (name + '.json')
            ref = ROOT / report.name
            if name == 'DottiePair':
                # Two downstream receipts hash the original CRLF representation.
                report.write_bytes(report.read_text(encoding='utf8').replace('\n', '\r\n').encode('utf8'))
            if json.loads(report.read_bytes()) != json.loads(ref.read_bytes()):
                raise ValueError('Receipt mismatch in ' + name)
            print('Verified', name, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names', nargs='*', help='default is all checks')
    args = parser.parse_args()
    names = args.names or INT + BALL + ['PrimeWords']
    if not set(names) <= set(INT + BALL + ['PrimeWords']):
        parser.error('Choose among ' + ', '.join(INT + BALL + ['PrimeWords']))
    replay(names)
