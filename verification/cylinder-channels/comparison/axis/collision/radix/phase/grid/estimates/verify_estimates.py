"""Check the supporting results or rebuild them from imported Lean objects."""
from pathlib import Path
import argparse
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify_grid import common, inputs

MODULES = {'PacketDisk': 7, 'Dyadic': 6, 'GridSeparation': 5, 'FieldTargetCheck': 3}


def verify():
    data = common.read(HERE / 'checks.json')
    assert set(data['modules']) == set(MODULES)
    assert data['demo'] == common.text_hash(HERE.parent / 'disk_demo.py')
    assert data['grid'] == common.text_hash(HERE.parent / 'evidence' / 'build.json')
    for name, count in MODULES.items():
        row = data['modules'][name]
        source = inputs.read(HERE / (name + '.lean'))
        assert row['source'] == inputs.sha(source)
        assert inputs.digest.fullmatch(row['object'])
        assert row['replay'] == 'KERNEL_REPLAY ' + name
        assert row['axiomAudit'] == f'AXIOM_ALLOWLIST_PASS {count}'
        assert inputs.check_reports(name, source, row['log']) == count
    print('ESTIMATE_RECORDS_PASS', len(MODULES), 'replays and', sum(MODULES.values()), 'reports')


def rebuild(lean, checker):
    prefix = Path(subprocess.check_output([lean, '--print-prefix'], text=True).strip()).resolve()
    exe = prefix / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([exe, '--version'], text=True)
    assert 'version 4.35.0,' in version and inputs.lean_commit in version
    paths = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    checker = checker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, *paths, str(prefix / 'lib/lean')]),
                   LEAN_NUM_THREADS='1')
        for name, count in MODULES.items():
            src = work / (name + '.lean')
            obj = work / (name + '.olean')
            source = inputs.read(HERE / src.name)
            src.write_text(source, encoding='utf8', newline='\n')
            cmd = [exe, '-j1', '--tstack=65536', '-DwarningAsError=true', '-DmaxHeartbeats=650000',
                   '-DautoImplicit=false', '-o', obj.name, src.name]
            log = subprocess.check_output(cmd, cwd=work, env=env, text=True, encoding='utf8')
            assert inputs.check_reports(name, source, log) == count
            env.update(ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj))
            out = subprocess.check_output([exe, '-j1', '--tstack=65536', checker], cwd=work, env=env,
                                          text=True, encoding='utf8')
            assert out.strip() == 'KERNEL_REPLAY ' + name
            print(out.strip(), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--rebuild', type=Path, metavar='ReplayOne.lean',
                        help='Build using LEAN_PATH and run the project module checker')
    args = parser.parse_args()
    verify()
    if args.rebuild:
        rebuild(args.lean, args.rebuild)
