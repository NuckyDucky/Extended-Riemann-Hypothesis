"""Verify the earlier comparison receipts and the saved Phase II evidence in the repository."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import zipfile

def check(directory, name, *args):
    print('Running', directory.name, name, flush=True)
    subprocess.run([sys.executable,'-B','-I','-X','utf8',name,*args],cwd=directory,check=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo',type=Path,help='The full repository containing the earlier scripts')
    opts=ap.parse_args()
    here=Path(__file__).resolve().parent
    repo=(opts.repo or here/'../../../..').resolve()
    papers=repo/'docs/preprints/2026-12-28'
    phase=repo/'verification/prime-orb-phase2'
    if not (papers/'CheckEnergy.py').is_file() or not (phase/'Check.py').is_file():
        ap.error('Run in the repository, or use --repo with its root directory.')
    if not __debug__:raise RuntimeError('Use Python without -O.')
    for tag in ('Replay','WidthReplay','EnergyReplay'):
        spec=json.loads((papers/(tag+'.json')).read_bytes())
        archives={}
        for slot in ('baseline','extras'):
            record=spec[slot]
            file=here/'comparisons'/(str(record['id'])+'.zip')
            if sha256(file.read_bytes()).hexdigest()!=record['sha256']:
                raise ValueError('Receipt digest: '+str(file))
            with zipfile.ZipFile(file) as z:
                if z.testzip() is not None or len(set(z.namelist()))!=len(z.namelist()):
                    raise ValueError('Invalid receipt: '+str(file))
            archives[slot]=str(file)
        name='Check'+(tag.removesuffix('Replay') or 'Replay')+'.py'
        check(papers,name,'--archive',archives['extras'],'--baseline-archive',archives['baseline'])
    check(phase,'Check.py')
    print('Matched all six hosted comparison archives and the saved Phase II evidence.')

if __name__=='__main__':
    main()
