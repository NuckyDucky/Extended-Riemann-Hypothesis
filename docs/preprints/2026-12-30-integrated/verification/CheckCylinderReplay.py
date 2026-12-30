"""Compare two Lean 4.37.0 cylinder records. With --repo, check the 48 module sources too."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import zipfile

here=Path(__file__).resolve().parent
runs={
    '52006279322':'d3657be67418ed6129956e06bfe32b4e9b1afdc70d11ce2e2c3fb40850b6f92a',
    '52671023835':'482f82109b763de1345bda9018c2edb6a24d482631cfcce94a76fc5d3ad24ad2'
}

def record(run):
    path=here/('cylinder-'+run+'.zip')
    assert sha256(path.read_bytes()).hexdigest()==runs[run]
    with zipfile.ZipFile(path)as z:
        assert len(set(z.namelist()))==len(z.namelist())==53 and z.testzip() is None
        logs={name:z.read(name)for name in z.namelist()if name.startswith('logs/')}
        r=json.loads(z.read('report.json'))
    assert len(logs)==52
    assert r['lean']=='leanprover/lean4:v4.37.0'
    assert r['mathlib']=='b19a33db3379b26e9dd8e640ee93c4f0548fca0a' and r['scope']=='grand-rh'
    assert r['counts']=={'passed':48} and r['replay']=={'modules':48,'declarations':1553}
    assert r['public_theorems']==778 and r['loaded_modules']==11355
    assert r['joint_import']['returncode']==0 and len(set(r['joint_import']['roots']))==44
    assert b'KERNEL_REPLAY 48 modules, 1553 declarations' in logs['logs/replay.log']
    assert len(r['modules'])==48
    for name,item in r['modules'].items():
        assert 'logs/'+name+'.log' in logs
        assert item['status']=='passed' and item['returncode']==0
        assert re.fullmatch('[0-9a-f]{64}',item['sha256'])
        assert item.pop('seconds')>=0
    return r,logs

def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path)
    repo=parser.parse_args().repo
    a,b=[record(run)for run in runs]
    assert a==b
    print('Cylinder records agree on all 52 logs and every report field except elapsed times.')
    print('48 modules, 1,553 replayed declarations and 44 jointly imported roots.')
    if repo is not None:
        repo=repo.resolve()
        result=a[0]
        plan=json.loads((repo/'verification/lean437/scopes/grand-rh.json').read_bytes())
        assert plan['roots']==result['joint_import']['roots']
        assert set(plan['sources'])==set(plan['roots'])
        for name,item in result['modules'].items():
            path=(repo/item['path']).resolve()
            assert path.is_relative_to(repo) and path.suffix=='.lean'
            if name in plan['sources']:assert plan['sources'][name]==item['path']
            data=path.read_bytes().replace(b'\r\n',b'\n')
            assert sha256(data).hexdigest()==item['sha256'],item['path']
        print('The 44 roots and all 48 module digests match the repository.')
if __name__=='__main__':main()
