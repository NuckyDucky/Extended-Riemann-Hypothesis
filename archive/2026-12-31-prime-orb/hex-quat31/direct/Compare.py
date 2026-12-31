"""Post-measurement comparison only. Does not produce or feed observations."""
import json,sys,hashlib,os
from pathlib import Path
from flint import arb,acb,ctx
if not __debug__ or not sys.dont_write_bytecode: raise RuntimeError('use python -B')
base=Path(os.getenv('SPIN31_RUN',Path(__file__).resolve().parent))
data=(base/'Measured.json').read_bytes()
frozen=hashlib.sha256(data).hexdigest()
measurements=json.loads(data)
prior=Path(__file__).resolve().parents[2]/'hex-final31'
assert hashlib.sha256((prior/'GridBalls.py').read_bytes()).hexdigest()=='6c94cffda8389c361f02ae250097ec857b74ca3bcefcf3efa4a2ec680aa2a42e'
sys.argv=[sys.argv[0],'810']
sys.path.insert(0,str(prior))
import GridBalls as G

def error(z,n):
    err=abs(acb(*map(arb,z))-G.roots[n])
    upper=err.abs_upper()
    assert upper>0 and err.is_finite()
    k=int((-upper.log()/arb(10).log()).lower().floor().unique_fmpz())
    assert upper<arb(10)**(-k)
    return dict(k=k,error=err.str(9))
out=[]
for batch in measurements:
    for row in batch['estimates']:
        n=row['n']
        trial=dict(N=batch['N'],n=n,k=row['scalar_winding'],complex=error(row['scalar'],n))
        for label in ('pi','e'):trial[label]=error(row[label]['u'],n)
        out.append(trial)
print(json.dumps(dict(measurement_sha256=frozen,integral_overlaps=sum(b['integral_overlaps'] for b in measurements),results=out),indent=2))
