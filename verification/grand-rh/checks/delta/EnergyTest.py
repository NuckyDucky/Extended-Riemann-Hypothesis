"""Finite diagnostics for the prefix-square identity. The threshold uses
short split Mellin integrals, independent of the large prime table.
Run with Python, NumPy and mpmath. These are floating point checks only.
"""
import csv,math,json,hashlib
from pathlib import Path
import mpmath as mp
import CompareShort as pilot
ROOT=Path(__file__).resolve().parent

def cutoff(step):
    mp.mp.dps=65
    d,c=pilot.grids(step)
    def value(f,sg):
        den=num=0
        for j,w in enumerate(f):
            x=mp.mpf(j)/step
            z=mp.exp(x)
            w=w if j else w/2
            den+=w*(z+sg/z)
            num+=x*w*(z-sg/z)
        return num/den
    delta=value(d,1);cube=value(c,-1)
    return [delta, cube, 2*mp.sqrt(3/mp.pi)*(delta+cube-1)]

def density(N,y):
    u=min(y-N/2,1.5*N-y)
    if u<0:return 0.
    return math.fsum((-1)**j*math.comb(N,j)*(u-j)**(N-1)
                     for j in range(math.floor(u)+1))/math.factorial(N-1)

def run():
    first=cutoff(48);last=cutoff(72)
    digits=[mp.nstr(x,28) for x in last]
    change=max(abs(x-y) for x,y in zip(first,last))
    print('delta,cube,constant',digits,'change',mp.nstr(change,6))
    assert change<mp.mpf('1e-14')
    path=ROOT/'primes.csv'
    with path.open() as fp:
        rows=csv.reader(fp);next(rows)
        primes=[tuple(map(int,line))[:2] for line in rows]
    values=[]
    for N in range(2,10):
        assert math.exp(1.5*N)<2**20
        old=1;prefix=0;energy=0;check=0;count=0
        for p,t in primes:
            u=math.log(p)
            if u<N/2:continue
            if u>1.5*N:break
            count+=1
            a=t*(t*t-p**11)/p**16*u*density(N,u)
            energy+=(1/old**2-1/p**2)*prefix**2
            check+=(2*prefix+a)*a/p**2
            old=p;prefix+=a
        tail=prefix**2/old**2
        energy+=tail
        assert abs(energy-check)<1e-10
        values.append(dict(N=N,primeCount=count,last=old,energy=energy,
          tail=tail,scaled=math.sqrt(N)*energy,check=check))
    output=dict(data=values,logDerivatives=digits[:2],referenceConstant=digits[2],
      maxMeshChange=mp.nstr(change,5),inputSHA256=hashlib.sha256(path.read_bytes()).hexdigest(),
      scope='Diagnostic only. Equality with the asymptotic reference requires joint RH and simple zeros of the product.')
    print(values[-1])
    (ROOT/'EnergyTest.json').write_text(json.dumps(output,indent=2))
if __name__=='__main__':run()
