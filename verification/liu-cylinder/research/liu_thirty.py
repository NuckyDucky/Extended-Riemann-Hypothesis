"""Exact arithmetic replay of the interval filter in Liu pp.135–136.
The published analytic constants and interval hypotheses are inputs."""
from fractions import Fraction as F
from math import ceil, floor, factorial
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
S=10**21
data = """W 239506191 10
W 373387861 12
N 461442507 25
V 496811644 1
N 508782538 25
W 557936828 12
W 872044797 50
N 904737732 200
N 987624934 400
W 1006431979 100
V 1010009192 1
W 1211725273 500
N 1261626058 2000
V 1303697682 1
W 1309770755 600
N 1376258711 5000
W 1446560830 500
N 1644444219 80000
V 1709531218 1
N 1729780828 200000
W 1871244145 25000
N 1882468620 1200000
N 1906882898 1200000
W 1918404157 50000
W 2006196697 50000
W 2153989810 50000
N 2256121984 1200000
W 2259742903 50000
N 2348302084 2500000
V 2465692341 1"""
def endpoints(t,a):
    w=F(t*a*a,128*10**18)
    assert 0<w<1
    low=sum((-w)**j/factorial(j) for j in range(26))
    high=low+w**26/factorial(26)
    l,h=floor(S*low),ceil(S*high)
    for _ in range(6):
        assert 0<l<=h
        l,h=l*l//S,-((-h*h)//S)
    return l,h
def entry(t,a,r):
    m=endpoints(t,a)[0]
    return m,max(m-endpoints(t,a+r)[0],endpoints(t,a-r)[1]-m)
rows=[]
for line in data.splitlines():
    k,a,r=line.split()
    rows.append((1 if k=='N' else 2,*entry(7,int(a),int(r)),*entry(9,int(a),int(r))))
def scan():
    states=[((),96993421*10**12,84924891*10**12,181*10**12,65*10**12)]
    for i,(e,u,h,v,k) in enumerate(rows[:20]):
        U=sum(c*(x+y) for c,x,y,_,_ in rows[i+1:])
        V=sum(c*(x+y) for c,_,_,x,y in rows[i+1:])
        states=[(l+(j,),a+j*u,b+j*v,r+abs(j)*h,s+abs(j)*k)
            for l,a,b,r,s in states for j in range(-e,e+1,2)
            if abs(a+j*u)<=r+abs(j)*h+U and abs(b+j*v)<=s+abs(j)*k+V]
        print(i+1,len(states),sorted(set(l[9:11] for l,*_ in states)) if i>=10 else '')
    print('unique prefix',states[0][0])
    assert [l for l,*_ in states]==[(0,0,-1,0,1,0,0,-1,1,0,0,0,-1,0,0,1,0,1,0,-1)]
if __name__=='__main__':
    scan()
    table=',\n'.join('  ('+','.join(map(str,row))+')' for row in rows)
    source=Path(__file__).with_name("LiuThirty.lean")
    if table not in source.read_text(encoding="utf8"):
        raise ValueError("The reconstructed table differs from LiuThirty.lean")
    print('All 30 rows match Lean.')

    # Cross-check the independently reconstructed tables and modulated scans.
    import liu_table_audit as audit
    audit.verify_intervals()
    audit.check_tails()
    audit.verify_quaternions()
    audit.check_scans(source.parent)
