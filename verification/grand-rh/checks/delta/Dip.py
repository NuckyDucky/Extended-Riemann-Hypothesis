"""Enclose 3 E_9 by integer arithmetic. Reuse the exact coefficients by default.
Use --recompute to regenerate them in memory (requires NumPy).
"""
from pathlib import Path
from math import isqrt,comb,factorial
from fractions import Fraction as Q
import hashlib,json,sys

ROOT=Path(__file__).resolve().parent
S=10**18
P=2**20
def sha(name):
    return hashlib.sha256((ROOT/name).read_bytes()).hexdigest()

def log_scaled(a,b):
    # Return bounds for 2 atanh(a/b) in units of 1/S.
    assert 0<=3*a<=b and b>0
    v=S
    total=0
    for j in range(1,36):
        v=v*a//b
        if j%2:
            total+=2*v//j
    return total,total+100

TWO=log_scaled(1,3)
def ln(p):
    e=p.bit_length()-1
    a,b=log_scaled(p-2**e,p+2**e)
    return a+e*TWO[0],b+e*TWO[1]

def delta():
    path='tau-1048576.txt'
    digest=sha(path)
    assert digest==json.loads((ROOT/'audit.json').read_text())['sha256']
    if '--recompute' in sys.argv:
        import coefficients
        t=coefficients.compute(P)
        coefficients.check(t)
        assert hashlib.sha256(('\n'.join(map(str,t))+'\n').encode()).hexdigest()==digest
    else:
        t=list(map(int,(ROOT/path).open()))
    assert len(t)==P+1 and t[:4]==[0,1,-24,252]
    return t,digest

def weight(a,b):
    # Direct interval evaluation of the nine-fold spline.
    den=factorial(8)*S**8
    x=y=0
    for j in range(10):
        l=(2*j+9)*S//2
        if l>=b:break
        c=(-1)**j*comb(9,j)
        u,v=c*max(a-l,0)**8,c*(b-l)**8
        x+=min(u,v)
        y+=max(u,v)
    assert max(x,0)<=y
    return max(x,0)*a,y*b,den

def square_interval(l,h):
    assert l<=h
    return 0 if l<=0<=h else min(l*l,h*h),max(l*l,h*h)

def run():
    assert 2*S*Q(1,3)**37/(37*(1-Q(1,9)))<1
    assert 18*4+1<=100 and ln(P)[0]>27*S//2
    tau,digest=delta()
    sieve=bytearray([1])*(P+1)
    for i in range(2,isqrt(P)+1):
        if sieve[i]:
            for j in range(i*i,P+1,i):sieve[j]=0
    el=eh=al=ah=0
    last=1
    count=0
    for p in range(2,P+1):
        if not sieve[p]:continue
        a,b=ln(p)
        if b<9*S//2:continue
        if a>27*S//2:break
        assert a>=9*S//2 and b<=27*S//2
        # Prefix before p remains unchanged from last through p-1.
        l,h=square_interval(al,ah)
        top=p*p-last*last
        bot=last**2*p**2*S
        el+=l*top//bot
        eh-=(-h*top)//bot
        x,y,q=weight(a,b)
        w=tau[p]*(tau[p]**2-p**11)
        assert tau[p]**2<=4*p**11
        den=q*p**16
        al+=min(w*x,w*y)//den
        ah-=(-max(w*x,w*y))//den
        last=p
        count+=1
    l,h=square_interval(al,ah)
    el+=l//(last**2*S)
    eh-=(-h)//(last**2*S)
    assert count==58718 and last==729413
    assert 987523*S//10**6 < 3*el <= 3*eh < 987524*S//10**6
    row=dict(N=9,primeCount=count,last=last,scale=S,scaledLower=3*el,scaledUpper=3*eh,
             coefficients=digest,hashes={n:sha(n) for n in ('coefficients.py','Dip.py')})
    print(row)
    (ROOT/'Dip.json').write_text(json.dumps(row,indent=2)+'\n')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions')
    run()
