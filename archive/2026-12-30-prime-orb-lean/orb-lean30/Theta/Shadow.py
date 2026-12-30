"""Integer shadow of the pure-Nat evaluation in NatEval.txt, for preflight only."""
from pathlib import Path
from ast import literal_eval
from math import factorial as fact
from functools import lru_cache
S=3*10**82
A=13101347027385727772685113367482242767531173191*(S//10**46)
N=38
V=S*2**N
def it(c,x):
    p=sum((-1)**(i//2 if c else i)*x**i*V**(7-i)*(5040//fact(i)) for i in range(0,8,2 if c else 1))
    den=5040*V**7
    z=(p+den)*S//(2*den) if c else p*S//den
    assert 0<=z<=S
    for i in range(N):
        z=(2*z-S if c else z)**2//S
    return z
f=[2,4,4,6,0,8,0,8,6,0,0,12,4,0,0,10,0,12,0,0,0,0,2,16]
d=[2,-2,-2,0,0,2,0,2,0,0,0,0,-2,0,0,-2,0,0,0,0,0,0,2,-2]
@lru_cache(maxsize=None)
def vals(i):
    a=it(False,i*(S//1920))
    q=it(False,A*S**2//a**2)
    def poly(r):return sum(c*q**k*S**(24-k) for k,c in enumerate(r,1) if c)
    return a*S**24,poly(f),poly(d)
s=Path('ThetaFull.lean').read_text(encoding='utf8')
def grid(k):return literal_eval(s.split('def grid'+k+' : List (List ℕ) :=')[1].split('theorem exact'+k)[0].strip())
for name,t in [('A',287133975),('B',287133995),('Two',574267970),('Three',861401955)]:
    F=grid('F'+name); D=grid('D'+name)
    margin=10**12
    for j in range(16):
        for k in range(256):
            i=15*k+j
            den,p,q=vals(i)
            c=it(True,i*t*(S//96000000000))
            for griddata,row in [(F,p),(D,q)]:
                v=griddata[j][k//16]//10**(23*(k%16))%10**23
                y=10**33*((2*c-S)*row+2*den)
                margin=min(margin,(y-v*10**12*den)//den,((v+1)*10**12*den-y)//den)
                assert margin>=1,(j,k,name)
    print(name,8192,'exact integer comparisons passed, min margin in multiples of 10^-33:',margin)
