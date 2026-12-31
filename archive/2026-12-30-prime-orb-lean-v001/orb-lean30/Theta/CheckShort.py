"""Independently validate the compressed input to Quad.Close in ThetaFull.lean.

Pure integer arithmetic. No imports of the original sample generator.
Use direct node cosines via doubling, and direct exponentials via powering.
On [-1,1] the degree-62 Taylor remainder is at most 3/63!.
"""
from pathlib import Path
from math import isqrt, factorial
from fractions import Fraction as F
from hashlib import sha256
from ast import literal_eval

if not __debug__:
    raise RuntimeError("assertions must be enabled")
s=Path('ThetaFull.lean').read_text(encoding='utf8')
S=10**80
def enc(x):
    return (x*S//1, -((-x*S)//1))
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def scale(x,k):
    l,h=x
    return (k*l,k*h) if k>=0 else (k*h,k*l)
def prod(x,y):
    a,b,c,d=x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]
    return min(a,b,c,d)//S,-((-max(a,b,c,d))//S)
def div(x,k):
    assert k>0
    return (x[0]//k,-((-x[1])//k))
def atan(n):
    a=sum(F((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(66))
    return enc(a)[0],enc(a+F(1,133*n**133))[1]
one=(S,S)
p=add(scale(atan(5),16),scale(atan(239),-4))
r=isqrt(23*S*S)
alpha=2*p[0]*S//(r+1),-((-2*p[1]*S)//r)
def taylor(z,cosine):
    # Sum the individually bounded terms, with no angle recurrence.
    assert -S<=z[0]<=z[1]<=S
    term=one
    y=one
    for k in range(1,63):
        term=div(prod(z,term),k)
        if not cosine or k%2==0:
            y=add(y,scale(term,(-1)**(k//2) if cosine else 1))
    e=(3*S+factorial(63)-1)//factorial(63)
    return add(y,(-e,e))
def exp(z,k):
    y=taylor(div(z,2**k),False)
    for _ in range(k):
        y=prod(y,y)
    return y
def cos(z):
    y=taylor(div(z,64),True)
    for _ in range(6):
        y=add(scale(prod(y,y),2),(-S,-S))
    return y
r0=[0]*25
r1=[0]*25
for a in range(-8,9):
    for b in range(-8,9):
        i,j=a*a+a*b+6*b*b,2*a*a+a*b+3*b*b
        if 0<i<25:r0[i]+=1
        if 0<j<25:r1[j]+=1
def env(x):
    ex=exp(x,2)
    decay=exp(scale(prod(alpha,ex),-1),7)
    y=one
    f=d=(0,0)
    for i in range(1,25):
        y=prod(y,decay)
        f=add(f,scale(y,r0[i]+2*r1[i]))
        d=add(d,scale(y,r0[i]-r1[i]))
    v=exp(div(x,2),1)
    return prod(f,v),prod(d,v)
grid=[env(enc(F(i,960))) for i in range(3601)]
for name,t in [('A',287133975),('B',287133995),('Two',574267970),('Three',861401955)]:
    angles=[cos(enc(F(i*t,960*10**8))) for i in range(3601)]
    for index,kind in enumerate('FD'):
        key=kind+name
        data=s.split('def grid'+key+' : List (List ℕ) :=')[1].split('theorem exact'+key)[0]
        mat=literal_eval(data.strip())
        assert len(mat)==16 and all(len(row)==16 for row in mat)
        maxerr=0
        for j,row in enumerate(mat):
            l=u=k=0
            for i in range(240):
                a,b=prod(angles[i*15+j],grid[i*15+j][index])
                centre=row[i//16]//(10**(23*(i%16)))%10**23-2*10**21
                assert centre*S <= a*10**21 <= b*10**21 <= (centre+1)*S
                l+=a*10**21;u+=b*10**21;k+=centre*S
            for i in range(240,256):
                k+=(row[i//16]//(10**(23*(i%16)))%10**23-2*10**21)*S
            assert k-255*S<=l<=u<=k+255*S
            maxerr=max(maxerr,(max(abs(l-k),abs(u-k))+S-1)//S)
        print(key,'3840 node enclosures verified. Column discrepancy at most',maxerr,'units out of 255.')
print('PASS: all 30720 early cells against unmodified whole columns, direct rational enclosure independent of the original recurrences.')
