"""Integer-only checks of the common initial offsets and forward decoder."""
from fractions import Fraction
from itertools import product
from math import prod
from HelixFaults import traces, value, chi


def address(i):
    s=0
    for digit in bin(i)[2:]:
        s=4*s+int(digit)
    return s


def start(d,m):
    W=16*4**((d-1).bit_length())
    R=4096*(m+1)*W
    e=tuple(3*(R*W//(3*(W+address(i)))) for i in range(d))
    return W,R,e


def decode(y,j,W,R):
    d=len(j)
    F=Fraction(3*y,prod(1+v for v in j))
    level=round(F)
    assert level in (12,6,4,2)
    code=round(W*R*(F/level-1))
    x=[1]*d
    if level==6:
        x[next(i for i in range(d) if address(i)==code-W)]=2
    if level==4:
        x[next(i for i in range(d) if 2*address(i)==code-2*W)]=3
    if level==2:
        if code>=5*W:
            x[next(i for i in range(d) if 5*address(i)==code-5*W)]=6
        else:
            k=code-3*W
            a,b=next((a,b) for a,b in product(range(d),repeat=2)
                     if address(a)+2*address(b)==k)
            x[a],x[b]=2,3
    V=prod(a+b for a,b in zip(x,j))
    u=(3*y-level*V)*chi(V) if chi(V) else None
    return tuple(x),u


def check():
    m=5
    for d in [2,3,4]:
        W,R,e=start(d,m)
        tests=0
        for r in product(range(m+1),repeat=d):
            j=tuple(a+b for a,b in zip(e,r))
            for f in traces(d):
                x,u=decode(value(f,j),j,W,R)
                assert x==f[0] and (u is None or u==f[1])
                tests+=1
        print("axes",d,"increments 0 to",m,"decoder checks",tests)
    d=2
    W,R,e=start(d,m)
    F=list(traces(d))
    tests=0
    # At one lie and one erasure, five readings suffice. As an erroneous
    # count use every feasible report, plus one visibly invalid report.
    for f in F:
        for er,bad in product(range(m),repeat=2):
            if er==bad: continue
            for g in F+[None]:
                j=e
                reports=[]
                for i in range(m):
                    if i==er: continue
                    a=g if i==bad else f
                    if a is None: x,u=(1,)*d,None
                    else: x,u=decode(value(a,j),j,W,R)
                    reports.append((x if a is not None else None,u))
                    j=tuple(b+int((a+b)%3==0) for a,b in zip(x,j))
                x=max((p for p,_ in reports),key=lambda p:sum(q==p for q,_ in reports))
                labels=[t for q,t in reports if x==q and t is not None]
                assert x==f[0] and 2*labels.count(f[1])>len(labels)
                tests+=1
    print("Two axes, one incorrect response and one erasure, transcripts",tests)


if __name__=="__main__":
    check()
