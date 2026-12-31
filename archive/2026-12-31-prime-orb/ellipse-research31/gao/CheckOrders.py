"""Exact Möbius character checks for AllOrders.md on S3 times a cyclic group."""
from math import gcd
from hashlib import sha256
from pathlib import Path
import json

def mobius(n):
    d=2
    sign=1
    while d*d<=n:
        if n%d==0:
            sign=-sign
            n//=d
            if n%d==0:
                return 0
        d+=1
    return sign if n==1 else -sign

def check():
    local=0
    multiplicities=0
    smallest=None
    for h in [1,2,3,4,5,6,8,10,11,12,16,24]:
        D=6*h
        for N in [2,3,4,8,16,32,64]:
            for j in sorted({0,1,N//8,N//2,N-1}):
                powers={}
                for n in range(1,25):
                    def term(e):
                        return (N*D)**e-(-j*D)**e
                    divs=[d for d in range(1,n+1) if n%d==0]
                    # Class orders in S3 are 1,2,3, with class sizes 1,3,2.
                    for o in [1,2,3]:
                        for m in [m for m in range(1,h+1) if h%m==0]:
                            # m is the order of a cyclic component.
                            t=sum(mobius(d)*term(n//d) for d in divs if d%o==0 and d%m==0)
                            assert t%n==0
                            powers[n,o,m]=t//n
                            a=sum((n//d)*powers[n//d,o//gcd(d,o),m//gcd(d,m)] for d in divs)
                            assert a==(term(n) if o==1 and m==1 else 0)
                            local+=1
                    # Average over d-torsion directly using the exact geometric sum
                    # sum_{g^d=1} chi_k(g) = gcd(d,h) * [gcd(d,h) divides k].
                    dim=0
                    for chi in [(1,1,1),(1,-1,1),(2,0,-1)]:
                        for k in range(h):
                            v=0
                            for d in divs:
                                h0=gcd(d,h)
                                if k%h0: continue
                                w=chi[0]+3*(d%2==0)*chi[1]+2*(d%3==0)*chi[2]
                                v+=mobius(d)*term(n//d)*h0*w
                            assert v%(D*n)==0 and v>0
                            count=v//(D*n)
                            dim+=count*chi[0]
                            smallest=count if smallest is None else min(count,smallest)
                            multiplicities+=1
                    assert dim==powers[n,1,1]
    return {'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
            'group':'S3 x cyclic(h), twelve h values through 24',
            'degrees':'1..24','regular_multiplicities_tested':multiplicities,
            'min_multiplicity':smallest,'formal_log_identities':local}

if __name__=='__main__':
    print(json.dumps(check(),indent=2))

