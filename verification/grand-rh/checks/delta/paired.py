"""Reproduce the old integral plane at p^2 using the reciprocal Perrin sequence.
Compare its two determinants with exact rational probes of Delta. No floating tests here."""
import csv, math, json
from coefficients import ROOT


def reciprocal(p,M):
    # X^p = a+bX+cX² mod X³+X²-1. X^4=X−1+X²
    a,b,c=1,0,0
    for bit in bin(p)[2:]:
        d,e=2*b*c,c*c
        a,b,c=(a*a+d-e)%M,(2*a*b+e)%M,(b*b+2*a*c-d+e)%M
        if bit=='1': a,b,c=c,a,(b-c)%M
    # u=rev(p+1), v=rev(p)+1, with rev(0..3) = 3,-1,1,2.
    return (-a+b+2*c)%M,(3*a-b+c+1)%M

def norm(x,y): return x*x-x*y+y*y
def run():
    same=turn=identity=0
    extra=[]
    report=[]
    for p,a,t,d in csv.reader((ROOT/'primes.csv').read_text().splitlines()[1:]):
        p,a,t,d=map(int,(p,a,t,d))
        if p==23: continue
        M=p*p
        u,v=reciprocal(p,M)
        if p<500:
            seq=[3,-1,1]
            for j in range(3,p+2): seq.append(seq[j-3]-seq[j-1])
            assert (u,v)==(seq[p+1]%M,(seq[p]+1)%M)
        assert v%p==0
        b,n=norm(u,v),norm(u-1,v)
        assert b-n==2*u-v-1
        q=(a*a*pow(p,-11,23)-2)%23
        fourth=(q*q-2)%23
        tb,tn=(fourth==22),(q==2)
        gb,gn=math.gcd(M,b),math.gcd(M,n)
        assert gb==(M if tb else 1) and gn==(M if tn else 1)
        assert int(tb)-2*int(tn)==-t
        if tb or tn:
            higher=norm((u-int(tn))//p,v//p)%p
            if higher==0: extra.append([p,'bill' if tb else 'neighbor'])
        if p in (2,3,5,7,13,29,59,101,167) or len(extra)>0 and extra[-1][0]==p:
            report.append([p,a,q,fourth,u,v,gb,gn])
        turn+=tb
        identity+=tn
        same+=1
    info={'matched':same,'bill':turn,'neighbor':identity,'beyond_square':extra,
        'fields':['p','tau','P2 mod23','P4 mod23','u mod p²','v mod p²','gcd(p²,bill)','gcd(p²,neighbor)'],'examples':report}
    print(info)
    (ROOT/'paired.json').write_text(json.dumps(info,indent=2))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    run()
