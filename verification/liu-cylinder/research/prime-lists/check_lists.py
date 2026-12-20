"""Finite consistency checks only. Run with ordinary Python 3, no dependencies."""
from itertools import permutations, product, combinations
from math import exp, log, isclose, sqrt, isqrt, log2, ceil, prod
from random import Random
from collections import Counter

G = tuple(permutations(range(3)))
e = G[0]
def mul(a,b): return tuple(a[x] for x in b)
def inv(a): return tuple(a.index(x) for x in range(3))
def cls(g): return sum(x==i for i,x in enumerate(g))
def parity(g): return -1 if cls(g)==1 else 1
def paint(g): return 1-cls(g)
def nu(g): return sum(mul(a,a)==g for a in G)/6
def check(a,b):
    assert isclose(a,b,abs_tol=2e-10,rel_tol=1e-10), (a,b)

def primes(n):
    sieve = bytearray([1])*(n+1)
    for i in range(2,isqrt(n)+1):
        if sieve[i]: sieve[i*i::i] = bytes(1+(n-i*i)//i)
    return [p for p in range(24,n+1) if sieve[p]]

def frob(p):
    # For the unramified cubic the number of roots gives the cycle type.
    roots=sum((x*x*x-x-1)%p==0 for x in range(p))
    return [g for g in G if cls(g)==roots]

def build(T):
    rows = []
    for p in primes(int(exp(T))):
        base = frob(p)
        assert base
        power = [e]*len(base)
        for j in range(1,int(T/log(p))+1):
            power=[mul(g,h) for g,h in zip(base,power)]
            rows.append((p,j,power))
    return rows

def test_list(lst,beta,rows):
    # f itself, using unnormalized heights. No kernel is used in this integral.
    B=beta*(1-exp(-beta))
    raw=[(t,g,b*exp(t/2)) for t,g,b in lst]
    E=sum(n*n*exp(-t) for t,g,n in raw)
    main=sum(n*exp(-t)*(1-exp(-beta)) for t,g,n in raw)*sum(n*beta for t,g,n in raw)/6
    P=Counter()
    for p,j,pows in rows:
        d=j*log(p)
        for (t,g,n),(s,h,m) in product(raw,repeat=2):
            lo,hi=max(t+d,s),min(t+d+beta,s+beta)
            if hi<=lo: continue
            fraction=sum(mul(c,g)==h for c in pows)/len(pows)
            P[j]+=log(p)*n*m*fraction*(exp(-lo)-exp(-hi))
    # Separate implementation via the signed character table.
    out=Counter()
    centered=-B*E/6
    sq=0.
    for (t,g,a),(s,h,b) in combinations(lst,2):
        x=s-t
        c=mul(h,inv(g))
        centered-=B*a*b*(exp(x/2)+exp(-x/2))/6
        sq+=a*b*nu(c)
        theta=sqrt(2)/4
        kappa=2*(1-exp(-beta/2))**2
        fields={m:-B*(1-theta/m)*exp(x/2) for m in (1,2,6)}
        first=0.
        for p,j,pows in rows:
            d=abs(x-j*log(p))
            if d>=beta: continue
            f=pows[0]
            mass=(1+parity(f)*parity(c)+paint(f)*paint(c))/6
            out[j]+=a*b*log(p)*p**(-j/2)*mass*exp(-d/2)*(1-exp(d-beta))
            if j==1:
                pulse=log(p)/sqrt(p)*exp(-d/2)*(1-exp(d-beta))
                first+=pulse*pows.count(c)/len(pows)
                # Quadratic splitting from the discriminant via Euler's criterion.
                for m,split in [(1,True),(2,pow(-23,(p-1)//2,p)==1),(6,f==e)]:
                    fields[m]+=pulse*(1-theta*split)
        A=fields[1]/(1-theta)
        J=((2-theta)*A-2*fields[2])/theta
        U=(3*fields[6]-fields[2]-2*A)/theta
        recovered=(A-B*exp(-x/2)+kappa+parity(c)*(J+kappa)+paint(c)*(U-kappa))/6
        check(recovered,first-B*(exp(x/2)+exp(-x/2))/6+kappa*nu(c))
    for j in set(P)|set(out): check(P[j],out[j])
    check(sum(P.values())-main,sum(out.values())+centered)
    v={g:sum(b for t,h,b in lst if h==g) for g in G}
    bloc=sum(sum(v[g] for g in G if (cls(g)==1)==swap)**2 for swap in (False,True))
    check(sq,bloc/12+sum(x*x for x in v.values())/4-E/3)
    return P

def signed_test(rng,n):
    a=[rng.randrange(1,15) for _ in range(n)]
    w={(i,j):rng.randrange(-21,23) for i,j in combinations(range(n),2)}
    subset=lambda mask: [i for i in range(n) if mask>>i&1]
    sets=[subset(m) for m in range(1,1<<n)]
    D=max([0]+[sum(w[i,j] for i,j in combinations(s,2))/len(s) for s in sets])
    pairs=sum(a[i]*a[j]*c for (i,j),c in w.items())
    assert pairs<=D*max(a)*sum(a)+1e-8
    assert pairs<=D*(1+sqrt(n))*sum(v*v for v in a)/2+1e-8
    # Enumerate every corner of the dyadic box around this vector.
    x=[v/max(a) for v in a]
    grid=[0]+sorted(2**(-j) for j in range(ceil(log2(sqrt(n)))+1))
    def corners(t):
        lo=max(z for z in grid if z<=t)
        hi=min(z for z in grid if z>=t)
        if lo==hi: return [(lo,1)]
        return [(lo,(hi-t)/(hi-lo)),(hi,(t-lo)/(hi-lo))]
    total=energy=bound=0.
    for comb in product(*(corners(t) for t in x)):
        y,probs=zip(*comb)
        p=prod(probs)
        Q=sum(y[i]*y[j]*c for (i,j),c in w.items())
        E=sum(t*t for t in y)
        total+=p*Q
        energy+=p*E
        bound=max(bound,Q/E)
    check(total,pairs/max(a)**2)
    assert energy<=11/8*sum(t*t for t in x)+1e-9
    assert total<=11/8*bound*sum(t*t for t in x)+1e-9

if not __debug__:
    raise RuntimeError('Enable assertions to run this check.')

if __name__=='__main__':
    rng=Random(1202)
    rows=build(7.1)
    tally=Counter()
    for b in (0.025,0.06,0.1):
        for k in range(8):
            starts=[0,0,b/2,log(29),log(59),2*log(29),2*log(31)]
            labels=rng.sample(G,3)+[rng.choice(G) for _ in range(4)]
            if k==0: labels[3:]=[mul(frob(29)[0],labels[0]),labels[0],
                                  mul(mul(frob(29)[0],frob(29)[0]),labels[0]),labels[0]]
            lst=[(t,g,rng.randrange(1,8)/4) for t,g in zip(starts,labels)]
            assert all(h!=g or s-t>b for (t,g,a),(s,h,d) in combinations(lst,2))
            tally.update(test_list(lst,b,rows))
    assert tally[1]>0 and tally[2]>0
    for n in range(1,10):
        for _ in range(20): signed_test(rng,n)
    print('PASS: 24 cubic lists (first powers, squares, and three-field comparison).')
    print('PASS: 180 signed graphs with all sublists and every local dyadic corner.')
    print('Finite consistency checks only. No asymptotic estimate is tested.')
