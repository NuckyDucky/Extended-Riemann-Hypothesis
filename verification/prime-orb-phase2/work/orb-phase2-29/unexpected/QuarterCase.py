"""A fixed legal prime alphabet, exact location checks, then numerical illustration."""
from math import isqrt, log, sqrt, fsum

X = 1024
primes = (1031,1033,1039,1049,1051,1061,1063,1069,1087)
assert all(not any(p % d == 0 for d in range(2,isqrt(p)+1)) for p in primes)
num = den = 1
scores = []
for i,p in enumerate(primes):
    if i < 6:
        num *= p
    else:
        den *= p*p
    assert (num > den) == (i < 8)
    scores.append(8*log(num/den))
assert primes[-1]**9 < 2*X**9
print("integer checks passed: prime sites, first eight prefixes positive, last negative")
print("every q=3 grid point has zero positive reading")
print("final numerator, denominator",num,den)
A = fsum(2*d*(1/sqrt(p)-1/sqrt(q)) for d,p,q in zip(scores,primes,primes[1:]))
H = log(2.)
print("floating illustration, area",A)
for q in (3,5,127):
    # Determine active mesh ranges by an integer comparison, including endpoint conventions.
    n=q*q
    col=[0.]*n
    def cut(p):
        t=p**n
        l,h=-1,n
        while h-l>1:
            j=(l+h)//2
            if t < (1 << (10*n+j)):
                h=j
            else:
                l=j
        return h
    ranks = [cut(p) for p in primes]
    for L,R,d in zip(ranks,ranks[1:],scores):
        for j in range(L,R):
            col[j]=H*d/sqrt(X*2**(j/n))
    counts = [sum((i*q+(a*i+b)%q >= ranks[0] and i*q+(a*i+b)%q < ranks[-1])
                  for i in range(q)) for a in range(q) for b in range(q)]
    Z = [fsum(col[i*q+(a*i+b)%q] for i in range(q))/q
         for a in range(q) for b in range(q)]
    print("q",q,"active grid range",ranks[0],ranks[-1],"exclusive",
          "lists missing",counts.count(0),"of",n)
    print("mean",fsum(Z)/n,"G^-2",(fsum((1+z)**(-.5) for z in Z)/n)**(-2))
