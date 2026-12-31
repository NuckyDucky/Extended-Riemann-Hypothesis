"""Finite necessary residue and order conditions for Mersenne exponents."""
from itertools import product
from collections import Counter
from math import prod
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
if not __debug__:raise RuntimeError("assertions required")
G={1,2,5,7,8}
R=range(2,10)
def bad(t):return int(t%11 not in G)
assert G=={a for a in range(1,11) if pow(2**a-1,11,23)==1}
states=Counter()
final=[]
def certify(T,P):
    # Direct parity identity for every divisor, using the proposed exact order supports.
    for rem in product(*(range(e+1) for r,e,F in P)):
        res=prod(pow(r,e-d,11) for (r,e,F),d in zip(P,rem))%11
        expected=sum(d for (r,e,F),d in zip(P,rem)
                     if F is not None and all(v<=u-t for v,(_,u,_),t in zip(F,P,rem)))%2
        assert expected==bad(res),(T,P,rem)
    final.append(P)
def extend(T,P,V):
    # V maps vectors of predecessor removals to the residues of n divided by those powers.
    weight=sum(e for r,e,F in P)
    states[weight]+=1
    if weight>=6:return
    if prod(r**e for r,e,F in P)%11==T:certify(T,P)
    for r in R:
        changed={v for v,t in V.items() if bad(t*pow(r,-1,11))!=bad(t)}
        if changed:
            if len(changed)==len(V):continue
            B=tuple(map(max,zip(*changed)))
            box=set(product(*(range(b+1) for b in B)))
            if box!=changed:continue
            F=tuple(e-b for (_,e,_),b in zip(P,B))
            assert any(F)
        else:F=None
        for k in range(1,7-weight):
            now={v for v,t in V.items() if bad(t*pow(r,-k,11))!=bad(t)}
            if now!=(changed if k%2 else set()):break
            Vnew={v+(j,):t*pow(r,-j,11)%11 for v,t in V.items() for j in range(k+1)}
            extend(T,P+((r,k,F),),Vnew)
for T in sorted(G):extend(T,(),{():T})
assert states[6]==0
assert len(set(final))==len(final)==95
def size(P):return sum(e for r,e,F in P)
def no_order(P):return all(F is None for r,e,F in P)
def even(P):return bool(P) and P[0][:2]==(2,1)
def leftovers(P):
    counts=[sum(not v for v in F)+len(P)-i-1 for i,(_,_,F) in enumerate(P) if F is not None]
    return min(counts,default=len(P))
assert max(size(P) for P in final)==5
maximal=[P for P in final if size(P)==5]
assert len(maximal)==9
for P in maximal:
    assert (P[-1]==(8,1,tuple(e for r,e,F in P[:-1])) and all(r==7 and F is None for r,e,F in P[:-1])) or P==((8,4,None),(2,1,(2,)))
evens=[P for P in final if even(P)]
assert len(evens)==3 and all(P[0]==(2,1,None) for P in evens)
assert max(leftovers(P) for P in final if not no_order(P))==1
for P in final:
    A=[i for i,(r,e,F) in enumerate(P) if F is not None]
    assert len(A)<=3 and all(P[i][1]==1 and P[i][0] in G for i in A)
    for i,j in zip(A,A[1:]):
        # f_i p_i divides f_j.
        assert all(x<=y for x,y in zip(P[i][2]+(1,),P[j][2]))
    B=[(r,e) for r,e,F in P if r not in G]
    assert len(B)<=1 and all(e==1 or (r,e)==(9,2) for r,e in B)
    for rem in product(*(range(e+1) for r,e,F in P)):
        odd=[i for i in A if rem[i]%2 and all(v<=u-t for v,(_,u,_),t in zip(P[i][2],P,rem))]
        assert len(odd)<=1
assert max(sum(F is not None for r,e,F in P) for P in final)==3
from math import isqrt
extra=[]
for a,p in [(17,131071),(29,1103),(29,2089),(31,2147483647)]:
    assert all(p%i for i in range(2,isqrt(p)+1)) and pow(p,11,23)==22
    assert pow(2,a,p)==1 and pow(2,a,p*p)!=1
    extra.append([a,p,p%11,p%23])
# Second enumeration. Work from upper exponent caps and evaluate every possible
# order product of earlier primes at each step (no bounding-box test).
@lru_cache(None)
def brute(T,P):
    if not P:return [()]
    earlier=P[:-1]
    r,k=P[-1]
    parents=brute(T,earlier)
    if not parents:return []
    E=[e for _,e in earlier]
    removals=list(product(*(range(e+1) for e in E)))
    rows=[]
    for d in removals:
        t=T*prod(pow(a,-u,11) for (a,_),u in zip(earlier,d))%11
        rows.append(tuple((bad(t*pow(r,-j,11))^bad(t)) for j in range(1,k+1)))
    out=[]
    for F in removals:
        v=F if any(F) else None
        for d,row in zip(removals,rows):
            hit=v is not None and all(a+b<=e for a,b,e in zip(F,d,E))
            if any(bit!=int(hit and j%2) for j,bit in enumerate(row,1)):break
        else:
            out.extend(parent+((r,k,v),) for parent in parents)
    return out
brute_states=Counter()
brute_final=[]
def enumerate_all(T,P,w):
    accepted=brute(T,P)
    if not accepted:return
    brute_states[w]+=len(accepted)
    if prod(r**e for r,e in P)%11==T:brute_final.extend(accepted)
    for r in R:
        for e in range(1,7-w):enumerate_all(T,P+((r,e),),w+e)
for T in G:enumerate_all(T,(),0)
assert brute_states==states and set(brute_final)==set(final)
summary=dict(status='PASS',prefixes=dict(sorted(states.items())),prefixes_at_six=states[6],
    final_by_weight=dict(sorted(Counter(map(size,final)).items())),total=len(final),
    total_without_active=sum(map(no_order,final)),maximal=maximal,even=evens,
    min_leftover_distinct_primes_after_order_pair=Counter(leftovers(P) for P in final if not no_order(P)),
    order_enumeration_agrees=True,all_orders_checked_on_every_divisor=True,
    active_divisibility_chain=True,at_most_one_odd_inert_prime_at_each_divisor=True,
    active_count_distribution=Counter(sum(F is not None for r,e,F in P) for P in final),
    excluded_multiples_certificates=extra,
    checker_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
print(json.dumps(dict(summary=summary,profiles=final),indent=2))

