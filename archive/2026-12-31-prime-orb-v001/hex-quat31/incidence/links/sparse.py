"""Arb minors for the k channel, without using the original decoder."""
from PrimeExample import primes
from flint import arb, arb_mat, ctx
ctx.dps = 90
info = primes()
P = [p for p,row in info.items() if row['slot']=='k' and row['twice'][0]]
assert len(P)==5 and all(info[p]['twice'][1]==0 for p in P)
print(P)
def rows(nodes,d):
    angles = [2*arb.pi()*(arb(p)/arb(12000).sqrt()).log()/(3*(arb(500)/24).log()) for p in nodes]
    return [[f(k*x) for x in angles] for k in range(1,d+1) for f in (arb.cos, arb.sin)]
def null(nodes,d):
    a = rows(nodes,d)
    v = [(-1)**j*arb_mat([r[:j]+r[j+1:] for r in a]).det() for j in range(len(nodes))]
    assert all(abs(t)>0 for t in v) and abs(sum(v))>0
    assert all(sum(x*y for x,y in zip(r,v)).contains(0) for r in a)
    return [x/sum(v) for x in v]
v = null(P,2)
c = [u*info[p]['twice'][0]/2 for p,u in zip(P,v)]
assert abs(sum(c))>0
print('coefficient total',sum(c))
s = sum(sum(x*y for x,y in zip(r,v))**2 for r in rows(P,3)[4:])/sum(x*x for x in v)
print('Rayleigh',s)
assert s>0
# Two synthetic extra nodes on the same arc, no prime-slot claim.
W = null(sorted(P+[55,210]),3)
print('extended null signs',[1 if x>0 else -1 for x in W])

