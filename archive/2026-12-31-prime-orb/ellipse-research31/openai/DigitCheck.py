"""Finite diagnostics of the order-three reduction, bit interpolator and source pins."""
from pathlib import Path
import json,hashlib
from math import comb
here=Path(__file__).resolve().parent
ext=here.parents[2]/'RESULTS/erh-verification-20261212/external-comparison'
tree={x['path']:x['sha'] for x in json.loads((here/'PinTree.json').read_text())}
manifest=json.loads((ext/'original-sources.json').read_text())
sources={}
base='lean/OAI/NumberTheory/ExtendedRiemannHypothesis/'
for name in """Activation/High/Bridge Activation/High/Places Activation/Low/Test Activation/Low/Frob Primes/Digit/Defs Primes/Digit/Residue Primes/FrobAPI Comparison/CoreTest Comparison/TagTest Comparison/DigitCircuit Comparison/UnboundedGain Reflection/Mirror/Spec Reflection/Mirror/Main Reflection/Mirror/TwistMain Resonance/Integration/Digits Resonance/Pulse Clock/Upgrade/Packet Clock/JobTheorem Clock/Tag/Compare Clock/Tag/Correction Clock/Digit DigitSum/UnboundedGain Resonance/Propagate/Low Clock/Tag/Job Clock/Peel/Job Clock/Upgrade/Finish Clock/Upgrade/Merge""".split():
    p=name+'.lean'
    data=(ext/'original'/(base+p)).read_bytes()
    blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    assert manifest['blobs'][base+p]==blob
    sources[p]=dict(blob=blob,tree=tree.get(p),match=blob==tree.get(p))
assert all(x['match'] for x in sources.values())
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1
        if a&8:a^=11
        b>>=1
    return r
def F(a):return mul(a,a)
def h(a):return F(F(a))
assert [F(h(i)) for i in range(8)]==list(range(8))
assert F(F(2))!=2 and F(2)!=2
assert all(h(mul(i,j))==mul(h(i),h(j)) and h(i^j)==(h(i)^h(j)) for i in range(8) for j in range(8))
q=59
roots=[i for i in range(q) if (i**3-i-1)%q==0]
assert len(roots)==3
# Nonzero 3-cycle does not stabilize the kernel of the chosen evaluation.
a,b,c=roots
assert (b-a)%q!=0
def bit(k):
    N=2*k-1
    coeff=[sum(comb(N,j)*comb(N-j,i-j)*(-1)**(i-j) for j in range(k,i+1)) for i in range(N+1)]
    assert sum(coeff)==1 and not any(coeff[:k])
    for i in range(1,N+1):
        deriv=sum(comb(j,i)*coeff[j] for j in range(i,N+1))
        assert deriv==(-1)**(i+1)*coeff[i]
    return max(map(abs,coeff))
results=dict(sources=sources,verified_revision=manifest['revision'],matches=sum(v['match'] for v in sources.values()),
    pin_tree_sha256=hashlib.sha256((here/'PinTree.json').read_bytes()).hexdigest(),
    pdf_sha256=hashlib.sha256((here/'Paper.pdf').read_bytes()).hexdigest(),
    F8_orbit=[2,F(2),h(2),F(h(2))],q59_roots=roots,moved_residue=(b-a)%q,
    bit_maxima={k:bit(k) for k in range(1,33)})
print(json.dumps(results,indent=2))

