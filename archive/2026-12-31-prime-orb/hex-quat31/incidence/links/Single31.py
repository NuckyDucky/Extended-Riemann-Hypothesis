"""Verify a square one-mark receiver using Arb; --search also screens triples with NumPy."""
import sys
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from math import pi, sqrt, log
from flint import arb, arb_mat, ctx

if not __debug__:
    raise RuntimeError("Assertions must be on")
base = Path(__file__).resolve().parents[3] / "orb-lean31/Mixed31"
assert sha256((base / "PrimeExample.json").read_bytes()).hexdigest() == (
    "61192824a76edabbaac6ad682cbfdec6b4257814981ee4e348d272144b6315f9")
sys.path.insert(0, str(base))
from PrimeExample import primes
import json

info = primes()
stored = json.loads((base / "PrimeExample.json").read_text(encoding="utf8"))[0]["info"]
assert {str(p): v for p, v in info.items()} == stored
blocks = {e: [p for p in info if info[p]["slot"] == e] for e in "abcozk"}
assert len(info) == 31 and info[41]["signs"] == [1, 0]
for p, v in info.items():
    assert sum(v["twice"]) == 2*v["signs"][0] and abs(v["signs"][0]) == 1
all6 = (0,1,2,3,4,5)
designs = [
    ((33,67,89),dict(a=all6,b=(0,2,3,4,5),c=(0,1,3,4),o=all6,z=(2,3,4,5),k=all6),1323,1588,17),
    ((53,92,97),dict(a=all6,b=(1,2,3,4,5),c=(1,2,4,5),o=all6,z=(1,2,4,5),k=all6),1054,1779,16),
]


def screen():
    """Floating point search only. The Arb proof uses fixed inputs, independently."""
    import numpy as np
    triples = np.array(list(combinations(range(1,101), 3)))
    scores = np.full(len(triples), 2.)
    for e in "akobcz":
        x = 2*pi*np.log(np.array(blocks[e])/sqrt(12000))/(3*log(500/24))
        table = np.cos(np.arange(101)[:,None,None]*(x[:,None]-x[None,:]))
        ids = np.where(scores > .058)[0]
        for ix in np.array_split(ids,1+len(ids)//8000):
            gram = table[triples[ix]].mean(axis=1)
            scores[ix] = np.minimum(scores[ix], np.linalg.eigvalsh(gram)[:,0])
    print("Six real rows per slot, screened",len(scores),"triples, candidate",
          triples[scores.argmax()], scores.max())
    active = triples[scores > .07]
    tight = np.full(len(active), 2.)
    for e,ps in blocks.items():
        x = 2*pi*np.log(np.array(ps)/sqrt(12000))/(3*log(500/24))
        t = active[:,:,None]*x
        M = np.concatenate((np.cos(t),np.sin(t)),axis=1)
        choices = ([(0,1,3,4),(0,2,3,5),(1,2,4,5)] if len(ps)==4
                   else list(combinations(range(6),len(ps))))
        best = np.max([np.linalg.svd(M[:,r,:],compute_uv=False)[:,-1]**2/3
                       for r in choices],axis=0)
        tight = np.minimum(tight,best)
    print("16 complex candidate",active[tight.argmax()],tight.max())


def verify(digits, freq, rows, threshold, ceiling, cost):
    ctx.dps = digits
    lo = arb(threshold)/10000
    assert all(len(rows[e]) == len(ps) for e,ps in blocks.items())
    assert sum(len({j%3 for j in r}) for r in rows.values()) == cost
    b = 2*arb.pi()/(3*(arb(500)/24).log())
    count = 0
    for e, ps in blocks.items():
        x = [b*(arb(p)/arb(12000).sqrt()).log() for p in ps]
        mat = arb_mat([[info[p]["signs"][0]*f(freq[j%3]*x[i])
                        for i,p in enumerate(ps)]
                       for j in rows[e] for f in [arb.cos if j<3 else arb.sin]])
        n = len(ps)
        gram = mat.transpose()*mat
        for j in range(n):
            gram[j,j] -= 3*lo
        # Positive leading principal minors certify a lower bound for all real inputs.
        for k in range(1,n+1):
            minor = arb_mat([[gram[i,j] for j in range(k)] for i in range(k)])
            assert minor.det() > 0, (digits,e,k)
        inv = mat.inv()
        unit = inv*mat
        for i in range(n):
            for j in range(n):
                error = unit[i,j] - int(i==j)
                assert error.contains(0) and abs(error) < arb(10)**(12-digits)
        w = arb_mat([[arb(p).log()/(2*(p-1))] for p in ps])
        err = inv*(mat*w)-w
        for j in range(n):
            assert err[j,0].contains(0) and abs(err[j,0]) < arb(10)**(12-digits)
        count += n
    assert count == 31 and (3*lo).sqrt()*ceiling > 1000
    print(f"PASS {digits} digits {freq} ({cost} complex): 31 real rows, 31 basis columns, "
          f"price weights, 31 positive minors, inverse norm below {ceiling/1000}")


if __name__ == "__main__":
    if "--search" in sys.argv:
        screen()
    for precision in (62,107):
        for design in designs:
            verify(precision,*design)
