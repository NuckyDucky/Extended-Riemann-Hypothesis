"""Exact row-mean tests for every residue, including even composite periods."""
from collections import Counter
import json, hashlib, pathlib, time
def norm(s,k):
    if s%2:
        x,y=s+k,-k
        return 2*x*x+x*y+3*y*y
    x,y=s//2+1+2*k,s//2
    return x*x+x*y+6*y*y
def run(c):
    H=Counter()
    for s in range(-c,c):
        for k in range(-(c//2), c-c//2):
            r=norm(s,k)%c
            assert norm(s+2*c,k)%c == r == norm(s,k+c)%c
            H[r]+=(-1 if s%2 else 1)
    assert all(t==0 for t in H.values())
    return 2*c*c
if __name__ == "__main__":
    start=time.monotonic()
    C=[*range(1,129), 161, 184, 256, 529]
    print(json.dumps(dict(moduli=C,points=sum(map(run,C)),seconds=time.monotonic()-start,
        sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())))
