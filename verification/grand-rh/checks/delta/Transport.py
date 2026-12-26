"""Cross-check the old ordered -23 reading and three Delta sign words by exact arithmetic."""
import csv, json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def old_turn(p):
    # B_n = [X^2] X^n in F_p[X]/(X^3-X-1), seed 0,0,1.
    # Use the recurrence directly on a sliding triple (B_n, B_{n+1}, B_{n+2}).
    # A polynomial with these next three coefficients has coordinates (c-a,b,a).
    a, b, c = 0, 0, 1
    for bit in bin(p)[2:]:
        u, v, w = c-a, b, a
        aa = (2*u*w+v*v+w*w) % p
        bb = (2*u*v+2*v*w+w*w) % p
        cc = (u*u+2*v*w+aa) % p
        a, b, c = (aa,bb,cc) if bit=='0' else (bb,cc,(aa+bb)%p)
    return (-23*a*a) % p

def rows(name):
    with (ROOT/name).open(newline='') as stream:
        data=csv.reader(stream)
        next(data)
        for row in data:
            yield tuple(map(int,row))

def run():
    counts = Counter()
    examples = {}
    for (p,b3,b4,r,aux),(prime,tau,legacy,det) in zip(rows('words.csv'), rows('primes.csv'),strict=True):
        assert p==prime
        t, remainder = divmod(b4,b3)
        assert not remainder and r==t==tau
        d = p**11
        T = t*t*(t*t-4*d)              # alternating minus blocked
        M2 = -t*(d+t*t)                # twice the mixed orbit
        H2 = t*(3*d-2*t*t)             # twice the pure orbit
        assert H2-2*M2==5*d*t
        assert 3*M2-4*H2==5*(t**3-3*d*t)
        assert 3*d*T-2*b3==3*d*d*(t*t-4*d)
        if p==23:
            assert det==0 and tau%23==1
            continue
        reading=old_turn(p)
        old=-1 if reading==9%p else 2 if reading==0 else 0
        U=(-T*8)%23
        M=M2*12%23
        V=(14*(U-M))%23
        W=(-b3*4)%23
        assert U in (0,1) and V in (0,1) and W in (0,1) and U+V+W==1
        assert 2*V-U==old==legacy
        assert (b4%23)==0 and aux==U+5*W and (1-2*W)==det
        assert (U-2*V)==(3*U+2*W-2)
        counts[old]+=1
        if p in (2,3,5,59,67531):
            examples[p] = dict(oldModP=reading,T=T%23,mixed=M,B3=b3%23,B4=b4%23,
                               cycle=U,split=V,swap=W,weight=U-2*V)
    stats=json.loads((ROOT/'audit.json').read_text())
    assert sum(counts.values())==stats['primes']-1
    out={'unramified':sum(counts.values()),'byTrace':dict(counts),
         'B3_zero_mod23':counts[-1]+counts[2], 'B4_zero_mod23':sum(counts.values()),
         'examples':examples}
    (ROOT/'Transport.json').write_text(json.dumps(out,indent=2))
    print(out)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    run()
