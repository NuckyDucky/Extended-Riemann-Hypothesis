"""Independent CPU replay of every positive interval record in the public viewer.
No CUDA, no reuse of spire_cpu.strand or the returned period computation.
"""
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import argparse, base64, struct, json, os
import numpy as np
from flint import arb, acb, ctx

SITE = Path(__file__).resolve().parents[2] / "site/widgets/dottie-spire"
xs = np.linspace(0., .14, 2049)
ys = np.linspace(.745, .505, 3512)

def arc(K, n, bits):
    eps = arb(2)**(12-bits)
    z = acb(arb(0,eps),arb(0,eps))
    total = arb(0)
    logK = abs(K).log()
    # Check all intermediate exclusions in order, then check reinjection.
    for j in range(n):
        if j and not (abs(z.real)>eps or abs(z.imag)>eps):
            return False
        if j+1==n:
            return z.real < -bits-20 and total + logK + z.real < 0
        if j+2==n and z.real>700:
            sin,cos = z.imag.sin_cos()
            h = K.real*cos-K.imag*sin
            # exp(a)/10^100 > a + 10^6 + 24596 for a >= 700 and bits <= 24576.
            return h < -arb(1)/10**100 and total+2*logK < 10**6
        if abs(z.real)>max(10000,bits) or not z.is_finite():
            return False
        total += logK+z.real
        z = K*z.exp()
        K = -K
    return False

def verify(row):
    i,j,a,b,p,g = row
    for bits in [192,1152,4096]:
        with ctx.workprec(bits):
            K = acb(float(xs[i]),float(ys[j]))
            if 0.01 < abs(K) < 8 and arc(K,a,bits) and arc(-K,b,bits):
                return bits
    return 0

def records():
    data = (SITE/'arcs.js').read_text().split("'")[1]
    return list(struct.iter_unpack('<6h',base64.b64decode(data,validate=True)))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--examples', action='store_true')
    ap.add_argument('--workers', type=int, default=min(10,os.cpu_count() or 1))
    args=ap.parse_args()
    rows=records()
    if args.examples:
        rows=[r for r in rows if r[:2] in [(115,379),(62,483),(138,967),(26,409),(122,398)]]
        if len(rows)!=5: raise RuntimeError("missing reference points")
    counts={k:0 for k in (192,1152,4096,0)}
    with ProcessPoolExecutor(args.workers) as pool:
        for row,prec in zip(rows,pool.map(verify,rows,chunksize=64)):
            counts[prec]+=1
            if (not prec and counts[0]<6) or args.examples:
                print(row,prec,flush=True)
    print(json.dumps(counts))
    if counts[0]: raise RuntimeError("inconclusive first-return tests")

if __name__=='__main__':main()
