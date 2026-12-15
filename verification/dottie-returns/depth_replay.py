"""Verify the published depth layer directly, without search caches or binary64 orbit guesses."""
import argparse, base64, math, struct, time
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from flint import ctx, acb
from interval_replay import SITE, xs, ys, arc
from slowclock import ball

def records(directory=SITE):
    payload=(directory/'depth.js').read_text(encoding='ascii').split("'")[1]
    return list(struct.iter_unpack('<8hIh',base64.b64decode(payload,validate=True)))

def check(row):
    i,j,s,r,n,t,c,b,p,old=row
    x,y=float(xs[j]),float(ys[i])
    if s:
        with ctx.workprec(160):
            L=acb(x,y)
            if not t or ball((-1 if s==-1 else 1)*L,r,n)!=t:return False
            if s==2:
                return bool(b and ball(-L,r,c)==b and p==r and r%4==0)
    if not s or c:
        if not 192<=b<=24576:return False
        with ctx.workprec(b):
            L=acb(x,y)
            if not 0.01<abs(L)<8:return False
            if not s and r and not arc(L,r,b):return False
            if c and not arc((1 if s==-1 else -1)*L,c,b):return False
    if not r or not c:return p==0
    if r%2==c%2:
        expected=(r if r==c else r+c) if r%2 else math.lcm(r,c)
    else:
        even,odd=(r,c) if c%2 else (c,r)
        expected=even//2 if odd%even==even//2 else even
    return p==expected

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,default=6)
    parser.add_argument('--sample',type=int)
    parser.add_argument('--directory',type=Path,default=SITE)
    args=parser.parse_args()
    rows=records(args.directory)
    if not rows:raise ValueError('empty table')
    prev=(-1,-1)
    for row in rows:
        i,j,s,r,n,t,c,b,p,old=row
        if not (prev<(i,j) and 0<=i<len(ys) and 0<=j<len(xs) and old in (-7,-1,-4)
                and (j or (not s and r==c and p)) and s in (0,-1,1,2)
                and r>=0 and c>=0 and r+c>0 and (old!=-7 or p)
                and (s or n==t==0) and (s!=2 or p==r)):
            raise ValueError(row)
        prev=i,j
    if args.sample:
        import random
        rows=random.Random(20261215).sample(rows,min(args.sample,len(rows)))+[r for r in rows if r[2]==2]
    total=len(rows);t0=time.monotonic()
    print(f'0/{total} | elapsed 0s | calibrating',flush=True)
    with ProcessPoolExecutor(args.workers) as pool:
        for k,(row,ok) in enumerate(zip(rows,pool.map(check,rows,chunksize=48)),1):
            if not ok:raise ValueError(row)
            if k%10000==0 or k==total:
                t=time.monotonic()-t0
                print(f'{k}/{total} | elapsed {t:.1f}s | ETA ~{(total-k)*t/k:.0f}s',flush=True)
    print('PASS depth replay',len(rows),'sampled' if args.sample else 'all')
if __name__=='__main__':main()
