"""Exact finite Prime Orb counts and ordinary-report refinements.

All arithmetic is on the normalized F3 display in the accompanying Lean
files. No arithmetic price is inferred from a numerical simulation.
Use Python 3.10+ with -B and no additional packages.
"""
from itertools import product
from decimal import Decimal, getcontext
from math import comb
from random import Random

from WidthDictionary import TABLES, certify, read, display, tag

getcontext().prec = 50
N = 2**27
H = 2**81
R = 6*7**26

def check(h, message):
    if not h:
        raise AssertionError(message)

def log2(k):
    return Decimal(k).ln()/Decimal(2).ln()

def fibre(j, key):
    groups,keys=TABLES[j]
    return sorted(a for _,a in groups[keys.index(key)])

def local_check():
    # Exhaust all eight possible triples at every position.
    for j in range(27):
        groups,keys=TABLES[j]
        counts=sorted(map(len,groups))
        check(counts==([1]*4+[2]*2 if j==0 else [1]*6+[2]),'multiplicity')
        for triple in product((-1,1), repeat=3):
            opts=fibre(j,tag(j==0,triple))
            check(triple in opts and len(opts)==len({x[0] for x in opts}), 'first-sign completion')
    return certify()

def ordinary(block):
    return tuple(tag(j==0,t) for j,t in enumerate(block))

def split(blocks, M):
    # At each tied triple the row is determined by its first sign.
    # As the sender reads a block it can retain these distinctions.
    keys=tuple(map(ordinary,blocks))
    b=0
    for block,key in zip(blocks,keys,strict=True):
        for j,t in enumerate(block):
            opts=fibre(j,key[j])
            b=b*len(opts)+opts.index(t)
    return keys,divmod(b,M)

def recover(keys,paid,reply,M):
    if not 0<=reply<M or paid<0:
        raise ValueError('Invalid index')
    b=paid*M+reply
    rows=[]
    for key in reversed(keys):
        block=[]
        for j in reversed(range(27)):
            opts=fibre(j,key[j])
            b,r=divmod(b,len(opts))
            block.append(opts[r])
        rows.append(tuple(reversed(block)))
    if b:
        raise ValueError('Index too large for this ordinary answer')
    return tuple(reversed(rows))

def trits(x,n):
    for _ in range(n):
        x,t=divmod(x,3)
        yield t
    if x:
        raise ValueError('Not enough trits')

def bits_to_trits(blocks,n):
    word=0
    for block in blocks:
        for x,_,_ in block:
            word=2*word+(x>0)
    return tuple(trits(word,n))

def trits_to_signs(keys,packet):
    if any(not 0<=t<=2 for t in packet):
        raise ValueError('Invalid trit')
    word=sum(t*3**i for i,t in enumerate(packet))
    result=[]
    for key in reversed(keys):
        block=[]
        for j in reversed(range(27)):
            word,bit=divmod(word,2)
            (row,)=[row for row in fibre(j,key[j]) if row[0]==2*bit-1]
            block.append(row)
        result.append(tuple(reversed(block)))
    if word:
        raise ValueError('Not a sign packet')
    return tuple(reversed(result))

def histogram(r):
    # Coefficients of (4+2t)^r (6+t)^(26r).
    # h[j] counts first answers with exactly 2^j completions.
    h=[0]*(27*r+1)
    for a in range(r+1):
        c=comb(r,a)*4**(r-a)*2**a
        for b in range(26*r+1):
            h[a+b]+=c*comb(26*r,b)*6**(26*r-b)
    check(sum(h)==R**r, 'ordinary image')
    check(sum(a<<j for j,a in enumerate(h))==H**r, 'full image')
    check(sum(j*(a<<j) for j,a in enumerate(h))==7*r*H**r, 'mean uncertainty')
    return h

def total(h,M):
    if M<=0:
        raise ValueError('At least one supplemental message is required')
    return sum(a*((2**j+M-1)//M) for j,a in enumerate(h))

def examples(dual):
    rng=Random(20261228)
    test=tuple(tuple(tuple(rng.choice((-1,1)) for _ in range(3)) for j in range(27)) for i in range(28))
    tied=tuple(tuple((c,-c,-1) if j==0 else (c,c,c)
                    for j,c in enumerate(rng.choices((-1,1),k=27))) for i in range(28))
    for cases in (test, tied):
        keys=tuple(tuple(read(dual,display(b))) for b in cases)
        check(keys==tuple(map(ordinary,cases)), 'actual display readout')
        for m in (1,3**17,32,64,2**27,3**477):
            k,(a,r)=split(cases,m)
            check(keys==k and recover(keys,a,r,m)==cases, 'quotient and offset')
        out=bits_to_trits(cases,477)
        check(trits_to_signs(keys,out)==cases,'477-trit completion')
    check(len(set(display(b) for b in tied))==1,'common hard report')
    print('Two 28-block round trips passed, including 28 blocks with identical ordinary reports.')

def main():
    dual=local_check()
    print('Normalized 81-sign blocks with 27 triples. Base-two logs rounded to 12 decimals.')
    print('Full words',H,'first answers',R,'hard completions',N)
    print(f'First image {log2(R):.12f} joint increment {81-log2(R):.12f} retained flags 27')
    check(2**5*R<H<2**6*R, '5/6 interval')
    check(3**17<N<3**18, '17/18 interval')
    check(3**476 < N**28 < 3**477 and 3**494 < N**29,'grouped threshold')
    print('Joint coding in trits: 1 block needs 18, 28 need 477, 29 need 495.')
    check(N**29 < 3**495,'upper at 29')
    print('r | bits per block sent afterward | log2 of retained count above plain, total | total if plain is free')
    for r in (1,2,4,8,16,28,64):
        hist=histogram(r)
        for b in (5,6):
            m=2**(b*r)
            a=total(hist,m)
            check(max(R**r*m,H**r)<=a*m<=R**r*m+H**r,'retained bounds')
            print(f'{r:2} | {b} | {log2(a)-r*log2(R):.12f} | {r*(27-b)}')
    examples(dual)
    print('PASS')
if __name__=='__main__':
    main()
