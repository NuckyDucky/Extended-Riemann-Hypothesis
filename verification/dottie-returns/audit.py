"""Bind the published binary point table to an exact Lean arithmetic test."""
from pathlib import Path
from math import gcd
import argparse,base64,collections,hashlib,json,struct

HERE=Path(__file__).resolve().parent
SITE=HERE.parents[1]/'site/widgets/dottie-spire'

def check(condition, message):
    if not condition: raise ValueError(message)

def make():
    text=(SITE/'arcs.js').read_text().strip()
    check(text.startswith("const arcData='") and text.endswith("';"),"bad record wrapper")
    raw=base64.b64decode(text.split("'")[1],validate=True)
    rows=list(struct.iter_unpack("<6h",raw))
    seen=set()
    freq=collections.Counter()
    conflicts=[]
    equiv=collections.defaultdict(set)
    covered=amber=gpu=0
    for col,row,a,b,p,original in rows:
        check(0<=col<=2048 and 0<=row<3512 and (col,row) not in seen,"bad grid index")
        seen.add((col,row))
        check(1<=a<=129 and 1<=b<=129 and p>0 and (original==-6 or original>0),"bad return")
        if not col: check(a==b,"centerline asymmetry")
        freq[a,b,p]+=1
        equiv[p].add(tuple(sorted((a,b))))
        w=1 if col==0 else 2
        covered+=w
        if original==-6: amber+=w
        else:
            gpu+=w
            if original!=p: conflicts.extend([(col,row,original,p)]*w)
    by_index={(i,j):(a,b,p) for i,j,a,b,p,_ in rows}
    for index,expected in {(138,967):(46,84,1932), (122,398):(92,84,1932),
                           (115,379):(128,64,128), (62,483):(80,126,5040), (26,409):(128,17,128)}.items():
        check(by_index.get(index)==expected, "incorrect viewer landmark")
    info=dict(checked=covered,amber=amber,crosscheck=gpu,disagreement=len(conflicts),max_period=max(equiv))
    check(info==json.loads((SITE/'first-returns.json').read_text()),"count mismatch")
    print(len(rows),'stored samples,',len(freq),'clock rows,',covered,'including reflection')
    print('Distinct periods',len(equiv),'with multiple unordered decompositions',
          sum(len(v)>1 for v in equiv.values()))
    print('Most decompositions',max((len(v),k) for k,v in equiv.items()))
    print('Period 1932',sorted(equiv[1932]))
    print('Conflicts (column offset, row, FP64, interval)',sorted(set(conflicts)))
    even=collections.defaultdict(set)
    for a,b,p in freq:
        if a%2==b%2==0: even[p].add(tuple(sorted((a,b))))
    print('Even paths',len(even),'periods,',sum(len(v)>1 for v in even.values()),'with multiple unordered pairs')
    print('Period 120',sorted(even[120]))
    splits=[gcd(a//2,b//2) for pairs in even.values() for a,b in pairs if a!=b]
    summary=(len(splits),sum(s>1 for s in splits),max(splits))
    print('Unequal pairs, split pairs, most orbits',summary)
    check(summary==(693,273,32),'phase counts changed')
    result=['import Spire','','-- Generated from the six signed little-endian 16-bit fields per record of arcs.js.',
            '-- SHA256 (decoded records) '+hashlib.sha256(raw).hexdigest(),
            'namespace Dottie.Sample','set_option maxRecDepth 4000','set_option maxHeartbeats 3000000',
            'def valid (t : ℕ × ℕ × ℕ) : Bool :=',
            '  decide (clock t.1 t.2.1 = t.2.2 ∧ clock t.2.1 t.1 = t.2.2)','']
    keys=sorted(freq)
    groups=[]
    for i in range(0,len(keys),50):
        name='batch'+str(i//50)
        groups.append(name)
        result.append('def '+name+' : List (ℕ × ℕ × ℕ) := [')
        result.append(',\n'.join('  ('+str(a)+','+str(b)+','+str(p)+')' for a,b,p in keys[i:i+50])+']')
        result.append('theorem '+name+'_ok : '+name+'.all valid = true := by decide +kernel')
    result.extend(['','theorem all_records :','    '+' ∧\n    '.join(n+'.all valid = true' for n in groups)+' :=',
                   '  ⟨'+', '.join(n+'_ok' for n in groups)+'⟩','end Dottie.Sample',''])
    return '\n'.join(result)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--generate',action='store_true')
    args=ap.parse_args()
    lean=make()
    path=HERE/'Sample.lean'
    if args.generate:path.write_bytes(lean.encode())
    else:check(path.read_text('utf8')==lean,'Sample.lean differs from published data')
