"""Reproduce both interval experiments, then check the rounded web display."""
import argparse, json
from interval_replay import SITE
from orbit_paint import paint32, logabs, require, f, word
from sirius_orbits import sirius_check
from flint import ctx, arb

def summary(x):
    require(x.rad()<arb('1e-20'),'wide display interval')
    return float(format(f(x),'.11g'))

def vector(row):
    return [summary(a) for a in row]

def records(bits):
    with ctx.workprec(bits):
        table=paint32(bits)
        rows=[]
        for row in table:
            t=row['t']
            z=row['spec']
            # Compute logs without casting the enormous complex sum to FP64.
            size=logabs(z)
            require(size.rad()<arb('1e-16'),'spectral accuracy')
            require(arb('305017960')<size<arb('305017961') if t==0 else size<10,
                    'extreme response')
            rows.append(dict(shift=t,forward=summary(row['h']),reverse=summary(row['rev']),
                             logMoment=round(f(size),7),mean=vector(row['mean']),
                             points=[vector(w) for w in row['vec']]))
        return rows

def study():
    rows=records(1152)
    other=records(1536)
    require(rows==other,'increase precision for the 32-cycle comparison')
    with ctx.workprec(640):
        s=sirius_check()
        label=dict(sink='95 · scalar sink',source='19 · scalar source',
                   cap='190 · paired sink',pairedSource='19 · paired source')
        def track(k):
            a=s[k]
            return dict(label=label[k],forward=summary(word(a)),reverse=summary(word(a[::-1])),
                        points=[vector(p) for p in a])
        data=dict(cycles=rows,sirius={k:track(k) for k in label},
                  gains=vector(s['gain']),sourceGains=vector(s['repel']),
                  visits=[vector(r) for r in s['visits']])
    return 'const study='+json.dumps(data,separators=(',',':'),ensure_ascii=False)+';\n'

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--generate',action='store_true')
    args=parser.parse_args()
    dest=SITE/'paint'/'study.js'
    result=study()
    if args.generate:
        dest.write_bytes(result.encode('utf8'))
    require(dest.read_text('utf8')==result,'web data mismatch')
    print('PASS interval paint, 64 directed signatures, Sirius, spectral samples and web table')
