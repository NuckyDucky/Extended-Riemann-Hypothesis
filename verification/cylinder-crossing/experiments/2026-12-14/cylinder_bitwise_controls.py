#!/usr/bin/env python3
"""Exact positive/negative controls for the signed binary four-site crossing.
Bitwise expansion of the 2D determinant identity uses N legal terms.
For each omitted term, a 64-word balanced signed witness is constructed.
This is a structured-family test, not a general crossing obstruction.
No third-party packages required.
"""
import argparse,itertools,json
from collections import Counter
from pathlib import Path


def P(x):a,b,c,d=x;return int(a==d and b==c)
def Q(x):a,b,c,d=x;return (b-a)*(d-c)
def Y(x):a,b,c,d=x;return int(a==c and b==d)


def local_contrast(side,which):
    # Toggle opposite sites. Combine two choices of the fixed opposite sites.
    f={}
    for fixed in (0,1):
        multiplier=1 if fixed==0 or which==1 else -1
        for x,y in itertools.product((0,1),repeat=2):
            p=(x,0,y,fixed) if side==0 else (0,x,fixed,y)
            f[p]=multiplier*(-1)**(x+y)
    assert sum(v*P(p) for p,v in f.items())==(2 if which==0 else 0)
    assert sum(v*Q(p) for p,v in f.items())==(2 if which==1 else 0)
    return f


def witness(w,missing):
    assert w>=2
    f={(0,0,0,0):1}
    for bit in range(w):
        which=(missing>>bit)&1
        local=local_contrast(bit,which) if bit<2 else ({(0,0,0,0):1} if not which else {(0,1,0,1):1})
        g={}
        for p,z in f.items():
            for a,c in local.items():
                x=tuple(q+(v<<bit) for q,v in zip(p,a)); assert x not in g
                g[x]=z*c
        f=g
    return f


def mask_data(x,w):
    pm=qm=nm=0
    for bit in range(w):
        v=tuple((a>>bit)&1 for a in x)
        if P(v):pm|=1<<bit
        q=Q(v)
        if q:qm|=1<<bit
        if q<0:nm|=1<<bit
    return pm,qm,nm


def term_eval(pre,s,full):
    p,q,n=pre
    if (s&~q) or ((full^s)&~p):return 0
    return -1 if (s&n).bit_count()%2 else 1


def replay(w,missing,f):
    full=(1<<w)-1
    assert len(f)==64 and max(map(abs,f.values()))==1
    for j in range(4):
        c=Counter()
        for x,v in f.items():c[x[:j]+x[j+1:]]+=v
        assert all(z==0 for z in c.values())
    assert sum(v for x,v in f.items() if Y(x))==4
    pre=[(mask_data(x,w),v) for x,v in f.items()]
    for s in range(1<<w):
        v=sum(c*term_eval(p,s,full) for p,c in pre)
        assert v==(4 if s==missing else 0),(w,missing,s,v)
    return True


def main():
    p=argparse.ArgumentParser();p.add_argument('--max-width',type=int,default=8);p.add_argument('--output',type=Path,default=Path(__file__).with_name('cylinder_bitwise_controls.json'));a=p.parse_args()
    for a0,b0,c0,d0 in itertools.product((0,1),repeat=4):
        x=(a0,b0,c0,d0)
        # Check the four-face realization itself in the two legal width splits.
        p_value=sum(int(a0==y)*int(b0==z)*int(c0==z)*int(d0==y)
                    for z,y in itertools.product((0,1),repeat=2))
        q_value=sum(int(a0==i)*(b0-i)*int(c0==j)*(d0-j)
                    for i,j in itertools.product((0,1),repeat=2))
        assert p_value==P(x) and q_value==Q(x) and Y(x)==p_value+q_value
    out=[]
    for w in range(2,a.max_width+1):
        N=1<<w
        for missing in range(N):replay(w,missing,witness(w,missing))
        # All fixed adjacent parity blocks annihilate any term with Q on bit 0.
        assert sum((-1)**sum(x)*Q(x) for x in itertools.product((0,1),repeat=4))==0
        assert sum((-1)**sum(x)*P(x) for x in itertools.product((0,1),repeat=4))==4
        rec={'w':w,'N':N,'complete_exact_term_count':N,'omission_cases_checked':N,'witness_support':64,'positive_count':32,'negative_count':32,'max_multiplicity':1,'target_difference':4,'all_other_term_readings_zero':True,'all_four_marginals_zero':True,'adjacent_parity_invisible_Q_on_low_bit':True}
        out.append(rec);print(rec,flush=True)
    a.output.write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':main()
