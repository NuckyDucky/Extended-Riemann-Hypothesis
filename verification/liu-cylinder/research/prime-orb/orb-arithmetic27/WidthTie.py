"""One unresolved pair out of 2^81 input words, using 80 fixed coordinates.

The finite proof uses rank and a full-support kernel vector. It does not
enumerate 2^81 inputs. Both matrix products and the two words are checked.
WidthSplice.matrices compares cyclic impulse and recursive evaluation.
"""
from pathlib import Path
from itertools import product
import json
from WidthSplice import rank, mul, times, reduce, I, as_triples, encode_sign, matrices
from WidthDictionary import totals
from WidthProtocol import B, vector, hard

OUT=Path(__file__).with_suffix(".json")


def solve():
    U,V=matrices()
    all_rows=U+V
    w=hard(vector(1))
    assert w==(1,)+(-1,)*80
    measured=mul(all_rows,w)
    allowed=[i for i,t in enumerate(measured) if t==0]
    selected=[allowed[j] for j in rank([all_rows[i] for i in allowed],True)]
    ordinary=[i for i in selected if i<81]
    signed=[i-81 for i in selected if i>=81]
    a=[all_rows[i] for i in selected]
    assert len(ordinary)==53 and len(signed)==27
    assert len(a)==rank(a)==80 and all(x==0 for x in mul(a,w))
    # The kernel is the line {0,w,-w}. For delta = w or -w there is
    # exactly one ordered pair (u,v) of sign words with u-v = delta.
    # Check this one-symbol fact locally. It tensors over all 81 positions.
    for t in (-1,1):
        assert [(i,j) for i,j in product((-1,1),repeat=2) if (i-j-t)%3==0]==[(-t,t)]
    other=tuple(-i for i in w)
    assert mul(a,other)==mul(a,w)
    trial=[]
    for word in (w,other):
        y,z=totals(as_triples(word))
        assert all(y[i]==0 for i in ordinary) and all(z[i]==0 for i in signed)
        assert y+z==mul(all_rows,word)
        trial.append(y[1])
    assert trial==[2,1]
    augmented=a+[U[1]]
    n,det,inverse=reduce(augmented)
    assert n==81 and det and times(augmented,inverse)==times(inverse,augmented)==I
    obj={"order":"zero-based, first all 277 entries below, then all signed 139 entries below",
         "ordinary277":ordinary,"signed139":signed,
         "number_of_sign_words":str(2**81),"number_of_reports":str(2**81-1),
         "common_report":"0"*80,"words":[encode_sign(w),encode_sign(other)],
         "additional_277_index":1,"answers":trial,
         "completion_determinant":det,
         "completion_inverse":["".join(map(str,row)) for row in inverse]}
    print("80 fixed readings, rank",rank(a),"complete determinant",det)
    print("277",ordinary)
    print("139",signed)
    print("input count",2**81,"distinct reports",2**81-1)
    print("only collision",encode_sign(w),"and its negative")
    print("277 coordinate 1 on the two possibilities",trial)
    return obj


def full_ordinary():
    # When Y is fully known, remove one of 27 follow-up coordinates instead.
    # A full-support line among the *first* signs leaves two pairs of complete
    # words. The last sign at the all-zero path can be either + or -.
    U,V=matrices()
    x=vector(1)
    eligible=[i for i,w in enumerate(mul(B,x)) if w==0]
    chosen=[eligible[i] for i in rank([B[j] for j in eligible],True)]
    assert len(chosen)==26 and rank([B[i] for i in chosen])==26
    assert mul(B,x)[0]==2
    output=set()
    for t in (-1,1):
        w, v = hard(x,t), hard(tuple(-a for a in x),t)
        u=U+[V[i] for i in chosen]
        assert mul(u,w)==mul(u,v)
        assert mul((V[0],),w)!=mul((V[0],),v)
        output.add(mul(u,w))
    assert len(output)==2
    print("complete ordinary report plus 26 signed readings leaves exactly two ties")
    print("139",chosen)


if __name__=="__main__":
    import argparse
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="replace the compact proof file")
    args=parser.parse_args()
    obj=solve()
    if args.write:
        OUT.write_text(json.dumps(obj,indent=1)+"\n",encoding="utf8")
    assert json.loads(OUT.read_text(encoding="utf8"))==obj
    full_ordinary()
    print("PASS")
