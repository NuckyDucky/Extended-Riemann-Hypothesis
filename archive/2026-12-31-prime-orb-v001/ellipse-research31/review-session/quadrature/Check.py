"""After the decoder has run, independently bracket the two targets."""
from pathlib import Path
import json
from flint import arb, acb, ctx

if not __debug__:
    raise RuntimeError("Enable assertions")
ctx.dps = 280
path = Path(__file__).resolve().parent
pi = arb.pi()

def abscissa(t):
    a = t/t.sinh()
    x = t.cosh()*(1-a*a).sqrt()
    return x

def root(n):
    # theta = pi/2 + asin(a), so level/2 = x + asin(a).
    target = pi*(n+1)
    def test(t):
        x = abscissa(t)
        return x+(t/t.sinh()).asin()-target
    lo,hi = arb(1),arb(4)
    assert test(lo)<0 and test(hi)>0
    for _ in range(640):
        mid = (lo+hi)/2
        r = test(mid)
        if r<0:
            lo = mid
        elif r>0:
            hi = mid
        else:
            raise ArithmeticError("undecided level")
    assert test(lo)<0 and test(hi)>0
    t = lo.union(hi)
    z = acb(abscissa(t),t)
    assert z.real>0 and z.imag>0 and z.rad()<arb(10)**-180
    return z

def run():
    models = json.loads((path/"Decoded.json").read_text(encoding="ascii"))
    checks = []
    for n in range(2):
        target = root(n)
        print("Index",n,"reference",target.str(31))
        for m,rows in models.items():
            row = rows[n]
            assert row["index"] == n
            diffs = {}
            for key in ("clean","noisy"):
                val = acb(*row[key]["value"])
                err = abs(val-target)
                assert err < [arb("1.55e-15"),arb("1.38e-8")][n]
                if key == "clean":
                    assert err > 0
                diffs[key] = dict(abs_error=err.str(25),radius=val.rad().str(14))
                print(m,key,err.str(20))
            checks.append(dict(grid=m,index=n,reference=[target.real.str(210),target.imag.str(210)],
                    relative_noise_exponent=row["relative_noise_exponent"],errors=diffs))
    (path/"Errors.json").write_text(json.dumps(checks,indent=2)+"\n",encoding="ascii")
if __name__ == '__main__':
    run()

