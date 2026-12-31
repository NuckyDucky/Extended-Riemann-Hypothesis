"""Complex relative input disks. Mellin values from Extend.py and Around.py."""
from pathlib import Path
from flint import arb, acb, ctx
from Decode import decode
from Check import root
import json
if not __debug__:
    raise RuntimeError("Enable assertions")
ctx.dps = 345
path = Path(__file__).resolve().parent
records = json.loads((path/"Samples480.json").read_text(encoding="ascii"))
F = {d["T"]:acb(*d["value"]) for d in records["readings"]}
assert set(F) == set(range(141,147))|set(range(200,213))
assert all(z.rad() < abs(z)*arb(10)**(-93) for z in F.values())
near = json.loads((path/"Samples350.json").read_text(encoding="ascii"))
for row in near["readings"]:
    T = row["T"]
    z = acb(*row["value"])
    if T in F:
        assert z.contains(F[T])
    else:
        F[T] = z

def threshold(z):
    # Use the rationalized smaller square-root difference.
    q = (1-1/z).sqrt(analytic=True)
    assert q.real > 0
    return 1/(abs(z)*abs(1+q)*(1+abs(q)))

def display(x):
    return x.str(22)

def condition(N,p):
    eps = arb(10)**-p
    vals = [F[N+k] for k in range(4)]
    print("N",N,"p",p)
    result = decode(vals,1)
    estimate = acb(*result["value"])
    ref = root(1)
    bias = abs(estimate-ref)
    def coeff(k):
        prod = vals[k]*vals[k+2]
        det = prod-vals[k+1]*vals[k+1]
        assert abs(det)>0
        return prod/det
    a,b = coeff(0),coeff(1)
    last = abs(b)*eps
    assert last>0
    # Three entries with alternating perturbations. W = 2*b-1.
    # d = -1/(W + W*sqrt(1 - 1/W**2)) solves 1+2W*d+d*d=0.
    w = 2*b-1
    d = -1/(w+w*(1-1/(w*w)).sqrt(analytic=True))
    assert abs(d)>0 and abs(w*d)>0
    assert (1+2*w*d+d*d).contains(0)
    cancel = abs(d)/eps
    E = [abs(z)+abs(1-z) for z in [a,b]]
    B = [(2*eps+eps**2)*z for z in E]
    data = dict(N=N,p=p,bias=display(bias),last_gain=display(last),
      alternating_cancel_fraction=display(cancel),block0_upper=display(B[0]),
      block1_upper=display(B[1]),clean=result)
    exact0,exact1 = threshold(a)/eps,threshold(b)/eps
    assert exact1<exact0
    assert exact1.lower()<cancel.upper()
    if p==40:
        if N<206:
            assert exact1>1
        else:
            assert exact1<1 and cancel<1
        if N<209:
            assert last<1
        else:
            assert last>1
    data.update(block0_threshold_fraction=display(exact0),block1_threshold_fraction=display(exact1))
    print("bias",display(bias),"last gain",display(last),"cancellation fraction",display(cancel))
    # Bounds for the full four-disk error, restricted to the regular region.
    if all(x < 1 for x in B):
        margin = arb.pi()-abs(acb(*result["log_argument"]).arg())-sum(x.asin() for x in B)-2*eps.asin()
        assert margin > 0
        data["principal_margin"] = display(margin)
        if N > 203:
            return data
        g = [1-a,b-2*(1-a)-1,2*(1-b)-a,b]
        L = eps*sum(abs(z) for z in g)
        Q = sum(x*eps**2 for x in E)+sum(z*z/(2*(1-z)) for z in B)+eps**2/(1-eps)
        D = (L+Q)/2
        linear = bias+abs(estimate)*L/2
        err = abs(estimate)*(Q/2+D*D*D.exp()/2)
        lo,hi = linear-err,linear+err
        data.update(max_lower=display(lo),max_upper=display(hi),linear=display(linear),
          nonlinear_error=display(err),principal_margin=display(margin))
        print("full-disk worst error",display(lo),display(hi))
        if N == 142 and p==40:
            assert hi < arb("1.567e-11")
    return data

rows = [condition(N,40) for N in [*range(135,149),*range(200,210)]]
local = [d for d in rows if 135<=d["N"]<=148]
best = next(d for d in local if d["N"]==141)
assert all(arb(d["max_lower"])>arb(best["max_upper"]) for d in local if d is not best)
rows.append(condition(200,80))
(path/"Condition.json").write_text(json.dumps(rows,indent=2)+"\n",encoding="ascii")

