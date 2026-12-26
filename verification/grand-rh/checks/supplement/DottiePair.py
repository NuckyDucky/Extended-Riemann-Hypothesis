"""Dottie spectral samples at the first positive slope tie. Python + python-flint."""
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve()
import flint
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Assertions are part of the numerical checks. Do not use -O.")
ctx.prec = 544
PI = arb.pi()
I = acb(0, 1)
H = arb(1) / 4
J_VALUES = [20, 32, 50, 80, 100, 128]
OFFSETS = ["-0.05", "-0.001", "0", "0.001", "0.05"]
N = 32
# Bounds for the table, checked on balls. Floats in console output are for display only.
CHECKS = {
    20:  ("6.43e-7",  "0.00776", "0.0197", "2.35e-2"),
    32:  ("1.21e-8",  "0.00799", "0.0185", "1.16e-3"),
    50:  ("3.01e-11", "0.00566", "0.0152", "1.31e-5"),
    80:  ("1.38e-15", "0.00473", "0.0128", "7.75e-9"),
    100: ("1.77e-18", "0.00643", "0.0158", "5.50e-11"),
    128: ("1.59e-22", "0.00929", "0.0285", "5.38e-14")
}


def bracket(f, lo, hi, steps):
    lo, hi = arb(lo), arb(hi)
    assert f(lo) < 0 and f(hi) > 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        v = f(mid)
        if v > 0:
            hi = mid
        elif v < 0:
            lo = mid
        else:
            raise ArithmeticError("An interval crossed a bisection sign decision")
    return lo.union(hi)


def modes(q, nterms, steps):
    """Principal exponents B_n=2 log(u_n/d) for the upper-half-plane roots."""
    a = q.sqrt()
    assert arb("0.12") < q < arb("0.14")
    assert a.asin() + (1 - q).sqrt() / a < PI
    d = bracket(lambda x: a * x - x.cos(), 0, PI / 2, steps)
    B = []
    for n in range(1, nterms + 1):
        def difference(y):
            r = a * y / y.sinh()
            return r.asin() + y.cosh() * (1 - r*r).sqrt() / a - n*PI
        y = bracket(difference, arb(1)/2**24, 10, steps)
        x = n*PI - (a*y / y.sinh()).asin()
        u = acb(x, y)
        assert abs(u.cos() - (-1)**n * a*u).contains(0)
        B.append(2 * (u / d).log())
        if n == 2:
            assert y * y.tanh() > 1
    return d, B


def tie_function(q):
    _, (B1, B2) = modes(q, 2, 428)
    return (B1 / B2).imag


def samples(d, B, s):
    """Compute five independent spectral sums minus one, including both signs."""
    out, bounds = [], []
    X = arb(len(B)) + arb(1)/2
    for k in range(5):
        w = s + k*H
        assert w.real > 1 and w.imag > 0
        value = sum(((-w*b).exp() + (-w*b.conjugate()).exp() for b in B), acb(0))
        # For n > N, |u_n| >= (n-1/2) pi and theta_n <= theta_N.
        power = 2 * w.real
        bound = (2 * (w.imag * B[-1].imag).exp() *
                 (d / (PI * X))**power * (1 + X / (power-1)))
        assert 0 < bound < arb("1e-12")
        eps = arb(0, bound.upper())
        out.append(value + acb(eps, eps))
        bounds.append(bound)
    return out, bounds


def fit(m):
    """All predictors see the first four samples only."""
    a0, a1, a2, a3 = m
    D = a0*a2 - a1*a1
    assert abs(D) > arb("0.01") and abs(a2) > arb("0.001")
    S = (a0*a3 - a1*a2) / D
    P = (a1*a3 - a2*a2) / D
    disc = (S*S - 4*P).sqrt()
    z1, z2 = (S+disc)/2, (S-disc)/2
    assert z1.real > z2.real > 0
    B1, B2 = -z1.log()/H, -z2.log()/H
    a = (a1 - z2*a0) / (z1-z2)
    b = a0 - a
    ls = sum(m[k].conjugate()*m[k+1] for k in range(3)) / sum(abs(m[k])**2 for k in range(3))
    return dict(D=D, pair=S*a3 - P*a2, trailing=a3*a3/a2, least_squares=ls*a3,
                B1=B1, B2=B2, a=a, b=b)


def re75(x):
    text = x.mid().str(75, radius=False)
    assert abs(x-arb(text)) < arb("1e-70")
    return text


def complex75(z):
    return [re75(z.real), re75(z.imag)]


def box(z):
    return [z.real.str(75), z.imag.str(75)]


def run(qstar, j, offset):
    q = qstar + arb(offset)/j
    d, B = modes(q, N, 314)
    s = (2*j+1)*PI*I / B[1]
    m, tail = samples(d, B, s)
    assert all(abs(v) < 4 for v in m[:3])
    f = fit(m[:4])
    residual = m[4] - f["pair"]
    det3 = (m[0]*m[2]*m[4] - m[0]*m[3]**2 - m[1]**2*m[4] +
            2*m[1]*m[2]*m[3] - m[2]**3)
    assert (f["D"] * residual - det3).contains(0)
    z1, z2, z3 = [(-H*w).exp() for w in B[:3]]
    a, b, c = [(-s*w).exp() for w in B[:3]]
    assert (b + 1).contains(0)
    fingerprint = c * (z3-z1)**2 * (z3-z2)**2
    delta = abs(residual/fingerprint - 1)
    err = abs(residual)
    last = abs(m[4]-f["trailing"])
    ls = abs(m[4]-f["least_squares"])
    measured = (f["B1"]/f["B2"]).imag
    actual = (B[0]/B[1]).imag
    if offset != "0":
        assert actual * arb(offset) > 0
    else:
        assert actual.contains(0)
    sign_ok = (offset != "0" and measured * arb(offset) > 0)
    assert err > 0 and last > err and ls > err
    record = dict(j=j, offset=offset, sigma=s.real.str(12), det2_abs=abs(f["D"]).str(12),
                  tail_upper_at_k0=tail[0].str(12), two_mode_error=err.str(12),
                  one_mode_last_error=last.str(12), one_mode_ls_error=ls.str(12),
                  fingerprint_relative_error=delta.str(12),
                  exponent_errors=[abs(f["B1"]-B[0]).str(12), abs(f["B2"]-B[1]).str(12)],
                  slope_ratio_imag=actual.str(12), fitted_ratio_imag=measured.str(12),
                  slope_sign_recovered=sign_ok if offset != "0" else None)
    inputs = None
    if j in (20, 50, 100) and abs(arb(offset)) < arb("0.002") and offset != "0":
        inputs = dict(j=j, offset=offset, q=re75(q), B1=complex75(B[0]), B2=complex75(B[1]),
                      s=complex75(s), a=complex75(a), b=complex75(b),
                      m=[box(t) for t in m], fit_from_m0_to_m3={k:box(v) for k,v in f.items()})
    return record, inputs, [abs(f["D"]), err, last, ls, delta, tail[0]]


def main():
    qstar = bracket(tie_function, ".1274807322947558", ".1274807322947561", 328)
    print("tie", qstar.str(80), flush=True)
    _, B = modes(qstar, 4, 314)
    rates = [-2*PI*(z/B[1]).imag for z in
             (B[2], B[3], B[0].conjugate(), B[1].conjugate(), B[2].conjugate())]
    assert arb("0.33290") < rates[0] < arb("0.33291")
    assert arb("0.58038") < rates[1] < arb("0.58039")
    assert all(v > arb("0.9") for v in rates[2:])
    assert rates[1] - rates[0] > arb("0.24747")
    data = dict(flint=flint.__version__, precision_bits=ctx.prec, j_values=J_VALUES,
                offsets=OFFSETS, q_star=qstar.str(80), h="1/4", retained_pairs=N,
                source_sha256=hashlib.sha256(HERE.read_bytes()).hexdigest(),
                rates_at_tie_upper3_upper4_lower123=[v.str(25) for v in rates],
                checked_table_pair_last_ls_fingerprint=CHECKS, phase_inputs=[], results=[])
    for j in J_VALUES:
        test = []
        for offset in OFFSETS:
            row, inputs, stats = run(qstar, j, offset)
            det, err, last, ls, fp, tail = stats
            a, b, c, d = map(arb, CHECKS[j])
            assert det > arb("0.021") and tail < arb("1.23e-18")
            assert err < a and last > b and ls > c and fp < d
            assert offset == "0" or row["slope_sign_recovered"]
            data["results"].append(row)
            if inputs is not None:
                data["phase_inputs"].append(inputs)
            test.append(stats)
        print(j, "min |D|, max pair, min last, min LS, max fingerprint error, max tail",
              *[str(fn(float(y[i]) for y in test)) for i,fn in
                enumerate((min,max,min,min,max,max))], flush=True)
    assert len(data["phase_inputs"]) == 6
    # Deliberately closer after inspecting the j=20 fit at the tie.
    stress, _, _ = run(qstar, 20, "-0.0001")
    assert arb(stress["slope_ratio_imag"]) < 0 < arb(stress["fitted_ratio_imag"])
    assert arb(stress["two_mode_error"]) < arb("6e-7")
    data["near_tie_stress"] = stress
    HERE.with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")


if __name__ == "__main__":
    main()
