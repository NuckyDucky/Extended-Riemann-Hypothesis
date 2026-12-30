"""Numerical illustration for HeightSupport.md. No random samples or fitted constants."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from functools import lru_cache
import json

getcontext().prec = 54
ZERO, ONE = D(0), D(1)
EPS = D("1e-14")
LOG2 = D(2).ln()
E = D(1).exp()
PI = D("3.1415926535897932384626433832795028841971693993751")
SIGMA = D(4)/9


def log2(x):
    return x.ln()/LOG2


def coefficient_law(H):
    # At t=2 the maximand apart from a constant is y sum exp(-j^2 y).
    # y >= 1 decreases. 0 < y < 1/8 gives <= sqrt(pi / 32) < 1/e.
    assert (PI / 32).sqrt() < 1/E
    J = min(H, 20) if H is not None else 20
    js = tuple(D(j*j) for j in range(1, J+1))

    @lru_cache(None)
    def jets(x):
        z = [(-j*x).exp() for j in js]
        return x*sum(z), sum((1-j*x)*a for j,a in zip(js,z))

    # Bound absolute second derivative on the whole interval [1/8,1].
    M = sum(j*(2+j)*(-j/8).exp() for j in js)
    stack = [(ONE/8,ONE)]
    lower, where = jets(ONE)[0], ONE
    visits = 0
    while stack:
        a,b = stack.pop()
        visits += 1
        m, d = (a+b)/2, (b-a)/2
        f, df = jets(m)
        if f > lower:
            lower, where = f, m
        if f + abs(df)*d + M*d*d/2 > lower + EPS:
            stack.extend([(a,m),(m,b)])
    tail = ZERO if H == J else (D(-441)/8).exp() / (1-(D(-43)/8).exp())
    # The truncation and subdivision errors are bounded analytically.
    # The decimal operations themselves are high precision numerical evaluations.
    lo = log2(2*E*lower)
    hi = log2(2*E*(lower+EPS+tail))
    assert hi-lo < D("1e-12")
    phi = (lo+hi)/2
    a = log2(SIGMA*PI.sqrt())
    return dict(H=H if H else "unbounded", phi_bits=float(phi),
                extra_saving_vs_ternary=float((phi-1)/6),
                correction_n_over_w=float((a-(log2(2*E)+phi)/2)/3),
                y_sample=float(where), subdivisions=visits,
                estimated_analytic_width=float(hi-lo))


def main():
    table = [coefficient_law(h) for h in (1,2,3,4,None)]
    assert abs(table[0]["phi_bits"]-1) < 1e-12
    assert table[1]["extra_saving_vs_ternary"] > float(log2(1+D(-3).exp())/6)
    print(json.dumps(dict(
        label="Numerical constants for r=n and w growing",
        menu_base=float(SIGMA*PI.sqrt()),
        one_cell_probability_two_columns=float(1-(-D(81)/(32*PI)).exp()),
        signed=table),indent=2))


if __name__ == "__main__":
    main()
