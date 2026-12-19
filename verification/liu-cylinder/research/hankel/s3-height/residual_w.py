"""A coefficient-norm estimate using the residual of the positive rational model.

All polynomials below contain balls for exact real coefficients. The factor
product in the denominator is P0 P1 I (the logarithmic derivative counts I twice).
"""
from math import factorial
from flint import arb, arb_mat, arb_poly
from finite_w import stencil


def strong(p, start=0):
    return sum(((j+1)*abs(p[j]) for j in range(start, len(p))), arb(0))


def margin(p, first):
    return abs(p[0])-sum(((1+arb(j)/first)*abs(p[j])
                           for j in range(1, len(p))), arb(0))


def product_error(a, b, c, e, f, g):
    # Three-factor telescoping product, using upper bounds on all three tails.
    return e*(b+f)*(c+g)+a*f*(c+g)+a*b*g


def rational_model(a, r):
    """Last column of the positive shift, followed by the inverse recurrence."""
    if len(a) != 2*r:
        raise ValueError("expected exactly two moments per dimension")
    G = arb_mat([[a[i+j] for j in range(r)] for i in range(r)])
    rhs = arb_mat([[a[i+r]] for i in range(r)])
    last = G.solve(rhs)
    if not all((G*last)[j, 0].overlaps(rhs[j, 0]) for j in range(r)):
        raise ArithmeticError("shift column could not be enclosed")
    Q = arb_poly([arb(1)]+[-last[r-1-j, 0] for j in range(r)])
    V = arb_poly((Q*arb_poly(a)).coeffs()[:r])
    return V, Q


def residual_bound(Y, factors):
    """Bound sum (k+1)|a_k-b_k| without composing ill-conditioned matrix powers."""
    r, K = 33, 70
    if len(factors) != 3 or any(len(v) != K for v in factors) or Y.prec != K-1:
        raise ValueError("expected the original 70-coefficient model")
    V, Q = rational_model(stencil(Y, 2*r), r)
    p, h, i = polys = tuple(arb_poly(x) for x in factors)
    product = p*h*i
    log_num = -(p.derivative()*h*i + p*h.derivative()*i + 2*p*h*i.derivative())
    z = arb_poly([0, 1])
    stencil_rev = arb_poly([-9, 13, -arb(25)/4, 1])
    correction = arb_poly((stencil_rev*arb_poly([Y[k] for k in range(3)])).coeffs()[:3])
    U = stencil_rev*Q
    W = Q*correction + z**3*V
    residual = U*log_num-W*product
    # The exact residual vanishes in orders 0,...,68 by the Gram shift identity.
    # Up to this order the derivative of the 70-term Taylor polynomial is exact.
    first = 2*r+3
    if not all(0 in residual[k] for k in range(first)):
        raise ArithmeticError("low-order residual check failed")
    finite = strong(residual, first)

    bounds = (1+4104*factorial(16), 4*8**17*factorial(16), 4*factorial(32))
    tails = [2*arb(b)*(K+1)**2/1024**K for b in bounds]
    norms = [strong(x) for x in polys]
    primes = [strong(x.derivative()) for x in polys]
    loss = arb(0)
    for j, mult in enumerate((1, 1, 2)):
        v = norms.copy()
        v[j] = primes[j]
        loss += mult*product_error(*v, *tails)
    omitted = strong(U)*loss+strong(W)*product_error(*norms, *tails)

    weight = 2*r+1
    margins = [margin(x, weight)-tail for x, tail in zip(polys, tails)]
    margins.append(margin(Q, weight))
    denominator = arb(1)
    for t in margins:
        if not t > 0:
            raise ArithmeticError("unresolved denominator margin")
        denominator *= t
    total = (finite+omitted)/denominator
    print("denominator margins", *(v.str(10) for v in margins))
    print("weighted polynomial residual", finite.str(10), "tail", omitted.str(10))
    print("weighted error bound", total.str(10))
    if not total*10**167 < 2:
        raise ArithmeticError("insufficient weighted residual estimate")
    return total
