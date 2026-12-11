"""Independent argument-principle count of the class-factor zeros at heights 31 to 32."""

import argparse
import json
from pathlib import Path

from flint import acb, arb, ctx

from field_check_sextic_203 import GammaSum, forms, rational_midpoint, theta_tail


HERE = Path(__file__).resolve().parent
AMPLIFY = 10**21
DEGREE, NODES = 56, 128
GRID = 2**72


def model_on_slab():
    """Approximate 10^21 C(c+z) for |z|<=3/4 by a rational polynomial."""
    ctx.prec = 320
    c = acb(arb(1)/2, arb(63)/2)
    radius = arb(3)/4
    alpha = 2 * arb.pi() / arb(23).sqrt()
    sums = GammaSum(alpha, forms(), theta_tail(alpha))
    roots = [(2*arb.pi()*acb(0, 1)*j/NODES).exp() for j in range(NODES)]
    values = [AMPLIFY*sums.factors(c+u)[1] for u in roots]
    coefficients = []
    rounding = arb(0)
    for k in range(DEGREE+1):
        coefficient = sum((v*roots[(-j*k) % NODES] for j,v in enumerate(values)), acb(0))/NODES
        rounded = rational_midpoint(coefficient, 2**100)
        coefficients.append(rounded)
        rounding += abs(coefficient-rounded)*radius**k
    # On |z|<=4 the unscaled folded integrand is bounded by t^4 times
    # sum 48*n*exp(-alpha*n*t), t>=1. Its integral <= 48*65/(e-1)<4096.
    # The DFT on radius one aliases Taylor coefficients k+j*N into k.
    outer = arb(4)
    big = AMPLIFY*4096
    alias = (1/outer)**NODES
    ratio = radius/outer
    error = (rounding + big*(alias/(1-alias) + ratio**(DEGREE+1))/(1-ratio)).upper()
    if not error < arb('1e-15'):
        raise ArithmeticError(f'Taylor model remainder too large: {error}')
    lipschitz = sum((k*abs(a)*radius**(k-1) for k,a in enumerate(coefficients) if k),arb(0)).upper()
    return coefficients, error, lipschitz


def count():
    coefficients, error, lipschitz = model_on_slab()

    def model(z):
        value = acb(0)
        for a in reversed(coefficients):
            value = value*z+a
        return value

    def node(z):
        p = model(z)
        v = rational_midpoint(p, GRID)
        vertex = tuple(int((part*GRID).unique_fmpz()) for part in (v.real, v.imag))
        return p, v, vertex

    # The signed winding is computed on exact integer vertices. Each piece of
    # the true curve and its polygon chord lie in one convex disk missing zero.
    # Straight-line interpolation thus preserves their winding about zero.
    edges = 0
    winding = 0
    min_clearance = None

    def cover(z0, z1, left, right, depth=0):
        nonlocal edges, winding, min_clearance
        p0, v0, (x0,y0) = left
        _, v1, (x1,y1) = right
        curve_distance = error + abs(p0-v0) + lipschitz*abs(z1-z0)
        clearance = abs(v0)-curve_distance.max(abs(v1-v0))
        if clearance > 0:
            min_clearance = clearance if min_clearance is None else min_clearance.min(clearance)
            edges += 1
            det = x0*y1-x1*y0
            if y0 <= 0 < y1 and det > 0:
                winding += 1
            if y1 <= 0 < y0 and det < 0:
                winding -= 1
            return
        if depth >= 30:
            raise ArithmeticError('Contour touches zero or subdivision needs refining')
        mid = (z0+z1)/2
        middle = node(mid)
        cover(z0, mid, left, middle, depth+1)
        cover(mid, z1, middle, right, depth+1)

    # In offsets about c=1/2+31.5i, these are the four corners of the
    # counterclockwise boundary of 0<=Re(w)<=1, 31<=Im(w)<=32.
    corners = [acb(x,y)/2 for x,y in [(-1,-1),(1,-1),(1,1),(-1,1),(-1,-1)]]
    for z0,z1 in zip(corners, corners[1:]):
        cover(z0,z1,node(z0),node(z1))

    def sign(t):
        # The two folded powers are conjugate at 1/2+it. C is real there.
        value = model(acb(0,t-arb(63)/2)).real
        if value > error:
            return 1
        if value < -error:
            return -1
        raise ArithmeticError('Unresolved critical-line sign')

    lower, upper = arb(998)/32, arb(999)/32
    left_sign, right_sign = sign(lower), sign(upper)
    if left_sign == right_sign or winding != 1:
        raise ArithmeticError(f'Line signs {left_sign}, {right_sign}; rectangle count {winding}')
    denominator = 32
    for _ in range(32):
        mid = (lower+upper)/2
        if sign(mid) == left_sign:
            lower = mid
        else:
            upper = mid
        denominator *= 2
    return {'rectangle': {'real':[0,1],'imaginary':[31,32]}, 'class_factor_scale':str(AMPLIFY),
            'model_radius':'3/4', 'model_degree':DEGREE, 'dft_nodes':NODES,
            'uniform_scaled_model_error_below':'1/10^15', 'certified_boundary_segments':edges,
            'scaled_boundary_clearance_above':str(int((min_clearance.lower()*10**6).floor().unique_fmpz()))+'/1000000',
            'winding_count_with_multiplicity':winding, 'critical_line_signs':[left_sign,right_sign],
            'root_height_bracket_numerators':[int((v*denominator).unique_fmpz()) for v in (lower,upper)],
            'root_height_bracket_denominator':denominator, 'reflected_increment':2,
            'class_factor_count_through_abs_height_32':42+2*winding}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = count()
    if args.check and result != json.loads((HERE/'count32.json').read_text()):
        raise SystemExit('Rerun differs from saved census')
    print(json.dumps(result, indent=2))
