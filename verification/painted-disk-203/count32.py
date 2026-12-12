"""Independent argument-principle and critical-line count in a unit height slab."""

import argparse
import json
from pathlib import Path

from flint import acb, arb, ctx

from field_check_sextic_203 import GammaSum, forms, rational_midpoint, theta_tail


HERE = Path(__file__).resolve().parent
AMPLIFY = 10**21
DEGREE, NODES = 56, 128
GRID = 2**72


def model_on_slab(upper_height=32, *, wide=False):
    """Approximate 10^21 C(c+z) on the radius-3/4 disk, or radius 13/8 for exterior contours."""
    ctx.prec = 320
    c = acb(arb(1)/2, arb(2*upper_height-1)/2)
    if wide:
        radius, sampling_radius, degree, nodes = arb(13)/8, 2, 128, 256
    else:
        radius, sampling_radius, degree, nodes = arb(3)/4, 1, DEGREE, NODES
    alpha = 2 * arb.pi() / arb(23).sqrt()
    sums = GammaSum(alpha, forms(), theta_tail(alpha))
    roots = [(2*arb.pi()*acb(0, 1)*j/nodes).exp() for j in range(nodes)]
    values = [AMPLIFY*sums.factors(c+sampling_radius*u)[1] for u in roots]
    coefficients = []
    rounding = arb(0)
    for k in range(degree+1):
        coefficient = sum((v*roots[(-j*k) % nodes] for j,v in enumerate(values)), acb(0))/(nodes*sampling_radius**k)
        rounded = rational_midpoint(coefficient, 2**100)
        coefficients.append(rounded)
        rounding += abs(coefficient-rounded)*radius**k
    # On |z|<=4 the unscaled folded integrand is bounded by t^4 times
    # sum 48*n*exp(-alpha*n*t), t>=1. Its integral <= 48*65/(e-1)<4096.
    # On either sampling circle, the normalized k-th DFT coefficient aliases
    # Taylor coefficients k+j*nodes with weight sampling_radius**(j*nodes).
    outer = arb(4)
    big = AMPLIFY*4096
    alias = (sampling_radius/outer)**nodes
    ratio = radius/outer
    error = (rounding + big*(alias/(1-alias) + ratio**(degree+1))/(1-ratio)).upper()
    if not error < arb('1e-15'):
        raise ArithmeticError(f'Taylor model remainder too large: {error}')
    lipschitz = sum((k*abs(a)*radius**(k-1) for k,a in enumerate(coefficients) if k),arb(0)).upper()
    return coefficients, error, lipschitz


def count_slab(upper_height):
    coefficients, error, lipschitz = model_on_slab(upper_height)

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

    # Relative to the slab center, these are the corners of the positively
    # oriented boundary with 0 <= Re(w) <= 1.
    corners = [acb(x,y)/2 for x,y in [(-1,-1),(1,-1),(1,1),(-1,1),(-1,-1)]]
    for z0,z1 in zip(corners, corners[1:]):
        cover(z0,z1,node(z0),node(z1))

    def sign(t):
        # The two folded powers are conjugate at 1/2+it. C is real there.
        value = model(acb(0,t-arb(2*upper_height-1)/2)).real
        if value > error:
            return 1
        if value < -error:
            return -1
        raise ArithmeticError('Unresolved critical-line sign')

    partition = [arb(upper_height-1) + arb(j)/32 for j in range(33)]
    signs = [sign(t) for t in partition]
    roots = []
    for j, (left_sign, right_sign) in enumerate(zip(signs, signs[1:])):
        if left_sign == right_sign:
            continue
        lower, upper = partition[j:j+2]
        denominator = 32
        for _ in range(32):
            mid = (lower+upper)/2
            if sign(mid) == left_sign:
                lower = mid
            else:
                upper = mid
            denominator *= 2
        roots.append({'signs':[left_sign,right_sign],
                      'numerators':[int((v*denominator).unique_fmpz()) for v in (lower,upper)],
                      'denominator':denominator})
    if len(roots) != winding:
        raise ArithmeticError(f'{len(roots)} distinct sign changes; rectangle count {winding}')
    return {'rectangle': {'real':[0,1],'imaginary':[upper_height-1,upper_height]}, 'class_factor_scale':str(AMPLIFY),
            'model_radius':'3/4', 'model_degree':DEGREE, 'dft_nodes':NODES,
            'uniform_scaled_model_error_below':'1/10^15', 'certified_boundary_segments':edges,
            'scaled_boundary_clearance_above':str(int((min_clearance.lower()*10**6).floor().unique_fmpz()))+'/1000000',
            'winding_count_with_multiplicity':winding, 'critical_line_root_brackets':roots,
            'reflected_increment':2*winding}


def count():
    # Preserve the original height-32 certificate schema for past replays.
    result = count_slab(32)
    root, = result.pop('critical_line_root_brackets')
    result['critical_line_signs'] = root['signs']
    result['root_height_bracket_numerators'] = root['numerators']
    result['root_height_bracket_denominator'] = root['denominator']
    result['class_factor_count_through_abs_height_32'] = 42+result['reflected_increment']
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = count()
    if args.check and result != json.loads((HERE/'count32.json').read_text()):
        raise SystemExit('Rerun differs from saved census')
    print(json.dumps(result, indent=2))
