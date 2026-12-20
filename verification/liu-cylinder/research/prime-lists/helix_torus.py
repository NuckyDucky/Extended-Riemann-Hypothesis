"""Independent integer point counts for the crossed turns. Python 3.10+ with NumPy.

Pairs (a,b) represent a + i sqrt(3) b. For this fixed scan, the explicit
size check bounds all intermediate integer products well inside int64.
"""
import numpy as np

from ellipse_replay import check, shells

LIMIT = 2**20


def cube(a, b):
    return a*(a*a-9*b*b), 3*b*(a*a-b*b)


def main():
    A = shells(LIMIT, 1, 6).astype(np.int64)
    B = shells(LIMIT, 2, 3).astype(np.int64)
    D, M = A-B, A+2*B
    check(np.max(np.abs(D)) < 10000, "integer range")
    n = np.arange(1, LIMIT//6+1)
    x, y, z, h = (D[t*n] for t in (1, 2, 3, 6))
    a, b, c, e = 3*x, x+2*y, x+2*z, x+2*y+2*z+4*h
    u, v, w, f = a+e, b-c, a-e, b+c
    check(x*h == y*z, "arithmetic determinant")
    check(a*e == 3*b*c, "quaternion determinant")
    check(3*e-3*(b+c)+a == 12*h, "fourth sample")
    radius = u*u+3*v*v
    check(radius == w*w+3*f*f, "equal radii")
    seed = n.copy()
    i, j = np.zeros_like(n), np.zeros_like(n)
    for p, count in ((2, i), (3, j)):
        while True:
            sel = seed % p == 0
            if not np.any(sel):
                break
            seed[sel] //= p
            count[sel] += 1
    check(M[n] == (i+1)*(j+1)*M[seed], "height")
    check(radius == 16*D[seed]**2, "radius")
    for pair, sign in (((u, v), 1), ((w, f), -1)):
        re, im = cube(*pair)
        check((im == 0) & (re == sign*(4*D[seed])**3), "signed cube")
    for p, direction in ((2, -1), (3, 1)):
        src = n[n*p <= n.size]-1
        dst = p*(src+1)-1
        check(2*u[dst] == -u[src]-3*direction*v[src], "U real")
        check(2*v[dst] == direction*u[src]-v[src], "U imaginary")
        check(2*w[dst] == -w[src]+3*f[src], "V real")
        check(2*f[dst] == -w[src]-f[src], "V imaginary")
    # Normalize by |D(seed)|, retaining the common factor four and the
    # implicit sqrt(3) on the imaginary coordinates. Both reference
    # orbits use the original, independently counted integer pairs.
    live = D[seed] != 0
    den = np.abs(D[seed][live])
    coords = np.column_stack((u, v, w, f))[live]
    check(coords % den[:, None] == 0, "normalization")
    dirs = set(map(tuple, coords // den[:, None]))

    def angles(t):
        points = set()
        for a in range(3):
            for b in range(3):
                row = t*2**a*3**b-1
                pair = np.array([u[row], v[row], w[row], f[row]])
                points.add(tuple(pair // abs(D[seed[row]])))
        return points

    pos, neg = angles(2124), angles(468)
    check(len(pos) == len(neg) == 9 and pos.isdisjoint(neg), "complementary orbits")
    check(pos | neg == dirs and {tuple(-np.array(p)) for p in pos} == neg, "all directions")
    print("Distinct normalized directions", len(dirs))
    t = np.arange(1, LIMIT//36+1)
    for start in (1, 13, 59):
        k = t[36*start*t <= LIMIT]
        check(D[36*start*k] == np.where(k % 6 == 0, D[start*(k//6)], 0),
              "copy with zeros")
    for start in (468, 2124):
        for p in (2, 3):
            m, k = start, 0
            while m <= LIMIT:
                check(A[m] == B[m] == 4*(k+3), "separate walks")
                m *= p
                k += 1
        print(start, "at the crossing", (int(A[6*start]), int(B[6*start])))
    both = (x == 0) & (y == 0) & (z == 0) & (h != 0)
    either = (x == 0) & ((y == 0) | (z == 0)) & (radius > 0)
    print("Starts", len(n), "nonzero", np.count_nonzero(radius))
    print("At least one silent trace on a nonzero orbit", np.count_nonzero(either))
    print("Only the mixed sample survives", np.count_nonzero(both))
    print("Positions checked in the sequence at multiples of 36", len(t))


if __name__ == "__main__":
    main()
