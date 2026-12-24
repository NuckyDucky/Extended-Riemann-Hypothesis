"""Cube-and-conquer job list: split a mix on the anchor rank rho.
Anchor = H term (3,0) with maximal rank(M) (or V term (0,3) with maximal rank(P) if no H term).
Every solution falls into the case rho = that maximal rank, so running rho in [lo, 8] is complete, where
lo comes from the cut test (rank subadditivity, any field):
  H anchor: 64 <= sum_H rk(M)rk(M') + 16b + 4c + d <= 8*a*rho + 16b + 4c + d
  V anchor: 64 <= sum_V rk(P)rk(Q) + a + 4b + 16c <= 8*d*rho + a + 4b + 16c
usage: python make_rho_jobs.py SOLVER mix1 mix2 ...   (mix as a,b,c,d)"""
import sys, math
solver = sys.argv[1]
for m in sys.argv[2:]:
    a, b, c, d = map(int, m.split(','))
    if a >= 1:
        lo = max(1, math.ceil((64 - 16 * b - 4 * c - d) / (8 * a)))
    elif d >= 1:
        lo = max(1, math.ceil((64 - a - 4 * b - 16 * c) / (8 * d)))
    else:
        raise SystemExit('no H/V anchor')
    for rho in range(8, lo - 1, -1):
        print(f"3 {m} {solver} rho={rho}")
