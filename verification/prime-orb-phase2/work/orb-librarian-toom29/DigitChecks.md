# Exact scalar and four-factor checks

Run `python -B DigitChecks.py` from this directory with Python 3.9 or later and assertions enabled. No packages, compiler, network, or input files are needed. The script checks finite examples independently of the Lean source.

The local run took 0.2613 wall seconds. It checked 7,672 scalar cases including 196 signed endpoints and 314,552 integer evaluations. For d from 2 through 8 it exhausts all signed inputs up to 2^s for s from 0 through 8, then samples s = 13, 24, 63, 128, 257. It compares repeated division and Horner evaluation with bit extraction and direct power sums at every integer from −4d through 4d. It also checks the exact value at the radix B.

## Cancellation and the sample count

For d = 3, s = 8, B = 8, sum the products of these four-entry rows.

| First | Second | Third | Fourth |
|---:|---:|---:|---:|
| 65 | 66 | 67 | 68 |
| −64 | 66 | 67 | 68 |
| 64 | 64 | 64 | 64 |

The first two degree-eight products cancel down to degree six. The third preserves the full degree. The result is z^8 + (z²+2)(z²+3)(z²+4). At the nine consecutive nodes −4 through 4 it gives 72376, 8277, 592, 61, 24, 61, 592, 8277, 72376. The eighth forward difference is 8!. Exact Newton evaluation at 8 gives 17,077,912, also the direct signed sum.

With only −4 through 3 the monic product of the eight factors (z−t) vanishes on the sample and equals 19,958,400 at 8. Adding that product leaves these samples unchanged. This shows ambiguity for arbitrary polynomials of degree at most eight. It makes no lower-bound claim for the constrained digit family.

## Written bounds for a variable integer radius R ≥ 0

For the existing sign-magnitude digits, the triangle inequality gives (B−1) times the sum of R^j for 0 ≤ j < d. The binomial theorem bounds that sum by (1+R)^(d−1). Thus one may use the extra exponent (d−1) ceil(log₂(1+R)), or the easier R(d−1) from the draft's Horner lemma.

A different digit choice saves another factor. Since s < md, |x| ≤ B^d/2. Choose the low d−1 residues symmetrically modulo even B in [−B/2,B/2), taking the exact quotient each time. Their weighted sum has magnitude at most (B/2)(B^(d−1)−1)/(B−1) < B^(d−1). The remaining integral top digit therefore has magnitude strictly below B/2+1, hence at most B/2. The resulting polynomial is bounded by (B/2) times the same geometric sum. For R ≥ 2 this is at most B R^(d−1), so the extra exponent (d−1) ceil(log₂ R) suffices. For R = 0 use B/2, and for R = 1 use dB/2. This balanced variant is a written estimate only. The script exercises the original digits.
