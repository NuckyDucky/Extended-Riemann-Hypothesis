# A second bit on the centered scalar grid for d ≥ 4

Written proof and independent finite integer checks. No Lean replay is claimed. The local precedents are DualLong, [the leading-digit draft](OrbDigitSharp29.lean#L53) and [the d = 2 comparison](DigitTwo29.md).

Take \(d=2^a\), \(a\ge2\), \(s=qd+r\), \(0\le r<d\), \(B=2^{q+1}\), \(k=d-1\), \(R=2d-2\). For every integer \(|x|\le 2^s\) there is an integral polynomial of degree at most k with \(P(B)=x\) and, simultaneously for \(|z|\le R\),
\[
 |P(z)| < \frac B4(2d)^k = 2^{q+(a+1)(d-1)-1}.
\]
This halves the previous improved bound, without a change of radix. Ordinary digits suffice for d ≥ 8. At d = 4 use the mixed signed choice below. The node bound even holds for real z. Work with \(|x|\) and negate all coefficients at the end for a negative input.

## Ordinary digits for d ≥ 8

The input ceiling is \(B^d/2^{d-r}\le B^d/2\), so the leading digit is at most B/2. Equality occurs only at the inclusive endpoint for r = d−1 and then every lower digit vanishes. The ordinary expansion therefore gives
\[
 |P(z)|\le (B/2)R^k+(B-1)\sum_{i=0}^{k-1}R^i
 <(B/4)R^k\left(2+\frac4{2d-3}\right).
\]
The first three binomial terms give
\[
 (2d/R)^k=(1+1/k)^k\ge2+\frac{d-2}{2(d-1)}\ge2+\frac4{2d-3}.
\]
The middle extra term is at least 3/7 for d ≥ 8 and the last extra term at most 4/13. A fully centered expansion with coefficients bounded by B/2 also satisfies the same estimate. Its final quotient stays within ±B/2 since the sum of the lower digits has magnitude at most \((B/2)(B^k-1)/(B-1)<B^k\).

## Four digits, including B = 2

Here R = 6 and the goal is 128B. Take
\[
 |x|=Bv+e,\quad 0\le e<B,\qquad
 w=\lceil v/B\rceil,\quad c=v-Bw,\qquad
 A=\lfloor(w+B/2)/B\rfloor,\quad b=w-BA.
\]
Then \(P(z)=e+cz+bz^2+Az^3\) has the required value before sign restoration. Indeed \(0\le v\le B^3/2\) gives \(0\le w\le B^2/2\) since B is even. Hence \(0\le A\le B/2\), \(-B<c\le0\), \(-B/2\le b<B/2\). All digits have modulus strictly below B. No extra coefficient is needed at the top endpoint.

The odd terms have opposite signs for either sign of z. Thus
\[
 |Az^3+cz|\le\max(108B,6B)=108B,\qquad
 |bz^2+e|\le18B+B-1.
\]
The combined height is at most **127B−1**. This works for every s without a special branch.

## Limits of individual digit conventions

* At d = 4 and r ≤ 2, ordinary digits have height at most \(216B/4+43(B-1)<128B\). At r = 3 the endpoint itself costs 108B. All smaller inputs have leading digit ≤ B/2−1 and attain their maximum \(151B-259\) at \(B^4/2-1\). Thus ordinary digits fail precisely for r = 3 and B ≥ 16 among dyadic radices. For example s = 15 gives B = 16 and height 2157 at x = 32767, above 2048.
* Even allowing either sign at ties, the restriction that **every** digit has modulus ≤ B/2 fails uniformly at d = 4. Put \(h=B/2\) and choose the coefficients \((1-h,h-1,1-h,h)\) in ascending order. The value at B lies in \([0,B^4/2]\), so use r = 3. Each of the three low residues is strictly inside the centered interval and therefore forced successively modulo B. The top quotient is then forced as well. At −6 the modulus is \(259h-43>128B\) for B ≥ 32. At B = 32, x = 509393 gives 4101 versus 4096, while the mixed expansion has height 3835. This is an obstruction to a coefficient restriction only.
* If \(B\le R\), the prescribed evaluation point is itself a tested node. For these dyadic radices B ≤ d. For d ≥ 4, \(B^d/2\) divided by the proposed bound is \(2(B/(2d))^{d-1}\le 2^{2-d}\). Thus the input endpoint is compatible with the new bound. Ordinary digits suffice here, including d = 4 where only B = 2,4 occur.

## Checks

Run **python -I -B GeneralDigitHeight29.py** locally. The exact check covered 140,920 signed inputs and 1,726,008 node evaluations in 0.501 seconds. It exhausts all allowed inputs at d = 4, B ≤ 16 and every residue r, and samples through d = 64, B = 128 with all exponent residues. For d = 4 it checks every integer node. For ordinary same-sign digits it checks both endpoints, since the triangle inequality places the maximum at +R. It verifies the forced-residue examples and the ordinary boundary separately. This note makes only a scalar height claim.
