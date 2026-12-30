# Independent review of the ellipse visits

I checked [HelixFaults](../unexpected/HelixFaults.md), [HelixForward](../unexpected/HelixForward.md), [HelixSums](../unexpected/HelixSums.md), [HelixSparse](../unexpected/HelixSparse.md), [PrimeTrade](../unexpected/PrimeTrade.md) and [ShiftRing](../unexpected/ShiftRing.md). I read the [mark equations](../../../../liu-cylinder/research/hankel/HelixMarks.lean), [trace model](../../../../liu-cylinder/research/hankel/HelixAllTraces.lean), [cover argument](../../../../liu-cylinder/research/hankel/HelixCover.lean), [binary criterion](../../../../liu-cylinder/research/hankel/HelixBinaryExact.lean) and [grid law](../../../../liu-cylinder/research/hankel/HelixCorners.lean). The written claims check in their stated models. I reran the three integer scripts with assertions enabled. Outputs matched Faults, Forward and Aggregate. This was a source and mathematical review with no new Lean build.

## Fixed and adaptive visits

* The cover proof correctly chooses the lifts before any puncturing. The binary family retains density at each surviving row and all directed witnesses after deleting \(q-1\) rows. The deletion antichain for \(q=2\) needs both directed inequalities and at least two axes, as used. In the Hadamard characterization subtracting the projection onto constants gives the stated strict inequality if either sum is nonzero. Equality of the Gram bounds forces antipodes and orthogonality. The exceptional-row argument continues to work with only one unmarked axis by the trivial bound. The small-dimensional tests compare the actual realized profiles and allow repetitions.
* In the forward decoder, rounding \(F\) has error at most \(12(6/R+(20(m+2)+56)/R^2)<1/2\). Rounding the code after recovering the scale has the stated smaller bound. The two and three factors occupy disjoint bit positions. Invalid counts must retain their invalid symbol in the majority tally even when the fallback profile is used for motion. With \(b\) wrong-profile reports and \(n\ge2e+2\) non-erased visits, at least \(n-1-2b\ge2(e-b)+1\) usable colors remain, enough for strict majority. The adversarial lower bound splits a common adaptive transcript and handles coincident points.
* For general half-height \(N\), when all coordinates differ and there is just one, unequal profiles have different scales. With at least two differing coordinates and equal scales, the coefficient missing a single variable is nonconstant in the remaining variables, so adding the fixed signed difference cannot destroy the comparison. When a common coordinate exists it exceeds \(8N\). Counting only displacements on differing coordinates is therefore sufficient. The arbitrary-height lower bound uses a prime factor congruent to two, which need not be two itself.

## Mixtures and shifts

* The downward-closed mass and periodic spaces follow by the two separate triangular expansions. They intersect trivially on the full infinite grid. In binary coordinates the inclusion matrix modulo two gives an odd determinant on every principal set. On a fiber where the binary sum is zero, replacing one exponent one by two gives \(3A(1)\), while replacing zero by three gives \(3(A(1)-A(0))\). This explains the exceptional empty overlap when \(L\ge d\). Positivity alone leaves the adaptive dimension lower bound in force via a small perturbation of a strictly positive basis combination.
* For sparse mixtures, separating the constant on the whole-turn phase uses \(d>K\), where evaluation at the all-minus-one point kills every mass polynomial. The finite determinant product gives common probes, and the profile downsets can be read from the mass only under nonnegativity. The binary periodic normalization indeed removes unchanged coordinates. The signed two-copy family has at most two outputs per query including phases with one or more twos. The random rank growth and its union bound hold uniformly in real coefficients.

* In the rectangle for the two-start collision, a nonzero product of binary differences requires weight two on the four chosen axes. The multiplier \(2^{|v|}-4(-1)^{|v|}\) then vanishes. The direct count at \(116\) gives \(30\ne34\), in agreement with the log. In the unrestricted mixture dictionary the missing-pair monomial fixes the unoriented edge total, and the missing-singleton monomials then give all outdegrees. Integral triangle elimination with a fixed vertex works.
* In the shift ring, the monic quartic makes \(X_1\) a unit, allowing monic quadratic division in every other variable. The free rank is \(2^{d+1}\). The natural map into \(R/I\oplus R/J\) has cokernel \(R/(I+J)\cong (R/J)/3(R/J)\). Hence it is injective on the free quotient by the proposed recurrences, since the ranks agree. Its index \(3^{2^d}\) cancels the denominator in the Hankel determinant computation on both sides. This gives \(|\det H_A|=8^{2^d}\) and \(|\det H_B|=4^{2^d}\). The retained pair syzygies in the last section give exactly \((\mathbf Z/3)^{(d-1)2^d}\). The finite shift-basis computation and the integral product-ideal calculation agree.

## Smaller starting exponents from the full box of displacements

Fix positive half-height \(N\), let \(K=\Omega(N)\ge2\) count its prime factors with multiplicity, and take \(d\ge1,\ m\ge1\). The simultaneous profile decoder of [HelixForward](../unexpected/HelixForward.md) can use maximum starting exponent
\[
 O_N\!\left(d^{K-1/2}(m+1)^K\log^{\,2K-2}(2d(m+1))\right).
\]
In particular at \(N=6\) one can take the smaller of this and the explicit \(O((m+1)d^2)\) bound. This improves the exponent of \(d\) for fixed fault count. The new construction uses a finite search. It keeps the forward protocol and the stronger requirement that the profile be identifiable at **every** allowed displacement.

Write \(b_i=1+j_i^0+r_i,\ 0\le r_i\le m\), and \(h_i=x_i-1\). The unsigned term of \(3f\) is
\[
 C_x\prod_i(b_i+h_i),\qquad C_x=2N/\prod_i x_i.
\]
Here \(0\le h_i<N\), at most \(K\) are nonzero and \(C_x\) is an integer. The signed term costs at most \(4N\) in absolute value. For now let \(d>2K\) and arrange all \(b_i\) inside \([B,2B]\). For \(B\) large enough depending only on \(N\), distinct \(C_x\) already distinguish the unsigned masses by division through by \(\prod_i b_i\). Indeed each normalized unsigned mass differs from \(C_x\) by \(O_N(B^{-1})\). Every two profiles also have at least one common coordinate, so any nonzero mass difference has magnitude at least \(B>8N\). It suffices to avoid exact relations
\[
 \prod_{i\in I}\frac{b_i+h_i}{b_i+h'_i}=1,\qquad
 h_i\ne h'_i,\quad 1\le |I|\le 2K.
\]
Every such relation contains one minimal under inclusion.

For fixed shifts and size \(j=1\) there is no relation. For \(j=2\) there are \(O(B)\) ordered pairs because each fraction is injective in its own variable. For \(3\le j\le2K\), fix the first \(j-2\) integers. Let \(U,V\) be the corresponding products in the numerator and denominator. Minimality gives \(U\ne V\). The last two entries \(x,y\) satisfy \(U(x+a)(y+b)=V(x+c)(y+d')\), so
\[
 ((U-V)x+Ua-Vc)((U-V)y+Ub-Vd')=UV(a-c)(b-d').
\]
The right side is nonzero. There are at most \(O_N(\tau(UV))\) possibilities, with \(\tau\) the positive divisor count. Summing by submultiplicativity gives
\[
 O_N\!\left(B^{j-2}\log^{2j-4}(2B)\right)
\]
ordered tuples. In detail, for distinct shifts \(h,h'\) one has
\[
 \sum_{B\le z\le2B}\tau(z+h)\tau(z+h')\ll_N B\log^2(2B).
\]
Pair the divisors of each number around its square root and count pairs \(a,b\le\sqrt{2B+N}\) dividing \(z+h,z+h'\) respectively. Their gcd divides \(h-h'\), so the simultaneous congruences have at most \(NB/(ab)+1\) solutions in the interval. Summing proves the estimate.

Place \(M\gg B/(m+1)\) disjoint intervals of \(m+1\) consecutive integers in \([B,2B]\). Their first elements can be chosen congruent to one modulo three. Sample \(2d\) of the intervals uniformly without replacement. A forbidden tuple with entries in \(j\) distinct intervals survives with probability at most \((2d/M)^j\), and other tuples do not count. The expected number of minimal obstructions is bounded by
\[
 O_N\!\left(
 \frac{d^2(m+1)^2}{B}
 +\sum_{j=3}^{2K}\frac{d^j(m+1)^j\log^{\,2j-4}(2B)}{B^2}
 \right).
\]
Taking \(B\) to be a sufficiently large constant times the displayed target makes this less than \(d\). The constant absorbs the logarithm of itself. Remove one interval per obstruction from a successful sample and retain any \(d\) survivors. Their left endpoints are the \(1+j_i^0\).

For \(1\le d\le2K\), take \(R=C_N(m+1)\) and choose \(1+j_i^0=R/(N+1)^i+O(1)\) congruent to one modulo three. Uniformly in the allowed box,
\[
 \frac{3f}{\prod_i b_i}
 =C_x\left(1+\frac1R\sum_i h_i(N+1)^i+
               O_N((m+1)/R^2)\right)+O_N(R^{-d}).
\]
First round to \(C_x\), which already identifies the profile when \(d=1\). For \(d\ge2\), divide by \(C_x\), subtract one and multiply by \(R\), then round to the integer positional code. Both roundings are valid for sufficiently large \(C_N\). This completes the bound in all dimensions.
