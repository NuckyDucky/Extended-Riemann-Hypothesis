# Four offsets and a one-bit comparison at each shell position

**Written theorem.** Here is a pointwise sufficient test for the original [cofinal area condition](../../../../liu-cylinder/LiuFrequency.lean#L98). In fact it is equivalent, with the same order of quantifiers.

Fix \(0<\kappa<1/2\), a positive width parameter \(\delta\), \(U>0\), and put \(V=(1+\delta)U,\ H=V-U,\ B=e^{\kappa U}\). As in [AffineProbe](AffineProbe.md), let \(q\) be the first prime at least \(8H\sqrt V e^{V/4}\). Choose four residues \(a,b,c,d\) modulo \(q\). For each \(0\le i<q\), set
\[
j_i=(ai+b)\bmod q,\quad k_i=(ci+d)\bmod q,\qquad
u_i=U+H(iq+j_i)/q^2 .
\]
Keep the quadruple if all \(q\) answers to the following question are yes.
\[
\boxed{\quad H g(u_i)< B(1+k_i)\quad}
\]
The positions and thresholds are fixed before the signal is consulted. The signed signal is the [unaltered historical shell](../../../../liu-cylinder/LiuFrequency.lean#L12). No sign fitting, value summation, or knowledge of how far a passing value is below its threshold is needed in this test.

Let \(P_B\) denote the fraction of kept quadruples. The original Test holds **if and only if**, for every \(0<\kappa<1/2\), there exists a fixed \(\delta>0\) and arbitrarily large \(U\) at which
\[
P_B\ge e^{-\kappa U}.
\]
One may replace the right side by \(1/2\), or even require a fraction tending to one at these starts. The result does not supply such starts for the actual data.

## Proof

Write \(A\) for the original positive area and let \(\mu,G\) be the mesh mean and negative half moment from [the comparison proof](AffineProbe.md#proof-of-the-comparison). For any \(B\ge1\) and fixed \(\delta>0\) at late enough starts,
\[
P_B\ge 1-(A+1)/B,\qquad P_B^2(1+A)\le144 B.
\]
To see this, freeze the first two offsets and use the uniform finite average over the last two. Put \(w_i=H g(u_i)_+\), \(Z=q^{-1}\sum w_i\). The thresholds are positive. The probability of failing comparison \(i\) is therefore
\[
p_i=\min(1,\lfloor w_i/B\rfloor/q).
\]
Boundary equality is a failure, as required by the strict inequality. The union bound gives conditional survival at least \(1-\sum p_i\ge1-Z/B\). Average over the position offsets to get \(1-\mu/B\ge1-(A+1)/B\).

For the upper bound, a value \(w_i\ge qB\) makes survival impossible. Otherwise \(\lambda=\sum p_i\ge Z/B-1\). The failure indicators are pairwise independent because any two different positions prescribe exactly one pair \((c,d)\) for their two threshold residues. Their sum \(N\) thus has \(\mathbb E N^2\le\lambda^2+\lambda\). Cauchy–Schwarz applied to \(N\mathbf1_{N>0}\) gives \(\Pr(N=0)\le1/(1+\lambda)\), also true for \(\lambda=0\). Hence the conditional survival is at most \(1\) for \(Z<B\) and at most \(B/Z\) for \(Z\ge B\). Both bounds imply
\[
\Pr(N=0)\le\sqrt{2B/(1+Z)}.
\]
Average over \(a,b\) to obtain \(P_B\le\sqrt{2B} G\). The window comparison \((1+A)/72\le G^{-2}\) proves the claim.

If the original area is subexponential on the prescribed cofinal windows, use its cap at \(\kappa/2\) for the forward direction. Then the kept fraction tends to one. In the converse direction, a fraction \(e^{-\kappa U}\) gives \(1+A\le144 e^{3\kappa U}\). Use the passing-fraction hypothesis with one quarter of the desired exponent. The fixed constants are absorbed at large \(U\) before choosing the cofinal start.

**One integer per window.** Let \(B_*\) be the least power of two \(\ge1\) for which at least half the quadruples pass. The fractions are monotone in \(B\). Taking the first dyadic threshold at or above \(2(1+A)\), then using the reverse inequality at \(B_*\), gives
\[
(1+A)/576\le B_*\le4(1+A).
\]
Thus the dyadic index alone gives the window log growth rate up to an additive \(O(1/U)\). All comparisons at a fixed threshold are binary. This index is a description of the observable, with no assertion that computing it is cheap.

## Precision and scope

An absolute uncertainty of one in \(H g(u_i)\) is harmless at the level of the criterion. More generally suppose the reported comparison is correct whenever the distance to its threshold is greater than \(B/2\). The kept fraction lies between the exact fractions with thresholds scaled by \(1/2\) and \(2\). The same two estimates, applied at \(B/2\) and \(2B\) once \(B\ge2\), prove the same equivalence. Thus interval comparisons can be used without resolving arbitrarily close equalities.

The list length is \(q=e^{V/4}\) times a polynomial factor for fixed width. The four offsets use \(O(V)\) bits to specify one list. These are counts of queries to the original shell. They do not bound the cost of evaluating a shell, or the cost of establishing a lower bound on the fraction over all \(q^4\) quadruples. The [artificial pulse construction](AffineLimits.md) defeats any strictly smaller exponential rate in this affine family under the indicated mesh regime. On lists missing every pulse the possible residuals are \(O(HV e^{-U/2})\), so all their comparisons pass. This makes the failure of the smaller family explicit.

[CheckAffine.py](CheckAffine.py) verifies pairwise incidence and the threshold inequalities by exact counting on eight arrays at each of five small prime sizes. The log records 8,320 conditional threshold counts in total. These are finite checks. The general four-offset argument above is written and uses the [Lean-checked reciprocal and variance lemmas](AffineProbe.lean#L32).
