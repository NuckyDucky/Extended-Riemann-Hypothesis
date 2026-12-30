# A bounded test for the positive area on the original shell

**GOOD NEWS.** The all-probes cap in [LiuFrequency](../../../../liu-cylinder/LiuFrequency.lean#L98) is equivalent to a lower bound on an average of numbers between zero and one. It is also equivalent to having a prescribed small fraction of short lists pass an upper bound. The lists read the same original shell. A list uses \(e^{V/4}\) times a polynomial in \(V\) point values on \([U,V]\). No marks or independent rotations of the primes are introduced.

[OneBit](OneBit.md) reduces the observation further to four offsets and binary comparisons. Its least dyadic threshold at which half the lists pass approximates \(1+A\) within fixed factors. [AffineLimits](AffineLimits.md) gives two different sharpness statements.

This concerns the cofinal area criterion only. The comparison below does not establish the required lower bound on the bounded statistic for the actual arithmetic data.

## The list and the test

Take \(V=(1+\delta)U\) with \(\delta>0\) fixed and \(U\) sufficiently large. Use exactly [the historical shell](../../../../liu-cylinder/LiuFrequency.lean#L12)
\[
g(u)=e^{-u/2}\sum_{e^u/2\le p<e^u} c_p,\qquad
|c_p|\le16\log p,\qquad
A=\int_U^V g(u)_+\,du.
\]
The historical coefficients are \(0,8\log p,-16\log p\). Its [area theorem](../../../../liu-cylinder/LiuFrequency.lean#L32) identifies \(A\) with `closedPrimeArea`. The [matrix discussion](../../../../liu-cylinder/Cylinder.md#L80) uses an adaptive sign on every cell, while [Depth §5](../../../../liu-cylinder/Depth.md#L59) gives a sufficient pointwise bound on every shell. We use neither assumption.

Let \(H=V-U\), and choose the first prime \(q\ge8H\sqrt V\,e^{V/4}\). For large \(U\), doubling the threshold plus two suffices by the [elementary count](Records.md#elementary-lower-count). Arrange \(q^2\) equally spaced left-endpoint values in chronological order as a square,
\[
b_{ij}=H\,g\big(U+H(iq+j)/q^2\big)_+,\qquad 0\le i,j<q .
\]
With each ordered pair \(a,b\in\{0,\ldots,q-1\}\) associate one list. Pick one point in each consecutive block, at the residue \(j=(a i+b)\bmod q\). Put
\[
Z_{ab}=q^{-1}\sum_i b_{i,(ai+b)\bmod q},
\qquad G=q^{-2}\sum_{a,b}(1+Z_{ab})^{-1/2}.
\]
These are finite deterministic formulas. Sampling a uniform list below is just another way to write a finite average.

**Window comparison.** For each fixed positive width parameter and all sufficiently late starts,
\[
\boxed{\quad (1+A)/72\ \le\ G^{-2}\ \le\ 2(1+A).\quad}
\]
Consequently the following have exactly the same cofinal quantifiers and are equivalent.

* The original [Test](../../../../liu-cylinder/LiuFrequency.lean#L98).
* For each \(0<\kappa<1/2\) there is a fixed \(\delta>0\) and arbitrarily large \(U\) with \(G\ge e^{-\kappa U/2}\).
* For each such \(\kappa\) there is a fixed \(\delta>0\) and arbitrarily large \(U\) with at least an \(e^{-\kappa U}\) fraction of the lists satisfying \(Z_{ab}\le e^{\kappa U}\).

For the last implication toward the area bound, such a fraction gives \(G\ge e^{-\kappa U}/\sqrt{1+e^{\kappa U}}\). Apply the comparison with a smaller \(\kappa\), for example one quarter of the desired exponent. Conversely if \(A\) satisfies the original cap at half the desired exponent, the population mean is at most \(1+A\) by the mesh bound below. Markov's inequality shows that a fraction tending to one passes. The choice of \(\delta\) always precedes the cofinal starts. One cannot choose the window after choosing the list.

## Proof of the comparison

**1. Adjacent mesh values differ by at most one.** For \(U\le u\le v\le V\), the upper and lower boundaries together move past at most \(3e^v(v-u)/2+2\) integers, by counting the two translated half-open intervals. The common normalization changes by \(1-e^{-(v-u)/2}\le(v-u)/2\), and \(|g(u)|\le16V e^{u/2}\). Hence
\[
|g(v)-g(u)|\le32V\big(e^{V/2}|v-u|+e^{-U/2}\big).
\]
This also bounds positive-part differences. After multiplying by \(H\), a mesh step costs at most \(1/2+32HV e^{-U/2}\le1\) eventually. Thus \(\mu=q^{-2}\sum b_{ij}\) differs from \(A\) by at most one. In particular, a jump exactly at a grid endpoint is covered. The crude bound gives \(M=\max b_{ij}\le16HV e^{V/2}\le q^2\) eventually.

**2. A peak forces nearby mass.** A nonnegative list of length \(N\) with adjacent changes at most one and maximum \(M\le N\) has sum at least \(M^2/2\). Sort the distances of the list positions from one maximizing index. The \(k\)-th distance starting at \(k=0\) is at most \(k\). The sorted values in that order are bounded below by \((M-k)_+\), whose sum dominates the triangle integral. Consequently \(M\le q\sqrt{2\mu}\). This is the source of the quarter exponent.

**3. Two offsets suffice.** Under the uniform pair \((a,b)\), each chosen entry is uniform in its own block. For any two distinct blocks \(i,k\), the prescribed positions \(j,l\) occur for exactly one pair, since the equation \(a(i-k)=j-l\bmod q\) has a unique solution. Thus the centered block contributions are pairwise orthogonal. The list has mean \(\mu\) and
\[
\mathop{\mathrm{Var}}\nolimits Z\le q^{-2}\sum_i\mathbb E b_{i,(ai+b)\bmod q}^2
\le M\mu/q\le2(1+\mu)^{3/2}.
\]
Only this second-moment calculation uses the auxiliary uniform choice. The original signal remains fixed.

**4. The negative half moment.** Put \(t=\sqrt{1+\mu}\), \(z=\sqrt{1+Z}\). For \(t,z\ge1\),
\[
3t^2-z^2\le2t^3/z,\qquad
t^4/z\le2t^3+2(z^2-t^2)^2 .
\]
The first follows from \((z-t)^2(z+2t)\ge0\). For the second, split at \(2z=t\). Above that threshold the first term suffices, and below it \((t^2-z^2)^2\ge9t^4/16\). Averaging gives \(1\le tG\le6\). Since \(1+\mu\) and \(1+A\) differ by a factor at most two, this proves the displayed comparison.

The upper bound on \(G\) is the useful direction when a lower bound on \(G\) is available. Averaging all \(q^2\) lists may cost more than directly summing the mesh. This is a change in the form of the needed estimate, without a claim of lower total running time.

## A simpler test by translation

The [smoothing caution](../../../../liu-cylinder/GaussianReview.md#L140) concerns fixed smoothing in the logarithmic coordinate. Use \(t=e^{u/2}\) instead. For \(t\) large and \(|r|\le1\), the same boundary count gives
\[
|g(2\log(t+r))-g(2\log t)|=O(1+\log t)
\]
uniformly, since the log distance is at most \(4/t\), and the exponential factor in the local bound is at most \(t+1\). One can average the signed signal over any fixed probability kernel on these shifts before taking the positive part. One can also read only the integer part of \(t\), hence only endpoints at squares in the original \(x=e^u\) coordinate. In either case the integrated absolute error is \(O(H(1+V))\), preserving the cofinal zero-exponent test in both directions. For square samples the exact integration weights are the lengths of \([U,V]\cap[2\log m,2\log(m+1))\). This needs about \(e^{V/2}\) samples near the top of a long window. [Sharpness](AffineLimits.md) distinguishes the cost of deterministic positive-part queries from the size of one list in the bounded test.

## Verification

The [Lean file](AffineProbe.lean) imports LiuFrequency. [reciprocal](AffineProbe.lean#L32) proves the finite negative half moment estimate given the displayed mean and variance. [diagonal_sum and variance](AffineProbe.lean#L49) give the second moment bound for orthogonal centered blocks with contributions in \([0,2t]\), applied here to \(b_{ij}/q\). [compare](AffineProbe.lean#L119) proves the exact transfer to the original Test for any eventually comparable cost, applied here with \(G^{-2}\). The mesh estimate, peak lemma, pairwise orthogonality of the affine positions, instantiation of these finite lemmas, and sharpness are written arguments. The [local Lean 4.37.0 log](../../../reports/orb-phase2-29/unexpected/AffineProbe.log) lists propext, Classical.choice and Quot.sound. No separate replay of imports was run.

The MCP release snapshot gave source previews for this module. I checked the release and revision-work sources by digest (both begin 6800bc4d). The ordered pinned library paths include L37/day19/unified20/lib, containing the historical LiuFrequency and MinimalCompositumClosedWindows objects with SHA-256 prefixes fb2eeb5f and bf130a24. Both shared file identity with the historical object list's files and L37/current19/lib. The historical theorem list and replay log document the older environment. The new check verifies the actual local application. I used Night prior, MCP source and type search, history, structural search and equivalents as discovery aids. This is not a historical priority claim.
