# Which additional observations recover the labels?

The [all-scales obstruction](Gaussian.md) concerns binary labels attached to individual primes. All results here concern the information in those labels and the required measurement access. No arithmetic distribution of a particular label is assumed.

**For a selected prime, keep the two adjacent even factorial rows before averaging.** With the original logarithmic mark, a bounded contrast has a sharp gap of \(1/4\), independent of the prime and of the window width. For a known template, one correlation *at the same prime before summing* suffices to detect the nearly complementary assignments. For arbitrary inputs, a deterministic procedure that reads each dyadic band separately and retains only polynomially many **total bits per band** in its logarithmic index cannot answer every possible row query chosen after storage. The budget includes the retained adaptive record. A predetermined target can be stored directly. The [companion proof](Records.md) gives the lower bound and a randomized alternative.

| Access retained | Result | Accuracy assumption |
|---|---|---|
| One selected adjacent logarithmic contrast on an odd-prime set | Recover its target label | Absolute error \(<1/8\) in the bounded contrast |
| Two early dyadic rows | Recover any chosen mark | Per-row absolute error \(\epsilon\) costs at most \(2\epsilon\) |
| One same-prime sign correlation with a known template | Measure the weighted disagreement proportion exactly | Constant precision for a constant proportion |
| \(d\) known basis masks for a rank-\(d\) template list | Separate candidates at weighted disagreement \(\eta\) | Normalized per-measurement error \(<\eta/d\) |
| Only the smoothed Gaussian totals | Exact reconstruction uses real-scale jumps | The sharp obstruction in [Gaussian.md](Gaussian.md) still applies |

Here precision means accuracy of the specified observation. Exact factorial objects can themselves be large. The results supply no polynomial-time way to materialize those objects. A bounded adjacent difference and two separate rounded large totals have different error models.

## One bounded observation, no band partition

**Lean checked.** Let \(S\) be any finite set of odd primes carrying bit one. Let \(C_n=\binom{2n}{n}\) and use the [existing decoded row](../../../../liu-cylinder/LiuAverageRows.lean#L247) at nonzero Dottie height with marks \(\log q\). For \(p=2n+1\) prime set
\[
I(m)=\sum_{q\in S}v_q(m)\log q,\qquad
D=I(C_{n+1})-I(C_n),\qquad Z=\frac{e^D-1}{e^D+1}.
\]
The central-binomial recurrence \((n+1)C_{n+1}=2pC_n\) gives
\[
D=\mathbf 1_{p\in S}\log p-I(n+1),\qquad 0\le I(n+1)\le\log(n+1).
\]
For a zero bit, \(Z\le0\). For a one bit and \(p\ge5\), \(e^D\ge2p/(p+1)\ge5/3\). At \(p=3\), oddness gives \(I(2)=0\). Thus a one bit always gives \(Z\ge1/4\). The example \(S=\{3,5\}, p=5\) attains equality. The empty set gives zero. Comparing to \(1/8\) is stable at absolute error strictly below \(1/8\).

See [contrast](../../../../orb-cylinder/proofs/Unbanded.lean#L59), [gap](../../../../orb-cylinder/proofs/Unbanded.lean#L75), [bounded detector and sharpness](../../../../orb-cylinder/proofs/Unbanded.lean#L118) and the [Lean log](../../../reports/orb-phase2-29/unexpected/Unbanded.log). For separate measurements of \(I(C_n)\), each error below \(\log(5/3)/4\) suffices by the triangle inequality. Since \(0\le I(C_n)\le\log C_n\le n\log4\), this uses \(O(\log p)=O(T)\) integer bits and constant fractional precision for a selected window prime. Keeping the original factor of order \(1/p\) on each mark would lose the constant gap. This additional log row is available only if the marking can be changed before smoothing.

## The early dyadic rows

**Lean checked.** Fix \(P\subset(X,2X]\) prime, \(X\ge2\). For any real marks \(x_q\) and \(0\le n\le X\),
\[
R_x(n)=\sum_{q\in P}x_q v_q(C_n)=\sum_{\substack{q\in P\\q\le 2n}} x_q .
\]
Indeed \(n<q\) implies \(2n<2q\le q^2\). The [original carry identity](../../../../liu-cylinder/LiuAveragePhase.lean#L107) is just a step function here. Thus \(R_x(X)=\sum x_q\), and \(R_x(n+1)-R_x(n)=x_p\) when \(p=2n+1\in P\). Row errors add. See [early, full, isolate and robust](../../../../orb-cylinder/proofs/EarlyBand.lean#L20).

The earlier [parity step](../../../../liu-cylinder/LiuParity.lean#L58) uses the odd input \(p\) itself and its predecessor. The present comparison uses the **even** factorial inputs \(p-1,p+1\) that occur in the decoded central-binomial sequence. [upper_half](../../../../liu-cylinder/LiuAverageFactorial.lean#L43) already uses the top-half carry in an upper estimate. The band condition here makes the entire row an exact prefix.

### Two applications in the loaded cylinder

* **Angular log.** For the [existing angular cover](../../../../liu-cylinder/LiuAverageAngularLog.lean#L7), choose a representing annulus point \(z_q\) for each covered prime. [angular_atom](../../../../orb-cylinder/proofs/EarlyBand.lean#L77) recovers \(\log p\) times the \(B\)-bit midpoint from two values of the existing signedLog. After division by \(\log p\), the cosine error is at most \(2^{-B}\) by [midpoint_error](../../../../liu-cylinder/LiuAverageAngularMidpoint.lean#L40). [angular_total](../../../../orb-cylinder/proofs/EarlyBand.lean#L86) gives
\[
\left|\mathop{\mathrm{signedLog}}\nolimits(B,X,C_X)-\sum_{q\in P}\log q\cos(z_q)\right|
 \le X\log(4)/2^B.
\]
At \(B=\lceil\log_2X\rceil\) this is at most \(\log4\). The earlier [averaged_uniform](../../../../liu-cylinder/LiuAverageAngularUniform.lean#L36) gives \(10\log4\) while permitting many starting indices. The smaller bound above uses one particular row. It does not supply the uniform translated statement.
* **Gaussian mass.** Assume the original selector agrees with the binary labels on the band as in [paint_eq](../../../../liu-cylinder/LiuAverage.lean#L122). Let \(M\) be the original band mass and \(A=\mathop{\mathrm{paintRow}}\nolimits(X)/2\). Then [paint_mass](../../../../orb-cylinder/proofs/EarlyBand.lean#L116) gives \(0\le A-M\le M/X\) for \(X>0\). The factor is exactly the cost of replacing \((q-1)/(2q)\) by \(1/2\). Retaining that known density in the coefficients gives [exact_mass](../../../../orb-cylinder/proofs/EarlyBand.lean#L110).

**Written consequence.** Partition each late Gaussian support into dyadic bands. There are at most \(2+2h/\log 2\) occupied bands for log half-width \(h=\delta T/20000\). Every occupied lower endpoint exceeds or equals \(e^{\alpha T}/2\) where \(\alpha=1-\delta-\delta/20000\). Summing the one-row estimates gives relative bias at most \(2e^{-\alpha T}\). A common band list covering every legal shift has at most \(2+(\delta T+2h)/\log 2\) entries. This trades the translating box averages for band-specific access and leaves the value of the mass to be estimated. The [single-file log](../../../reports/orb-phase2-29/unexpected/EarlyBand.log) covers the band identities.

## A known reference and a finite list of templates

Let \(a_q\ge0\) be the original weights and \(A=\sum a_q>0\). Normalize by \(A\). For sign labels \(f,g\in\{-1,1\}\), write \(\eta=A^{-1}\sum_{f\ne g}a_q\). Marking each prime by the product \(g_q f_q\) gives
\[
A^{-1}\sum a_q g_qf_q=1-2\eta .
\]
The equality and [rare_agreement](../../../../orb-cylinder/proofs/MatchedMarks.lean#L23) are Lean checked on the actual Gaussian term. This uses access to \(g_q\) at each prime. Multiplying two already-summed observations does not recover the common-index contribution.

For the two assignments in [Gaussian.md](Gaussian.md), this correlation tends uniformly to \(-1\) for fixed \(\delta\), while a reference compared with itself gives \(+1\). Indeed only \(O(T^4)\) primes agree and the [single-term bound](../../../../liu-cylinder/LiuRingDiagonal.lean#L17) makes their total \(o(1)\). To see that \(A\) stays bounded away from zero, apply [harmonic_bounds](../../../../liu-cylinder/LiuAverageFactorial.lean#L114) between the integer parts of \(e^{c-\sqrt v}\) and \(e^{c+\sqrt v}\). The resulting von Mangoldt sum with weight \(1/m\) is at least \(2\sqrt v-O(1)\). The prime powers of exponent at least two cost at most \(\sum_{k\ge2}\log k/(k(k-1))<\infty\). This inner interval lies in the support. There the Gaussian factor is at least \(e^{-1/2}/\sqrt{2\pi v}\) and \(1-1/p\ge1/2\). This last limiting argument is written.

**Written basis selection and Lean separation.** For a known finite family of sign vectors on the observation window let \(d\ge1\) be the dimension of its real span. Choose \(d\) members maximizing the absolute determinant in any fixed coordinates on that span. Cramer's rule shows that every candidate has all coefficients in \([-1,1]\) in this basis, since replacing one basis member cannot increase the determinant. Using these \(d\) vectors as masks before averaging gives
\[
\max_j\left|A^{-1}\sum_q a_q u_j(q)(f_q-g_q)\right|\ge 2\eta/d .
\]
Indeed expand one factor of \(\sum a_q(f_q-g_q)^2=4A\eta\) in the basis. This is [separate](../../../../orb-cylinder/proofs/MatchedMarks.lean#L41), checked assuming the bounded coordinates. The [log](../../../reports/orb-phase2-29/unexpected/MatchedMarks.log) lists the axioms. A polynomial-dimensional family with inverse-polynomial minimum weighted distance therefore allows inverse-polynomial precision. This is an existence statement for a specified family, with no assertion that finding the determinant maximizer is efficient.

## Evidence

All three files passed the shared 4.37.0 single-file checker using the ordered erh437 pin. The hardlinked AngularRows and LiuRingDiagonal objects have SHA-256 prefixes 8a24705b45d16b88 and cff626f06377b9c7. The AngularRows source at the release checkout fe4b594f agrees by SHA-256 with the local source at 2ff8ef7e. The prior search and loaded declarations supplied the parity, upper-half, angular log, carry, averaging and atom comparisons linked above. The logs show standard axioms. No new transitive replay was run.
