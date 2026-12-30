# The ternary support threshold, including the Poisson window

This is a written probability argument for the model of [Normal](../../Normal.md), with independent uniform ternary entries, saturated balanced widths \(ab=n=2^w\), \(a\le b\le2a\), and \(r\le n\) independent readings. Orientations may be prescribed separately. Each mark is tested on the same target \(\delta_{ac}\delta_{bd}\). The two letters in the deltas denote external symbols. Write \(\sigma=4/9\), \(p_m=1/(\sigma n\sqrt{2\pi m})\). Count nonzero ternary marks up to overall sign. A success vanishes on all readings and has nonzero sum on the target. Put
\[
 \Lambda_s=\frac{2^{s-1}n^{4s-2}}{(s-1)!}\,p_s^r .
\]

**Threshold.** Let \(r\to\infty\), \(s\asymp r,\ s\le n\). The number of successes at size \(s\) has expectation \((1+o(1))\Lambda_s\).

* If \(\Lambda_s\to0\), with probability tending to one there is no success of size at most \(s\).
* If \(\Lambda_s\to\infty\), with probability tending to one the number of successes at size \(s\) is \((1+o(1))\Lambda_s\). This remains true restricting to supports with exactly one signal coordinate and maximum multiplicity at most \(\lceil\log s\rceil\) at each site.
* If \(\Lambda_s\to\lambda\in(0,\infty)\), the success count at size \(s\) converges to \(\mathop{\mathrm{Poisson}}\nolimits(\lambda)\). With probability tending to one the minimum is \(s\) or \(s+1\), with respective limiting probabilities \(1-e^{-\lambda},e^{-\lambda}\).

All logarithms are natural except where a base is specified. The conclusions concern random inputs. They give no universal separator construction.

## Consequences for support size

The ratio
\[
 \frac{\Lambda_{j-1}}{\Lambda_j}
 =\frac{j-1}{2n^4}\left(\frac j{j-1}\right)^{r/2}
\]
is \(O(n^{-3})\) uniformly for \(j\asymp r,\ j\le n\). To spell out the rounding more precisely, set
\[
 d=4w-\log_2 r,\quad \gamma=\frac{w+\tfrac12\log_2r}{d},\qquad
 x_*=\gamma r+
 \frac{2w+r\left(\log_2(\sigma\sqrt{2\pi\gamma})-\gamma\log_2(2e/\gamma)\right)}{d}.
\]
For each fixed \(\epsilon>0\) the minimum \(S\) satisfies, with probability tending to one,
\[
 \left\lceil x_*-\epsilon r/w\right\rceil
 \ \le S\le\
 \left\lceil x_*+\epsilon r/w\right\rceil.
\]
Indeed for real \(x=\gamma r+O(1+r/w)\) the logarithm of the same expression with \((x-1)!\) replaced by \(\Gamma(x)\) is
\[
 \log_2\Lambda_x= d(x-x_*)+O(\log r+1+r/w)=d(x-x_*)+o(r)
\]
by Stirling's formula. Applying the estimate just below the lower ceiling and at the upper ceiling proves the claim. This displays the term of order \(r/w\) and keeps the signal cost \(2w\). The exact \(\Lambda_s\) resolves the critical integer window.

## A uniform rate for real unit forms

Let \(X_i=L_i/(\sigma n)\) and let \(Z=\sum f_i X_i\), where \(\sum f_i^2=1\). We use the moment calculation (1) of [Normal](../../Normal.md). It also gives the following quantitative bound for every real \(u\),
\[
 \left|\mathbb E e^{iuZ}-e^{-u^2/2}\right|\le C u^4/a . \tag{1}
\]

Condition on three faces. Write \(Z=\sum_\alpha A_\alpha M_\alpha\) in entries of the remaining face \(A\). Put \(V=(2/3)\sum M_\alpha^2\). Then \(\mathbb E V=1\) and \(\mathbb E\sum M_\alpha^4=O(1/n)\). For the latter claim, expand four copies with the full index of \(A\) equal throughout, and expand the other three faces by their even-block moment partitions. On each of the two edges of \(A\) only one internal label is free, compared with two in the leading moment. This costs \(1/(ab)\). On the other edges at most two labels are free. The external absolute sum is at most one by splitting all even blocks into pairs and iterating Cauchy–Schwarz as in [Normal](../../Normal.md). The finite weights in this fourth-order expansion are bounded.

Conditional fourth moments give \(\mathbb E Z^4=3\mathbb E V^2+\kappa_4\mathbb E\sum M_\alpha^4\), where \(\kappa_4=2/3-3(2/3)^2\). Hence \(\mathop{\mathrm{Var}}\nolimits V=O(1/a)\). Replacing the ternary entries of \(A\) with independent centered Gaussians of the same variance costs at most \(C u^4\mathbb E\sum M_\alpha^4\) in the characteristic function. This follows by telescoping the product of the conditional characteristic functions and using equality of the first three moments. The comparison function is \(\mathbb E e^{-u^2V/2}\). Taylor expansion in \(V\) at one costs at most \(u^4\mathop{\mathrm{Var}}\nolimits(V)/8\), proving (1).

## Lattice inversion with short coefficients

Allow any fixed integer bound \(M\ge1\) on nonzero coefficients, and require at least \(\eta s\) entries of absolute value one for some fixed \(\eta>0\). For a mark \(f\) set \(m=\sum f_i^2\), so \(s\le m\le M^2s\). A site-label is the pair of a site and the external symbol there. Its multiplicity counts how many cells of the support use this site-label. Let
\[
 D=\lceil\log s\rceil,\qquad
 H=\{i:\text{some site-label of cell }i\text{ has multiplicity }>D\},\qquad T=|H|,
\]
where \(i\) ranges over the support. A support with \(T=0\) will be called regular.

The following two estimates use the [Fourier bound](../../Atoms.md), with measure on the frequency torus normalized to one. For a single mark use the angle \(u=2\pi\sigma n\sqrt m\,t\) in inversion, \(t\in[-1/2,1/2]\). Its unit entries give an envelope
\[
 |\varphi(u)|\le e^{-c|u|^2}+O(e^{-c'a})
\]
on the full integration interval. For any fixed number \(k\) of marks with at least \(\eta s/2\) unit cells private to each mark, the same envelope holds for the joint characteristic function in the \(k\) rescaled variables. Gaussian comparison covariances in this case have eigenvalues bounded below by \(\eta/(2M^2)\) by using the private entries. In either case the constant remainder after integrating over the whole rescaled box is smaller than any fixed negative power of \(n\).

### Regular supports

For \(k\) fixed regular marks as above, let \(V\) be their correlation matrix, the Gram matrix of their unit normalizations. Then
\[
 \Pr\{\text{all }k\text{ sums vanish on one square}\}
 = (1+o(1/s))(\det V)^{-1/2}\prod_{j=1}^k p_{m_j}. \tag{2}
\]
The estimates are uniform over these marks. In the interpolation argument of [Normal](../../Normal.md) the graph on distinct cells sharing a physical slice now has degree at most \(4kD\). The radius-four ball has at most \(C_k(1+D)^4\) vertices. Each phase coefficient is bounded by \(C_{k,M}|u|/\sqrt s\). The fourth-moment error from the cubic expansion incurs at most the cube of the ball size, and the fourth-order remainder at most its fourth power. Indeed the distinguished component of each monomial still has radius at most three. It is independent of all other factors including the complete outside phase. Its terms of degree less than three vanish by symmetry and the mixed covariances, and the degree-three expectation is \(O(1/a)\) by the mixed fourth moment formula. The integrated interpolation error at frequency \(u\) is therefore at most
\[
 C_{k,M}(1+D)^{16}
 \left(\frac{|u|^4}{as}+\frac{|u|^5}{s^{3/2}}\right). \tag{3}
\]
Integration up to \(R=C_0\sqrt{\log s}\) gives \(o(1/s)\) since \(a\ge\sqrt{s/2}\). The envelope outside \(R\) gives the same conclusion for large fixed \(C_0\). This proves (2). The estimate (3) alone needs no private unit assumption and holds for sums on subsets of a regular support with the original normalization.

### An upper estimate on every support

Uniformly in the support, for one mark
\[
 \Pr\{\text{sum vanishes on one square}\}
 \le p_m\left(1+\frac{C T+o(1)}s\right). \tag{4}
\]
If \(T\ge s^{3/4}\), use (1) inside the same radius \(R\). Its integrated cost \(O(R^5/a)=o(s^{-1/4})\) suffices. The case \(T=0\) follows from (2).

Suppose \(1\le T<s^{3/4}\). Write the phase as \(P+Q\) where \(P\) is the sum on \(H\), \(Q\) the sum on its complement \(G\) inside the support. For a subset \(A\) denote its phase by \(Q_A=\sum_{i\in A}d_i X_i\), with \(d_i=uf_i/\sqrt m\). By covariance and the fourth moment estimate,
\[
 \|Q_A\|_{L^2}+\|Q_A\|_{L^4}\le C |u|\sqrt{|A|/s}.
\]
Taylor expansion in \(P\) gives
\[
 \mathbb E e^{i(P+Q)}=\mathbb E e^{iQ}+i\mathbb E P e^{iQ}
 -\tfrac12\mathbb E P^2 e^{iQ}+O(|u|^3(T/s)^{3/2}).
\]
The last term integrates to \(o(T/s)\) on \([-R,R]\). By (3), \(\mathbb E e^{iQ}\) there may be replaced, up to integrated error \(o(1/s)\), by a Gaussian with variance parameter \(m_G/m\), where \(m_G=\sum_{i\in G} f_i^2\). Its integral has relative change \(O(T/s)\) from the standard one.

For the linear term fix \(i\in H\). Let \(B\) be its neighbors in \(G\), at most \(4D\), and \(B'\) their further neighbors in \(G\setminus B\), at most \(16D^2\). Expand \(e^{iQ_B}\) to order one in \(\mathbb E X_i e^{iQ}\). The constant term vanishes by independence. In the linear term remove \(e^{iQ_{B'}}\). The remaining expression is zero by \(\mathbb E X_iQ_B=0\) and independence from the remaining phase. Hölder bounds the two errors by
\[
 C\bigl(\|Q_B\|_4^2+\|Q_B\|_4\|Q_{B'}\|_4\bigr)
 \le C |u|^2(1+D)^{3/2}/s.
\]
After multiplication by \(|d_i|\) and summation over \(H\), the integral is \(o(T/s)\).

For the quadratic term remove the phase on all neighbors of \(H\) in \(G\), at most \(4DT\) cells. The error is at most
\[
 C|u|^3(T/s)^{3/2}\sqrt D
\]
by Cauchy–Schwarz, again integrating to \(o(T/s)\). The remaining expression factors as \(\mathbb E P^2\) times a characteristic function. The remote set still has at least \(\eta s/2\) unit cells for large \(s\), since \(T(1+4D)=o(s)\). Thus the latter factor has the Gaussian envelope. The integral of the quadratic term is \(O(T/s)\), with no logarithmic loss. Integrating the original characteristic function outside \(R\) as before proves (4).

## Averaging over supports and coefficient profiles

One can prescribe any multiset of \(s\) absolute values in \(\{1,\ldots,M\}\), at least \(\eta s\) of which are one. Allow arbitrary placements of the multiset and arbitrary signs, modulo overall negation. Let \(B_s\) be the multinomial number of placements. For the ternary problem \(B_s=1,\ m=s\). In the more general problem the parameter is
\[
 \Lambda=\frac{2^{s-1}B_s n^{4s-2}}{(s-1)!}\,p_m^r . \tag{5}
\]
All assertions below at the **specified size and profile** use this \(\Lambda\).

Generate \(s\) independent ordered cells, the first uniform among the \(n^2\) signal cells and the others uniform among all \(n^4\) cells. With probability \(1-o(1)\) they are distinct with exactly one signal, by a union bound. At a single site, its \(s\) letters are independent uniform on \(n\) symbols. For any fixed \(c>0\), write \(T_j=\sum_\ell N_\ell [N_\ell>D]\) for the number of heavy occurrences at that site with multiplicities \(N_\ell\). Then
\[
 1\le \mathbb E e^{cT_j}
 \le \left(1+\sum_{l>D} \frac{e^{cl}(s/n)^l}{l!}\right)^n
 \le \exp\left(s\sum_{l>D}\frac{e^{cl}}{l!}\right)=1+o(1).
\]
To see this, expand the product over labels, bounding each nonconstant factor by \(\sum_{l>D} e^{cl}\binom{N_\ell}{l}\). For distinct labels the expectation of a product of these binomial coefficients is \((s)_{\sum l} n^{-\sum l}/\prod l!\), where \((s)_k\) is the falling factorial. Stirling's inequality and \(D=\lceil\log s\rceil\) give the last limit. Hölder over the four sites gives \(\mathbb E e^{cT}=1+o(1)\) since \(T\le\sum_j T_j\). This persists upon conditioning on distinct cells, and also upon requiring exactly one signal. In particular the regular supports have probability \(1-o(1)\).

There are at most \(n^2\binom{n^4-1}{s-1}2^{s-1}B_s\) marks with a distinguished signal having positive coefficient. This counts every successful mark at least once. On each such support the probability upper bound from (4), multiplied over the independent squares, is at most \(p_m^r\exp(C'T+o(1))\) since \(r=O(s)\). The exponential moment proves the upper estimate \((1+o(1))\Lambda\). Regular supports with precisely one signal give the matching lower estimate by (2). This proves the expectation assertion. If \(\Lambda\) stays bounded, the expected number of successes outside this regular single-signal family is \(o(1)\).

For the ternary lower threshold at all smaller sizes, use the displayed ratio of consecutive \(\Lambda_j\) for \(j\ge r/8\). The sum of the expected counts up to \(s\) in this range is at most \((1+o(1))\Lambda_s\) if the range is nonempty. For \(1\le j<r/8\), summing the crude \((2n^4)^j(C/n)^r\) from [Atoms](../../Atoms.md) already gives \(o(1)\).

## Joint bound and all factorial moments

Let \(\mathcal F\) be the regular family with precisely one signal, normalized to positive coefficient on that cell. Use the fixed profile of (5) and write \(F=|\mathcal F|\), so \(F p_m^r=(1+o(1))\Lambda\). For a fixed positive integer \(k\), consider \(k\) members drawn independently and uniformly from \(\mathcal F\). Let \(h_j\) count the cells of member \(j\) in the union of earlier supports. For \(l\ge1\) the following bound holds conditionally on any earlier draws,
\[
 \Pr(h_j\ge l\mid\text{earlier})\le
 C_k\left(\frac{z^l}{l!}+\frac1{n^2}\frac{z^{l-1}}{(l-1)!}\right),
 \qquad z=C_k s^2/n^4. \tag{6}
\]
Indeed the signal hits one of at most \(k\) earlier signals with probability at most \(k/n^2\), and the \(s-1\) ordinary cells independently hit the union with probability at most \(ks/n^4\) each before conditioning. Distinctness, a unique signal and regularity together have probability \(1-o(1)\). Coefficient assignments do not change the support distribution.

For a given linearly independent tuple the single-square joint probability \(q\) satisfies
\[
 q\le (C_k/n)^k\prod_{j=1}^k\max(1,s-h_j)^{-1/2} . \tag{7}
\]
The constant here may depend on \(M\). Each external cell gives an integral vector of its coefficients in the \(k\) marks. Among the \(s-h_j>0\) new cells of mark \(j\), one vector occurs at least \((s-h_j)/(2M+1)^k\) times. The selected vectors are independent since they have different earliest nonzero coordinates. Extend them to a basis using other occurring vectors, retaining one copy in each additional direction. Applying the joint Fourier estimate of [Atoms](../../Atoms.md) and keeping only these vectors gives (7). In fact the nonsingular integer matrix of their directions preserves Haar probability on the torus, so the integral factors and each retained multiplicity \(d\) costs \(C/(n\sqrt d)\). The two exponential remainders are negligible since \(k\) is fixed. This argument works even for different marks on the same support.

Assume now \(\Lambda\) is bounded below by a fixed positive constant. We show that the independent tuples contribute \((1+o(1))\Lambda^k\) to the \(k\)-th factorial moment, and those with any overlap contribute only \(o(\Lambda^k)\). Divide the joint \(r\)-square success probability by \(p_m^{kr}\) before averaging. All constants below may depend on \(k,M,\eta\) and on comparison constants in \(s\asymp r\).

* If every \(h_j\le\delta s\), for a sufficiently small fixed \(\delta>0\), each support has at most \((k-1)\delta s\) cells in common with the others, by pairwise comparison. It has at least \(\eta s/2\) private units. Equation (2) applies. The Gram matrix has diagonal one and the absolute off-diagonal entries in positions \(i<j\) are at most \(M^2h_j/s\). Thus \(-\log\det V\le C\sum_j(h_j/s)^2\) by expansion around the identity with vanishing linear term. The normalized probability is at most \(\exp(o(1)+C\sum_j h_j)\), and equals \(1+o(1)\) when all \(h_j=0\). Bound (6) gives \(\mathbb E[\exp(C h_j)\mid\text{earlier}]\le1+o(1)\) uniformly. Iterating this bound and subtracting the probability of no overlap shows the contribution with positive overlap in this case tends to zero.
* If some \(h_j>\delta s\) but all are at most \(s/2\), (7) gives at most \(C^r\) for the normalized probability. The conditional tail in (6) for such an \(h_j\) is at most \(\exp(-c s\log n)\) by the factorial estimate. The product tends to zero.
* If \(p\ge1\) of the \(h_j\)'s exceed \(s/2\), the bound from (7) becomes \(C^r s^{pr/2}\). For a specified set of such indices, iterating (6) bounds its probability by
\[
 \left[n^2(C s/n^4)^{s/2}\right]^p .
\]
Here the factor \(n^2\) covers losing one ordinary hit when the signal overlaps. By (5), \(B_s\le M^s\) and \(\Lambda\) bounded below,
\((s/n^4)^s\le C^r(n\sqrt s)^{-r}\).
Consequently the contribution is at most
\[
 C^r \left[n^2 (C s^{1/4}/\sqrt n)^r\right]^p=o(1)
\]
since \(s\le n,\ r\to\infty\). The number of ways to choose the indices is bounded for fixed \(k\).

Finally consider distinct tuples of rank \(l<k\). Select a basis subfamily of size \(l\). In its span there are at most \((2M+1)^l\) possible additional bounded integer marks, by projection onto \(l\) independent coordinates. Every tuple has joint probability equal to that of the basis subfamily. If the basis supports are pairwise disjoint, a combination using at least two nonzero coefficients has support larger than \(s\). A scalar multiple in \(\mathcal F\) can only be the original mark, by the common norm and positive signal normalization. Thus at least one overlap among the basis supports is necessary. By the preceding estimates at order \(l\), the total contribution is \(o(\Lambda^l)\) times a constant depending only on \(k,M\). This is \(o(\Lambda^k)\) in the present range.

The regular count therefore has \(k\)-th factorial moment \((1+o(1))\Lambda^k\) for every fixed \(k\). Order two proves relative concentration when \(\Lambda\to\infty\). The convergence of all factorial moments gives the Poisson law when \(\Lambda\to\lambda\in(0,\infty)\), since ordinary moments are fixed linear combinations and Poisson laws have a moment generating function near zero. The omitted nonregular and multiple-signal families have expectation \(o(\Lambda)\), which suffices in both cases by Markov's inequality. For the ternary minimum in the critical case the consecutive ratio excludes every smaller size, while the concentration assertion applies at size \(s+1\). Indeed \(s/n\le0.8\) eventually on a critical sequence, since otherwise \(\log\Lambda_s\ge(3s-1.5r)\log n-O(s+\log n)\to+\infty\) along the corresponding subsequence.

## Scope

The fixed-profile result also allows all coefficients positive. Remove \(2^{s-1}\) from (5) and normalize the unique signal without changing any other step. The lattice estimates require only a fixed bound on coefficients and a fixed positive proportion of unit entries. No independence assumption is made between marks on the same list. In particular the Poisson limit from the factorial moments does not follow by treating the different marks as independent trials.
