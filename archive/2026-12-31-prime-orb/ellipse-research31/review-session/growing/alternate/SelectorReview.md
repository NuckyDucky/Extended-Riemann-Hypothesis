# Locating the circles from the readings

**The least degree below the energy threshold eventually counts exactly the poles on or inside each fixed circle.** The edge case is real. A pole on the test circle contributes energy proportional to the number of observations. The four-radius selection then keeps both extraction circles strictly clear of poles. A further consequence below estimates each pole radius by bisection and removes its leading finite-height bias.

This is a written review of the [causal fit](../Prefix.md) and [growing cylinder](../Cylinder.md). It uses the fixed-rank decomposition established there. No additional Lean build or registry change was made.

## Count by minimum energy

Let \(G(q)=\sum f_kq^k\) with \(f_k=F(k)+e_k\). Assume one fixed error stream with \(\sum |e_k|^2R^{2k}<\infty\) for every \(0<R<1\). It contributes an analytic function on the unit disk. The actual germ has simple pole terms \(a_i/(1-q/q_i)\), nonzero \(a_i\), strictly increasing \(p_i=|q_i|\uparrow1\), and \(z_i=1/q_i\). Subtracting the terms \(i\le d\) leaves a function analytic on \(|q|<p_{d+1}\). In particular its coefficients, multiplied by \(p_d^k\), decrease geometrically. This follows by Cauchy estimates on any intermediate radius. It also follows from the [mode remainder](../../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L373) and Cauchy–Schwarz for the error.

Write \(n=M+1\) and pad \(f_k=0\) at negative indices. For \(Q=\sum_{\ell=0}^d c_\ell q^\ell\) define
\[
 A_{k\ell}=R^k f_{k-\ell},\quad 0\le k\le M,\qquad
 L_{d,M}(R)=\min_{\|c\|_2=1}\|Ac\|_2^2,\qquad
 S_{d,M}(R)=\min_{c_0=1}\|Ac\|_2^2 .
\]
The norm of the coefficient vector in \(L\) is ordinary Euclidean. The reverse monic formulation of \(S\) is equivalent to \(Q(0)=1\). Both include the incomplete rows at the origin. For either cost the count is the least \(d\ge0\) such that the cost is at most \(T_n=\sqrt n\). Write \(K_M(R)\) for the count. For \(L\) it always exists since \(Q=q^{M+1}\) has zero cost. For \(S\) it can fail to exist on short prefixes. In particular \(S\ge |f_0|^2\). Use an abstention or \(+\infty\) in this case. All columns beyond \(M\) vanish.

For each fixed \(R\in(0,1)\),
\[
 K_M(R)=\#\{i:p_i\le R\}
 \quad\text{for all sufficiently large }M.
 \tag{1}
\]
This is an eventual statement for each radius. A single height that works simultaneously at every radius is not claimed.

**Proof.** Set \(r=\#\{i:p_i\le R\}\). At degree \(r\), the polynomial \(Q_r(q)=\prod_{i<r}(1-q/q_i)\) cancels the relevant poles, so \(Q_rG\) is analytic beyond \(R\). The cost of this fixed candidate stays bounded, also after normalization for \(L\). This includes \(r=0\).

For each \(d<r\) and \(k\ge d\), form the block of weighted output rows \(k,\ldots,k+d\). Its contribution from the first \(d+1\) poles is
\[
 [(Rz_i)^h]_{0\le h,i\le d}
 \,\operatorname{diag}\!\left(a_i(Rz_i)^k\right)_{i=0}^d
 [q_i^\ell]_{0\le i,\ell\le d}\,c .
\]
The two Vandermonde matrices are invertible. Thus the block norm is at least \(C(R/p_d)^k\|c\|_2\) before adding later terms, for some \(C>0\) independent of \(k,M,c\). For any fixed \(p_d<s<p_{d+1}\), the other terms have block norm at most \(C'(R/s)^k\|c\|_2\). This statement uses analytic continuation **after subtracting the first \(d+1\) poles**. The full Taylor series may diverge at \(R\). The remainder is at most half the preceding lower bound once \(k\) is large. This comparison is uniform over polynomials chosen using the data. Taking disjoint blocks gives energy \(\gg n\) at \(R=p_d\) and \(\gg(R/p_d)^{2M}\) at \(R>p_d\), for either normalization since \(\|c\|_2\ge1\). This proves (1).

The argument works for any positive \(T_n\to\infty\) with \(T_n=o(n)\). A bounded subsequence of thresholds cannot cover all finite contaminations for the Rayleigh test at degree zero below the first pole. An arbitrarily large constant term already breaks it there. A threshold comparable to \(n\) along a subsequence can miss a boundary pole of small amplitude in the general simple-pole model. The square root is a convenient choice. The number in (1) is the minimum degree that cancels all these distinct poles with nonzero weight. It is not a minimal sample-count claim.

## Sylvester test and finite precision

For \(L\), at a fixed \(R,M\), use the causal Gram matrix \(A^*A\). Its leading blocks are exactly the lower-degree Gram matrices. The condition \(L_{d,M}>T_n\) means that the leading block of size \(d+1\) of \(A^*A-T_nI\) is positive definite. By Sylvester's criterion the first nonpositive leading determinant marks the selected degree. One must check the earlier determinants too. A single positive final determinant does not suffice. For exact data a zero counts as nonpositive.

At each fixed \(R\) and all sufficiently large \(M\), earlier determinants through degree \(r-1\) are strictly positive and the determinant at degree \(r\) is strictly negative. The latter follows from the negative Schur complement against the preceding positive block since \(L_{r,M}<T_n\). For \(r=0\) this is the scalar inequality. Thus the asymptotic selector needs no decision of an exact tie at the critical count.

For numerical work use validated signs, increasing precision as needed. If an interval still meets zero, abstain on that comparison. A test with an unbounded precision loop can stall on a true tie at a small height. One alternative is a certified singular-value enclosure. If the computed prefix \(\widetilde f\) differs from \(f\) by weighted Euclidean norm at most \(\nu_R\), then
\[
 \left|\sqrt{\widetilde L_{d,M}}-\sqrt{L_{d,M}}\right|
 \le \|\widetilde A-A\|_F
 \le \nu_R\left(\sum_{\ell=0}^d R^{2\ell}\right)^{1/2}.
 \tag{2}
\]
Each shifted column has squared norm bounded by \(R^{2\ell}\nu_R^2\). The first inequality follows from the triangle inequality applied to unit vectors and taking both minima. Compare the interval enlarged by this bound against \(\sqrt{T_n}=n^{1/4}\). A certified numerical uncertainty \(o(n^{1/4})\) in this singular value suffices for eventual decisions at each fixed tested radius.

For a sequence of different perturbed prefixes, \(\nu_{R,M}=o(n^{1/4})\) at each fixed \(R<1\) is sufficient for the same counts. For \(S\), apply the same perturbation bound times \(\|c\|_2\) in the lower estimate and test the fixed polynomial \(Q_r\) for the upper estimate. An error only at coefficient zero of size \(2n^{1/4}\) can already defeat the unadjusted test below the first pole. The order \(n^{1/4}\) thus matters for worst-case horizon-dependent errors. This example uses a changing coefficient, unlike a fixed finite edit, no matter how large.

A fixed relative tolerance on all raw \(F(k)\) does not imply (2) is small. For instance adding \(\varepsilon e^{ik\omega}F(k)\) creates a second copy of the first pole at another phase. Even a fixed error of the form \(\delta a_jz_j^k\) changes a jump amplitude at the same pole. The separate [uniform finite-noise estimate](Uniform.md) uses a different damped procedure. For the blind count an allowed fixed analytic error stream can cancel any prescribed finite prefix by adding a polynomial. There is no uniform finite stopping time over this unrestricted analytic error class.

## Selecting strict circles

Enumerate all rational quadruples \(0<a<b<c<d<1\) in a sequence indexed by natural numbers, for instance by increasing maximum reduced denominator and then lexicographically within each finite group. A bare lexicographic order on all rationals need not have a first member. Restricting to \(a>e^{-\pi}\) also works for this cylinder. For a requested zero-based index \(j\), seek the pattern
\[
 (K_M(a),K_M(b),K_M(c),K_M(d))=(j,j,j+1,j+1).
\]
Inspect a growing finite initial segment of this list at each height, and abstain if there is no certified match. It suffices to test degrees through \(j+1\). If an earlier entry is unresolved one can abstain, or choose the first currently certified match provisionally and revisit the full initial segment later.

There is a first **true** matching quadruple by density and strict pole spacing. Only finitely many earlier entries exist. All comparisons involved in this finite set stabilize by (1), or by (2) with the stated accuracy. The selected quadruple therefore eventually stabilizes at that same entry. Committing forever to the first observed match would not be justified.

For the stabilized choice,
\[
 p_{j-1}\le a<b<p_j\le c<d<p_{j+1}
\]
with the first inequality omitted for \(j=0\). In particular \(a\) or \(c\) may meet an actual pole. Both extraction radii \(b,d\) are strictly clear. Use the causal fit \(Q(0)=1\) of degree \(j+1\) at \(R=d\) or at some fixed \(c<R<d\). The coefficient energy characterization includes the boundary in (1), while the jump formula always excludes circles through a pole.

If \(R<d\), the direct weighted-square argument in [Prefix.md](../Prefix.md) controls evaluation inside \(R\). For a rigorous outer-circle interpretation use the exact jump of the fitted rational function, computed from the isolated interior residue. Its polynomial part makes the same contribution to both circle means, independently of the outer evaluation. Convergence of the approximant on \(|q|=d\) is unnecessary. Fitting at \(R=d\) also permits the fixed-stream \(H^2\) boundary convergence argument, since the limiting denominator has no zero on that circle. These qualifications matter if the means are computed by finite angular quadrature in place of the exact fitted residue.

## A direct estimate of the pole radius

For the Rayleigh test there is an additional root-free way to find the radius. Fix degree \(j\) and \(s>0\). Define
\[
 B_{j,M}(s)=\inf\{0<R<1:L_{j,M}(R)>s\sqrt n\},\qquad
 C_j=\frac{|a_jQ_j(q_j)|^2}{\|Q_j\|_2^2}>0,\qquad n=M+1 .
\]
Here \(\|Q_j\|_2\) is the norm of its coefficients. The crossing exists eventually by (1), and \(L_{j,M}\) is continuous and nondecreasing in \(R\). Bisection requires only the degree-\(j\) data test. For the fixed analytic error stream,
\[
 \boxed{ B_{j,M}(s)=p_j\exp\!\left(-\frac{C_j}{2s\sqrt n}+O(n^{-1})\right),\qquad
 \frac{B_{j,M}(2)^2}{B_{j,M}(1)}=p_j\big(1+O(n^{-1})\big).}
 \tag{3}
\]
Neither threshold uses \(C_j\) as an input. A rational grid of mesh \(o(n^{-1})\) retains this precision in exact arithmetic. As with any finite test, computational sign ambiguities need a bracket or an abstention. The constants here depend on the stream. The mere count stability for changing errors in (2) supplies no uniform \(O(n^{-1})\) claim.

**Proof.** Put \(R=p_j e^{-x/\sqrt n}\), uniformly for \(x\) in a fixed compact subinterval of \((0,\infty)\), and \(s_i=R/p_i\). For every unit coefficient vector the weighted output is a sum of \(j+1\) geometric columns with coefficients \(a_iQ(q_i)\), plus an error with uniformly bounded \(\ell^1\) and \(\ell^2\) norms. Indeed the remainder is analytic beyond \(p_j\), and the first \(j\) incomplete coefficients are a bounded finite change. The candidate \(Q_j/\|Q_j\|_2\) thus gives squared energy at most
\[
 C_j\sum_{k=0}^{n-1}e^{-2xk/\sqrt n}+O(1).
\]
The cross term is bounded by the \(\ell^1\) error norm because the remaining geometric vector has entries of modulus at most one.

A minimizing unit polynomial now has total output norm \(O(n^{1/4})\). For \(i<j\), the ratios \(s_i\) stay uniformly above one. Invert the \(j\)-column Vandermonde on the last \(j\) observed rows after subtracting the bounded \(j\)-th mode and the analytic error. This gives \(|Q(q_i)|s_i^M=O(n^{1/4})\) uniformly for \(i<j\). Interpolation on these \(j\) points, together with unit norm, shows that the minimizer differs by exponentially little from a unit phase times \(Q_j/\|Q_j\|_2\). For \(j=0\) it is already a constant of modulus one.

For the lower bound retain the energy of the \(j\)-th column. Its cross term with the analytic error is \(O(1)\). Its cross term with any earlier mode is bounded by a constant times
\[
 n^{1/4}\sum_{k=0}^M s_i^{k-M}s_j^k
 \le C n^{1/4}s_j^M=O(1).
\]
The remaining squared norm is nonnegative. Consequently
\[
 L_{j,M}(p_j e^{-x/\sqrt n})
 = C_j\frac{\sqrt n}{2x}+O(1).
\]
At \(R=p_j\) the same argument with total norm \(O(\sqrt n)\) gives \(L_{j,M}(p_j)/n\to C_j\). To obtain (3), first bracket the crossing between two fixed positive \(x\)'s straddling \(C_j/(2s)\). The uniform error and continuity then give \(x=C_j/(2s)+O(n^{-1/2})\). The two indicated thresholds cancel the first displacement. This proves the radius estimate without fitting an individual mode first.

### Two elementary checks on the crossing

For \(f_k=2^k\) and \(j=0\), \(L=\sum_{k<n}(4R^2)^k\). For \(f_k=4^k+2^k\) and \(j=1\), the target again has \(p_j=1/2\), but \(Q_j=1-4q\) gives \(C_j=1/17\). These are geometric models without a cosine-root input. Put \(h=R^2,\ S_m(t)=\sum_{k<m}t^k\), and \(a,b,c=S_{n-1}(16h),S_{n-1}(8h),S_{n-1}(4h)\), respectively. In the coefficient basis \((1,-4),(0,1)\), the Gram matrix minus \(T I\), transformed by congruence, is
\[
 \begin{pmatrix}
 4+4hc-17T & -2h(b+c)+4T\\
 -2h(b+c)+4T & h(a+2b+c)-T
 \end{pmatrix}.
\]
The first column of the transformed design has unweighted observations \(2,-2,-2^2,\ldots\). Retaining the term at zero matters. The test uses positive lower-right entry and positive determinant.

I bisected the intervals \([0.4,0.55]\) 136 times for each \(s=1,2\), at 120 decimal working digits with Arb sign tests and \(S_m(t)=(1-t^m)/(1-t)\). Every tested sign was resolved. Values below are rounded.

| Degree | \(n\) | \(-2\sqrt n\log(2B(1))\) | \(n(2B(2)^2/B(1)-1)\) |
|---:|---:|---:|---:|
| 0 | \(10^4\) | 1.005033585 | 0.126261829 |
| 0 | \(10^8\) | 1.000050003 | 0.125012501 |
| 1 | \(10^4\) | 0.058779471 | 0.181824091 |
| 1 | \(10^6\) | 0.058835643 | 0.003028623 |
| 1 | \(10^8\) | 0.058824741 | 0.003027776 |

The degree-one example illustrates why the asymptotic statement is not a finite calibration. Even at ten thousand observations its second threshold still has a visible truncation effect. These checks use the closed forms of the Gram entries, without generating a hundred million observations.

## Extraction under changing finite errors

For completeness the count condition \(\nu_{R,M}=o(n^{1/4})\) also preserves recovery when every horizon supplies a different prefix. Let \(r=j+1\), \(p_{r-1}<R<p_r\), and \(B_M=1+\nu_{R,M}\). Extend the additional error by zero beyond \(M\). After subtracting the first \(r\) poles the remaining analytic part \(A_M\) has weighted \(\ell^2\) coefficient norm \(O(B_M)\). The competitor \(Q_r\) has output norm \(O(B_M)\). For any minimizer \(Q_M(0)=1\), the first \(r\) poles therefore contribute norm \(O(B_M(1+\|Q_M\|_2))\). The last \(r\) weighted rows and a fixed Vandermonde give
\[
 |Q_M(q_i)|\le C B_M (p_i/R)^M(1+\|Q_M\|_2),\qquad i<r.
\]
Interpolation of \(Q_M-Q_r\) at 0 and the \(q_i\)'s absorbs the exponentially small coefficient of \(1+\|Q_M\|_2\). Hence the coefficients stay bounded and the fitted roots \(t_i\) are eventually simple with \(|t_i-q_i|=O(B_M(p_i/R)^M)\). A homogeneous null vector with zero constant term obeys the same inequality without the additive one, hence vanishes for all sufficiently large \(M\).

At \(t_i\) the truncation of \(Q_M A_M\) has size \(O(B_M(p_i/R)^M)\) by the omitted series tail and \(Q_M(t_i)=0\). The same bound applies to the other poles by the truncated geometric identity in [Prefix.md](../Prefix.md) and the estimate for \(Q_M(q_\ell)\). The principal term gives
\[
 \widehat a_i/a_i=(t_i/q_i)^M\big(1+O(B_M(p_i/R)^M)\big).
\]
Thus the amplitude and phase still converge. The branch-safe combined estimate in that note has relative error \(O(B_M(p_i/R)^M/M)\). Here the varying perturbations need not define a single analytic continuation. The bounds use only their norms for the current prefix. For a single fixed error stream the earlier, sharper little-o statements remain applicable.

## A fit extending past more poles than its degree

The [dyadic experiment](../Select.py) uses the first two accepted dyadic points at each requested count with a search-depth cap of 12. Monotonicity of \(L_{d,M}(R)\) justifies the binary searches on each dyadic grid. The cap is a finite experiment. For a universal convergence statement let the allowed depth tend to infinity, revisit all lower depths, and handle undecided interval signs as above. The experiment's [bracket comparison](../Selected.json) gives the intended counts at its two extraction circles for all five tested endpoints. Its degree-ten fitting circles contain 17, 15, 13, 12 and 12 actual poles. These are genuine finite count errors.

**There is a separate reason the recovered second root can still be accurate.** Fix degree \(r\ge1\). Under the original fixed-stream hypotheses, the causal fit converges to the first \(r\) poles even when the fitting radius satisfies \(R>p_r\), including \(R=1\). Only the prefix is evaluated at this weight, so no convergence of \(G\) on the unit circle is needed. For \(i<r\),
\[
 |t_i-q_i|=O((p_i/p_r)^M),\qquad
 \widehat a_i/a_i=(t_i/q_i)^M(1+O((p_i/p_r)^M)).
\]
The combined estimate for the root has relative error \(O((p_i/p_r)^M/M)\). All constants are uniform for \(R\) in a fixed compact interval above \(p_r\). This says nothing about reproducing the additional poles or the full mean at a radius containing more than \(r\) poles.

To verify the result, subtract the first \(r\) pole terms. The remaining coefficients are \(O(p_r^{-k})\), because the next pole has modulus \(p_r\) and the fixed analytic perturbation extends beyond it. The true \(Q_r\) therefore has prefix output norm \(O((R/p_r)^M)\). The weighted remainder with any candidate \(Q\) has norm \(O(\|Q\|_2(R/p_r)^M)\). Inverting the same last \(r\) rows yields
\[
 |Q_M(q_i)|\le C(p_i/R)^M(R/p_r)^M(1+\|Q_M\|_2).
\]
Interpolation and absorption give the pole estimate. For the numerator evaluated at \(t_i\), omit the infinite tail only at that point. The coefficients of \(Q_M A\) are \(O(p_r^{-k})\) and \(|t_i|<p_r\) eventually. The corresponding omitted sum is \(O((p_i/p_r)^M)\), with the same estimate for the other fitted poles by the truncated geometric identity. The principal pole calculation is then the previous one. This proof also explains why the *first omitted* pole matters even when many more lie inside the fitting radius.

The clean asymptotic calculation in [CausalReview](../review/CausalReview.md) gives a further check. Its reversed geometric columns have ratios \(q_i/R\), \(i<r\). For \(R>p_r\) the reversed first omitted term, divided by \((R/q_r)^M\), converges in \(\ell^2\) to the geometric vector with ratio \(q_r/R\) times \(a_rQ_r(q_r)\). Indeed each entry is bounded by a constant times \((p_r/R)^h\) at reverse index \(h\), and the coefficient asymptotic gives pointwise convergence. The column errors vanish in \(\ell^2\) by the same domination and \(p_i<p_r\). This extends the displayed limiting Cauchy system there to the present regime. The big-O proof above already suffices for recovery.

Thus the minimum degree needed for a bounded full-circle energy can differ from the degree needed to estimate an interior root. If only the indexed root is wanted, fitting at \(R=1\) with degree \(j+1\) and sorting by modulus dispenses with the radius selection entirely under the fixed-stream assumptions. Blind radii still identify the actual bands and the number of terms in each cumulative jump.
