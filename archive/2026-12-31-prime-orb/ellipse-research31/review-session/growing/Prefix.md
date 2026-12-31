# Recovering a jump from cumulative measurements

The exact [two-circle identity](Cylinder.md) uses the entire continued function. Here is a way to approximate it with a fixed starting point, using the entire available measurement sequence. The same displacement occurs in two observables, making it possible to cancel its leading effect.

## Fit from the origin

Use \(f_k=F(k)+e_k\) and let \(G=\sum f_kq^k\) near zero. Write \(p_j=|q_j|\), \(q_j=\exp(2i\operatorname{Log}u_j)\), \(a_j=u_j^{-1/2}\). Choose a fixed degree \(r\) and fitting radius \(p_{r-1}<R<p_r\). Use \(M\) for the **last height**, so there are \(M+1\) measurements. Let
\[
 Q_M=\arg\min_{\deg Q\le r,\ Q(0)=1}
       \sum_{k=0}^M R^{2k}\left|\sum_{\ell=0}^{\min(k,r)}Q_\ell f_{k-\ell}\right|^2,\qquad
 P_M=\Pi_{\le M}(Q_MG).
\]
Here \(\Pi_{\le M}\) keeps coefficients of degrees 0 through \(M\). In particular the first \(r\) terms are included, even when they lack a complete set of predecessors. The operation is causal. A new reading adds one row to the accumulated normal equations. If \(v_k=R^k(f_k,f_{k-1},\ldots,f_{k-r})\) with negative indices zero, the sufficient matrix is
\[
 S_M=S_{M-1}+v_M^*v_M,\qquad S_{-1}=0 .
\]
The objective is \((1,Q_1,\ldots,Q_r)^*S_M(1,Q_1,\ldots,Q_r)\) with the vectors interpreted as columns. Every earlier observation remains in the calculation. To assemble the numerator one also keeps the prefix or its polynomial evaluations. Keeping \(S_M\) alone suffices to fit the denominator.

The approximant \(P_M/Q_M\) agrees with every supplied Taylor coefficient through \(M\). One must withhold the unfinished high coefficients of \(Q_M\sum_{k\le M}f_kq^k\). Retaining all of that product would cancel the denominator identically. This distinction matters when adding a new segment to the cylinder.

## Convergence for a fixed error stream

Suppose \(\sum_k R^{2k}|e_k|^2<\infty\). The [peeling argument](mean/DiskSeries31.lean) gives
\[
 G=A+\sum_{j<r}\frac{a_j}{1-q/q_j},\qquad
 \|A\|_R^2=\sum_k R^{2k}|[q^k]A|^2<\infty.
\]
The fixed term \(A\) includes the noise. Set \(Q_*=\prod_{j<r}(1-q/q_j)\). This is the unique polynomial with constant coefficient 1, degree at most \(r\) and \(\|QG\|_R<\infty\). A finite norm gives analyticity inside the disk, so every pole there must be removed. The converse follows by multiplication by a polynomial.

* The objective is bounded above by \(\|Q_*G\|_R^2\) at every minimum. The stream has a first nonzero coefficient, since it has a genuine pole. The next \(r\) output coefficients form an invertible triangular system for \(Q_1,\ldots,Q_r\). Thus the minimizer is unique for all sufficiently large \(M\) and its coefficients stay bounded.
* Each subsequential limit has finite full energy by taking every fixed partial sum first. Uniqueness gives \(Q_M\to Q_*\). Coefficient convergence and the upper norm bound give \(P_M\to Q_*G\) in the weighted square norm, by weak convergence and convergence of norms.
* On \(|q|\le s<R\), evaluation has norm at most \((1-s^2/R^2)^{-1/2}\) by Cauchy–Schwarz. Thus \(P_M/Q_M\to G\) locally uniformly away from poles. Each simple pole has one nearby denominator root \(t_j\) for large \(M\). Its recovered amplitude is
\[
 \widehat a_j=-\frac{P_M(t_j)}{t_j Q'_M(t_j)}\longrightarrow a_j .
\]
The sign is the inner mean minus the outer mean. In particular the difference at \(0.4,0.5\) for the second root can be evaluated by this residue whenever exactly one fitted pole is between the circles. With two fitted modes \(R=0.5\), the pole and derivative convergence still prove the residue formula at that boundary. Convergence of the entire function on the boundary is unnecessary.

## Removing the common displacement

Define the phase reading \(U_P\) by applying [the unit-grid logarithm](../../../hex-final31/grid/UnitGrid31.lean#L60) to \(1/t_j\), and the jump reading \(U_A=\widehat a_j^{-2}\). For the second root the nominal radius for the rotated logarithm is \(2\pi\). Once the branches are stable, put \(L=\operatorname{Log}(t_j/q_j)\). The phase obeys
\[
 U_P/u_j=\exp(-iL/2).
\]
For the amplitude the same displacement repeats \(M\) times. To see why, evaluate the exact identity
\[
 \Pi_{\le M}\frac{Q_M(q)}{1-q/q_\ell}
 =\frac{Q_M(q)-Q_M(q_\ell)(q/q_\ell)^{M+1}}{1-q/q_\ell}
\]
at \(q=t_j\), for \(M\ge r\). The terms at \(\ell\ne j\) have no small denominator in the limit. For \(\ell=j\) expand \(Q_M(q_j)\) about \(t_j\), retaining the removable value if the points coincide. The leading factor in \(\widehat a_j/a_j\) is exactly \((t_j/q_j)^M\). The [full estimate](review/CausalReview.md) shows
\[
 \widehat a_j/a_j=\exp(ML)(1+\epsilon_M),\qquad
 J=\operatorname{Log}(1+\epsilon_M)=o((p_j/R)^M).
\]
Thus \(U_A/u_j=\exp(-2ML-2J)\). These identities suggest the following correction using only \(M,U_A,U_P\),
\[
 \boxed{\displaystyle
 U_C= U_P\exp\!\left(\frac{-i}{4M-i}
                      \operatorname{Log}\frac{U_A}{U_P}\right).}
\]
When \(-\pi<\Im(-2ML-2J+iL/2)\le\pi\), direct substitution gives
\[
 \frac{U_C}{u_j}=\exp\!\left(\frac{2iJ}{4M-i}\right),\qquad
 \left|\frac{U_C}{u_j}-1\right|\le t e^t,\quad
 t=\frac{2|J|}{\sqrt{16M^2+1}} .
\]
The common displacement cancels exactly. Since \(ML\to0\) and \(J\to0\), the strip condition holds eventually. The corrected relative error is \(o((p_j/R)^M/M)\) under the fixed-stream hypothesis.

[Blend31](blend/Blend31.lean) checks this last algebraic step, its [exact identity](../../matrix/blend-exact-audit.json) and its [error bound](../../matrix/blend-bound-audit.json). A sufficient condition for no winding is \((2M+1/2)|L|+2|J|<\pi\). If the logarithm wraps \(k\) times to the principal strip, the unconditional corrected ratio is \(\exp((2iJ-2\pi k)/(4M-i))\). These statements assume the displayed forms for \(U_P,U_A\). The proof connecting those forms to the numerical fit is the written argument above.

For clean data or finitely many fixed edits, \(R>\sqrt{p_{r-1}p_r}\) gives the stronger bound \(O((p_j/p_r)^M/M)\). In this regime the phase alone has error asymptotic in modulus to a positive constant times \((p_j/p_r)^M\). The jump alone has approximately \(4M\) times that error. The [constant calculation](review/Asymptotic.json) and [proof](review/CausalReview.md) include the Cauchy determinant and the role of the first omitted pole. The error improvement at any particular finite height requires testing.

## Matched endpoints

All entries below are approximate **absolute** errors of the second-root estimates, rounded for comparison. The analytic quadrature supplies [321 input balls](data/All.json), independently of the spectrum. The table uses no added stress noise. The fitting radii \(0.5,0.70,0.78\) lie above their respective geometric means and below the next pole. The two extraction radii stay at \(0.4\) and \(0.5\). The index determines the phase branch. The degree and fitting radius are chosen settings, and the [brackets](Verified.json) verify their applicability.

| Heights | Degree | Fitting radius | Amplitude jump | Pole location | Combined |
|---|---:|---:|---:|---:|---:|
| 200–203 | original four readings | — | — | \(6.39846\,10^{-17}\) | — |
| 0–203 | 2 | 0.50 | \(1.06984\,10^{-14}\) | \(1.35086\,10^{-17}\) | \(3.35159\,10^{-19}\) |
| 0–203 | 6 | 0.70 | \(4.94382\,10^{-38}\) | \(6.21892\,10^{-41}\) | \(1.49928\,10^{-42}\) |
| 0–203 | 10 | 0.78 | \(1.50067\,10^{-46}\) | \(1.89900\,10^{-49}\) | \(5.47488\,10^{-51}\) |
| 0–320 | 2 | 0.50 | \(3.03623\,10^{-24}\) | \(2.40976\,10^{-27}\) | \(3.79231\,10^{-29}\) |
| 0–320 | 6 | 0.70 | \(1.00696\,10^{-62}\) | \(7.97374\,10^{-66}\) | \(1.22544\,10^{-67}\) |
| 0–320 | 10 | 0.78 | \(4.56746\,10^{-75}\) | \(3.63263\,10^{-78}\) | \(7.04570\,10^{-80}\) |

The original four readings come from the very same quadrature file in this comparison. The growing methods have many more observations available. The change from rank two to rank ten shows how much of the improvement comes from removing additional modes. Increasing the fitting radius from 0.775 to 0.78 at rank ten takes the fit above the geometric mean \(0.775521\ldots\). The original 0.775 trial at \(M=203\) gave errors of \(2.43678\,10^{-46}\), \(3.08336\,10^{-49}\) and \(8.84702\,10^{-51}\).

For a deterministic corruption test the program adds \(10^6(j+i(1-j))\) at heights \(j=1,5,11\). With the same ten-mode fit at 0.78 the combined errors at endpoints 203 and 320 were respectively \(2.66513\,10^{-46}\) and \(2.74936\,10^{-75}\). These are finite examples. For a fixed relative uncertainty at each height see the [separately weighted estimator](alternate/Uniform.md) and [independent upper and lower bounds](alt-review/Review.md). The formulas and the error models differ.

## Evidence and reproduction

[The numerical fitter](Causal.py) uses a trial basis from midpoint arithmetic. It then forms the interval normal equations in the new basis, checks the Gram matrix against the identity and solves for the correction using complex balls. Coefficients are checked against direct polynomial multiplication, every fitted root is isolated in modulus order, and the position of the first three relative to the extraction circles is tested when available. The reference spectrum is opened only after the fits. The [measurement proof](data/Report.md) gives the input error budget.

* [21 original fits at 540 digits](Causal540.json) and [740 digits](Causal740.json) agree. [The independent computation](review/Independent.py) uses a different basis and direct disks in the reciprocal variable. Its [21 checks](review/Independent.json) agree.
* [The combined estimator](Combined.py) was checked at [540 digits](Combined540.json) and [740 digits](Combined740.json) on 35 cases. All 35 improved on the phase estimate. The [review](review/CausalReview.md) independently checked eight of the additional settings.
* [Verify.py](Verify.py) verifies hashes, count thresholds, cross-precision overlaps, independently bracketed comparisons and the original matched endpoint. Run the named Python files with assertions on, using python-flint 0.9.0. The optional first argument to the fit scripts is decimal precision. Each writes JSON to standard output.
* The asymptotic estimates and conditioning analysis are written proofs. Lean evidence for the exact circle identity and its stability is in [the mean directory](mean/README.md), and for the polynomial criterion in [the energy directory](lean/README.md).
