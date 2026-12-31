# Independent review of the causal estimator

**Verdict.** The causal least-squares criterion, reciprocal-polynomial convention, jump sign and rotated phase decoder pass. I independently reproduced all 21 reported cases. For a fixed weighted square-summable error stream, the pole and residue rates in the proposed proof sharpen to little-o. In the clean problem the first unremoved pole determines a sharper asymptotic when the radius lies above a geometric mean. The rank-two data test its leading constant.

## 1. Precisely which function converges

Use the zero-based upper roots \(u_j\), \(q_j=\exp(2i\operatorname{Log}u_j)\), \(p_j=|q_j|=\exp(-2\arg u_j)\), \(a_j=u_j^{-1/2}\). Let \(p_{r-1}<R<p_r\), with fixed \(r\ge1\). For a fixed additive error stream \(e_k\) satisfying \(\sum |e_k|^2R^{2k}<\infty\), write
\[
 G(q)=\sum_{k\ge0}(F(k)+e_k)q^k
     =A(q)+\sum_{j<r}\frac{a_j}{1-q/q_j},\qquad A\in H^2_R.
\]
The first power series is initially local. The decomposition gives continuation on \(|q|<R\). Here \(\|A\|_{H^2_R}^2=\sum |[q^k]A|^2R^{2k}\). [The peeling limit](../../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L393) at index \(r\) gives the clean remainder \(O(p_r^{-k})\) and hence this decomposition. Perturbation adds an analytic function to the clean continuation. The pole locations and residues are unchanged, while the numerator and the limiting analytic values need not equal the clean ones. The assumptions here are for one fixed infinite stream. A varying triangular array of errors calls for a separate uniform statement.

Let \(Q_M\) minimize \(\|\Pi_M QG\|_{H^2_R}^2\) with \(Q(0)=1,\deg Q\le r\), where \(\Pi_M\) retains **every** coefficient from zero through \(M\). Set \(P_M=\Pi_M Q_M G\). For \(Q_*=\prod_{j<r}(1-q/q_j)\), the norms satisfy \(\|P_M\|\le\|Q_*G\|\). If the first nonzero coefficient of \(G\) has index \(h\), rows \(h+1,\dots,h+r\) are a triangular system in the free coefficients of \(Q_M\) with nonzero diagonal. This gives eventual uniqueness for \(M\ge h+r\) and bounded coefficients. Such an \(h\) exists since the function has poles. There is no requirement that an error leave \(F(0)\) nonzero.

Any limiting polynomial \(Q\) has \(QG\in H^2_R\) by taking all fixed prefixes. It must cancel the \(r\) distinct nonremovable poles, so it equals \(Q_*\). This proves convergence of the whole sequence. Coefficient convergence plus the norm bound gives weak Hilbert-space convergence of \(P_M\) to \(Q_*G\), and lower semicontinuity gives convergence of norms. Thus **\(P_M\to Q_*G\) strongly in \(H^2_R\)**. Cauchy–Schwarz gives uniform convergence on every smaller closed disk. The ratios converge on compacta avoiding the poles, and the simple approximating poles have convergent residues. The latter also follows from the detailed computation below.

## 2. Rates and the orientation of the jump

Set \(d_j=p_j/R\). The final \(r\) weighted coefficients of \(P_M\) are \(o(1)\) by strong convergence. The same holds for the corresponding coefficients of \(Q_M A\), since it converges in \(H^2_R\). For \(k\ge r\) the difference is exactly
\[
 \sum_{j<r} a_j Q_M(q_j)(R/q_j)^k.
\]
Use \(k=M,M-1,\dots,M-r+1\). Invert the fixed Vandermonde on \(q_j/R\) to get \(Q_M(q_j)=o(d_j^M)\). Each nearby root \(t_j\) of \(Q_M\) satisfies \(t_j-q_j=o(d_j^M)\), by factoring out the simple nearby zero and using convergence of the other factors.

For \(t=t_j\), the exact truncated identity
\[
 \Pi_M\frac{Q_M(q)}{1-q/q_l}
 =\frac{Q_M(q)-Q_M(q_l)(q/q_l)^{M+1}}{1-q/q_l}
\]
removes a potential issue concerning the different rates of the other poles. At \(t\) each \(l\ne j\) term costs \(o(d_j^M)\), because \((|t|/p_j)^M\to1\). Also \(Q_M(t)A(t)=0\), and the tail of \(Q_M A\) there costs \(o(d_j^M)\) by Cauchy–Schwarz and strong convergence. For the remaining term, put \(\delta=(t-q_j)/q_j\) and expand \(Q_M(q_j)\) around \(t\). The result, with its removable value at equality, is
\[
 \widehat a_j=-\frac{P_M(t)}{tQ'_M(t)}
   =a_j(1+\delta)^M(1+O(|\delta|))+o(d_j^M).
\]
Thus the amplitude and ordinary residue errors are \(o(Md_j^M)\). In particular the proposed big-O rates hold. The ordinary residue of \(G\) at \(q_j\) is \(-q_j a_j\). The residue of \(G/q\) is \(-a_j\). Consequently the outward difference of the **normalized integral of \(G/q\)** is negative amplitude, whereas the outward difference of \(G(0)\) minus that integral is positive amplitude. The code takes the latter orientation. Squaring the reciprocal amplitude would conceal a sign error, so the residue formula itself is the decisive check.

## 3. Sharper clean rate and a testable constant

This section applies to exact observations and any fixed finitely supported additive change. Put \(b=R/p_r\), \(d=p_{r-1}/R\). Take degree-\(r\) directions
\[
 D_j(q)=\frac{q}{q_j}\prod_{l<r,\,l\ne j}\frac{q-q_l}{q_j-q_l}.
\]
These vanish at zero and interpolate the \(r\) pole values. Write \(Q_M=Q_*+\sum_j x_j(q_j/R)^M D_j\). The scaled columns of the least-squares problem, and its fixed term, have entries
\[
 V_{kj}=a_j(q_j/R)^{M-k}+O(d_j^M b^k),\quad
 B_k=R^k[q^k]\,(Q_*G)=C(R/q_r)^k+O((R/p_{r+1})^k),\quad
 C=a_r Q_*(q_r)\ne0.
\]
The second expansion uses the peeling bound one more time. Finitely many early coefficient changes are absorbed in the constants. Reverse the rows by \(h=M-k\). The Gram matrix tends to the positive definite matrix
\[
 K_{ij}=\frac{\bar a_i a_j}{1-\bar q_i q_j/R^2}
\]
by square-summable geometric columns and vanishing column errors. Positive definiteness follows already from the first \(r\) reversed rows in the limit.

The inner products \(V^*B\) cost \(O(\max(d,b)^M)\) by geometric summation, with an extra factor \(M+1\) allowed if \(d=b\). Hence for \(d\ne b\)
\[
 t_j-q_j=O((d_j\max(d,b))^M),\qquad
 \widehat a_j-a_j=O(M(d_j\max(d,b))^M).
\]
For the amplitude, use §2 with the corresponding bounds and the improved analytic tail \(O((p_j/p_r)^M)\).

**Above the geometric mean**, \(R>\sqrt{p_{r-1}p_r}\), one has \(d<b\). Divide the normal equations by \((R/q_r)^M\). Termwise convergence in the reversed inner products is dominated by \((d/b)^h\), and the column errors contribute \(O((d/b)^M)\). Therefore
\[
 c=-K^{-1}\left(\frac{C\bar a_i}{1-\bar q_i q_r/R^2}\right)_{i<r},
 \qquad Q_M(q_j)\sim c_j(q_j/q_r)^M.
\]
Every coordinate \(c_j\) is nonzero. In Cramer's rule the replacement simply substitutes the distinct node \(q_r\) for \(q_j\) in a scaled Cauchy matrix. Its determinant is nonzero because the row and column parameters are distinct and all denominators are nonzero. Equivalently, a vanishing linear combination of the \(r\) kernel columns would give a rational function with numerator degree below \(r\) vanishing at \(r\) distinct arguments, forcing all its residues to vanish.

Thus
\[
 \delta_j=\frac{t_j-q_j}{q_j}\sim
   -\frac{c_j}{q_j Q_*'(q_j)}(q_j/q_r)^M.
\]
Since \(M\delta_j\to0\), the earlier amplitude expression gives \(\widehat a_j/a_j-1\sim M\delta_j\). The local phase decoder has relative error \(-i\delta_j/2+O(\delta_j^2)\). The jump decoder \(1/\widehat a_j^2\) has relative error asymptotic to \(-2M\delta_j\). In particular
\[
 \boxed{\frac{|\widehat u_{\rm jump}-u_j|}{|\widehat u_{\rm phase}-u_j|}\sim4M.}
\]
All these leading constants are unchanged by a fixed finitely supported edit. This sharper statement does not automatically extend to arbitrary weighted square-summable contamination.

[The independent constant calculation](Asymptotic.py) and [its output](Asymptotic.json) place the geometric thresholds at approximately 0.485638083, 0.694511181 and 0.775521241 for ranks 2, 6 and 10. All three supplied radii are strictly between adjacent poles, but only the first is above its geometric threshold. At rank 2, \(R=0.5\), the coefficient of \((q_1/q_2)^M\) in \(\delta_1\) is approximately \(-0.287574931745541-0.193917832972011i\). At \(M=320\), the observed phase error divided by the prediction is 0.99999980761. The jump error divided by its prediction is 0.98435436939. Their observed ratio is 1259.9738352, compared with the leading term 1280.

## 4. Numerical adversarial checks

[Independent.py](Independent.py) and [Independent.json](Independent.json) check all 21 cases from [Causal540](../Causal540.json). I used the supplied sample balls and reference brackets. I did not rerun the integration. The hashes of Causal.py, All.py, All.json and Errors.json agree with their records.

* In [Causal.py](../Causal.py), column \(j\) multiplies row \(k\) by \(R^k f_{k-r+j}\) for nonnegative indices, so the unknowns are coefficients of \(q^r,\dots,q\). Reversing the monic polynomial yields the unit-constant denominator. Its roots are reciprocals of the monic roots. The quantity named numScaled is the weighted residual including the startup terms. The reversed ordering, rotation and the negative residue sign agree with §2.
* The midpoint Cholesky preconditioner need only be an approximate basis. The verified Gram defect below 0.001 ensures that its transformed columns are linearly independent, so the basis change preserves the exact minimizer. Coefficient overlap in the direct product check is a consistency check. The derivation from the normal equations establishes the coefficient identity.
* My independent implementation uses ascending powers and the denominator directly. It builds a basis from approximate denominator roots, certifies a left inverse of the resulting Gram matrix by the infinity-norm defect, and bounds the correction from the residual gradient. It then tests Rouché on each disk of radius \(10^{-130}\) in the original \(q\)-plane. All fitted roots are separately enclosed with strict modulus order. Every reported jump error, phase error, recovered second root and minimized energy overlaps the independent result. These checks include both versions of the rank-ten data.
* The stored rad is an unrounded internal radius. The recovered coordinates rounded for display to 80 significant digits generally enclose a wider ball. The edit at indices 1, 5 and 11 is one deterministic finite edit. It does not model independent errors of fixed relative size across the infinite sequence. The first two pole locations are tested across the 0.4 and 0.5 cuts in every supplied case. The argument does not require all fitted degree-\(r\) roots to be within the fitting radius for a short prefix.

These are written proofs and interval checks, with no new Lean builds.


## 5. Joint phase and jump correction

[Combined.py](../Combined.py) has the correct sign and denominator. Write \(\Delta=\operatorname{Log}(t_j/q_j)\). Section 2 gives \(\widehat a_j/a_j=e^{M\Delta}(1+\epsilon_M)\) with \(\epsilon_M=o(d_j^M)\) for a fixed weighted square-summable error stream. In the clean or finitely edited case above the geometric mean, \(\epsilon_M=O((p_j/p_r)^M)\) by §3. In both cases \(M\Delta\to0\). For all sufficiently large \(M\) the rotated phase stays on its branch and the jump-to-phase ratio stays near one. Therefore
\[
 \frac{u_P}{u_j}=e^{-i\Delta/2},\qquad
 \operatorname{Log}\frac{u_J}{u_P}
 =-\frac{4M-i}{2}\Delta-2\operatorname{Log}(1+\epsilon_M).
\]
The corrected value divided by \(u_j\) is exactly \(\exp(2i\operatorname{Log}(1+\epsilon_M)/(4M-i))\). This cancels the full pole displacement in log coordinates, giving \(o(d_j^M/M)\) and respectively \(O((p_j/p_r)^M/M)\). A finite prefix still requires the branch checks. The conclusion compares asymptotic orders and does not assert strict improvement for every finite dataset.

I reran the [independent ascending-order calculation](Independent.py) at 640 digits on all eight requested cases in [Combined540.json](../Combined540.json), both \(M=203,320\), both edits and both extra radii. I evaluated the exponent multiplier as \((1-4Mi)/(16M^2+1)\). The estimates, phase and jump errors, corrected errors, improvements and normalized gaps all overlap. At \(M=320\) the clean corrected errors were approximately \(1.22544\cdot10^{-67}\) for rank 6 at 0.70 and \(7.04570\cdot10^{-80}\) for rank 10 at 0.78. The respective phase-to-corrected error ratios were 65.07 and 51.56. With the three edited coefficients the ratios were 68.86 and 58.12.

## 6. Fitting at or above the next pole radius

For **fixed degree** \(r\), clean data plus a fixed additive error analytic on some disk of radius strictly larger than \(p_r\) suffice. In particular an error analytic on the open unit disk qualifies. Analyticity merely up to the open disk \(|q|<p_r\) would allow an extra pole of higher order on its boundary. In this section the remainder estimates in §3 hold with \(p_{r+1}\) in the error replaced, if needed, by any fixed radius strictly between \(p_r\) and the smaller of \(p_{r+1}\) and the error radius.

For fixed \(R>p_r\), the proposed norm comparison works. The competitor \(Q_*\) costs \(O((R/p_r)^M)\) in norm. On the last \(r\) rows the same Vandermonde argument as in §2 gives \(|Q_M(q_j)|\le C(1+\|Q_M\|_{\rm coeff})(p_j/p_r)^M\). Interpolate at zero and the \(r\) poles to absorb the decaying coefficient of \(\|Q_M\|_{\rm coeff}\). At \(R=p_r\) this comparison alone incurs \(\sqrt{M+1}\).

**The loss at equality can be removed.** In the scaled normal equations of §3 let \(p_r\le R\le1\), allowing \(R\) to depend on \(M\). Then \(b=R/p_r\ge1\). The column error is at most \(C d_j^M b^k\le C(p_j/p_r)^M\) per entry, so even its \(\ell^1\) norm tends uniformly to zero. In reversed coordinates the main columns have a common summable geometric majorant since \(p_{r-1}/p_r<1\). After dividing the fixed term by \((R/q_r)^M\), its entries are bounded uniformly and at every fixed reversed index \(h\) equal \(C(q_r/R)^h+o(1)\) uniformly. This proves the same limiting Gramian and right-hand side as in §3, evaluated at the current \(R\). The limiting Gramian is uniformly invertible by compactness. The Cauchy determinant argument still applies since \(p_i p_r/R^2<1\) for \(i<r\). Thus the sharp nonzero leading coefficient holds throughout this interval, including equality, and the phase and corrected errors are respectively
\[
 O((p_j/p_r)^M),\qquad O((p_j/p_r)^M/M).
\]
The full-prefix energy can diverge. Uniform numerator convergence to \(Q_*G\) still follows on smaller closed disks strictly inside \(p_r\) by the exact truncated identity in §2, first bounding on a slightly larger circle avoiding the poles. No extension of the rational approximation across the next pole is needed.

**Independent selector check.** I rebuilt the weighted design and Gram matrices directly and used successive Hermitian Schur pivots at 640 decimal digits. At \(M=203\) this reproduced the three pairs in [Select640](../Select640.json), namely \((5/16,3/8)\), \((15/32,1/2)\), \((103/128,13/16)\). The [independent denominator calculation](Independent.py) adapted in memory for degree 10 at \(R=13/16\) gave jump, phase and corrected second-root errors approximately \(6.87864010943\cdot10^{-49}\), \(8.72707353470\cdot10^{-52}\), \(2.81612483582\cdot10^{-53}\). All three and the corrected complex point overlap the saved results. Independent cosine-root brackets give true pole counts **17, 15, 13, 12, 12** in the respective degree-ten fitting disks at heights 100, 153, 203, 240, 320. These finite degree labels underestimate the counts. The larger-radius theorem explains why a selected interior pole can nevertheless be recovered accurately.
