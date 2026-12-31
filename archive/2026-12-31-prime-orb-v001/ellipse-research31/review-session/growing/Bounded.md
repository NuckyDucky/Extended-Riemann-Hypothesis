# A bounded analytic filter is determined by the surviving jumps

Use [CalibrationReview](CalibrationReview.md) with \(K=AH+B\) on the open unit disk. Assume \(A\) is bounded, holomorphic and not identically zero, and \(B\) is holomorphic. **All surviving complex jumps determine \(A\) uniquely.** No bound on \(B\) is needed. The numerical size of a bound \(M\ge\|A\|_\infty\) is needed for a finite error certificate.

For each visible pole, the two inner-minus-outer moments give \(q_j=J_1/J_0\) and \(d_j=J_0\). The radius inversion in the calibration review gives \(u_j\), its original index and hence \(c_j=u_j^{-1/2}\) on the prescribed branch. Thus the data supply \(a_j=A(q_j)=d_j/c_j\). These are complex values. Magnitudes alone would leave at least a constant phase ambiguity.

## Exact reconstruction and finite uncertainty

For a finite set \(S\) of sampled sites put
\[
 P_S(z)=\prod_{j\in S}\frac{z-q_j}{1-\bar q_jz},\qquad
 L_j(z)=\frac{P_S(z)}{(z-q_j)P'_S(q_j)},\qquad I_S(z)=\sum_{j\in S}a_jL_j(z).
\]
Use the removable values at the nodes. Any known erased sites can also be included with value zero. For approximate values \(|\widetilde a_j-a_j|\le\epsilon_j\) at **exact nodes**, the same formula gives
\[
 \boxed{|A(z)-\widetilde I_S(z)|\le
 \frac{M|P_S(z)|}{\sqrt{1-|z|^2}}+
 \sum_{j\in S}\epsilon_j|L_j(z)|.}
\]
Indeed the residue theorem applied to \(A(\zeta)/(P_S(\zeta)(\zeta-z))\) on a circle enclosing the nodes and \(z\) gives \((A(z)-I_S(z))/P_S(z)\). Move the circle to radius one from below. The finite product has modulus tending uniformly to one there, and the Cauchy kernel has limiting normalized square norm \((1-|z|^2)^{-1/2}\). The noise term follows by linearity. This bound does not price errors in node locations. The cardinal factors can amplify value errors.

At zero the first term is \(M\prod_{j\in S}p_j\), where \(p_j=|q_j|\). This is the sharp worst-case absolute error over filters of norm at most \(M\) given their exact values at a fixed list of sites. For \(0<\delta<M\), the two filters \(\delta\pm(M-\delta)P_S\) agree at all samples, have nonzero sampled values and differ at zero by \(2(M-\delta)|P_S(0)|\). Send \(\delta\downarrow0\). If some sampled sites must be erased, replace the common constant by \(\delta P_E\), with \(E\subset S\) the prescribed erasures.

## Why the tail disappears

Jensen's formula, after removing any zero at zero, gives
\[
 \sum_{j:A(q_j)=0}-\log p_j<\infty.
\]
For the full sequence write \(n=j+1\). The quartet strip gives \(x=\Re u_j=\pi n+O(1)\). From \(\sinh^2 y=x^2+y^2-\cos^2 x\), \(y=\Im u_j=O(\log x)\), then \(y=\log(2x)+O(\log^2x/x^2)\). Consequently
\[
 \lambda_j=-\log p_j=2\arctan(y/x)=
 \frac{2\log(2\pi n)}{\pi n}+O(\log(2n)/n^2).
\]
Summation gives \(\sum_{j<N}\lambda_j=\log^2(2\pi N)/\pi+C+o(1)\), since the displayed errors are summable and the leading term has integrable absolute derivative on \([1,\infty)\). Subtracting all erased terms changes only the constant. For \(S_N=\{j<N:A(q_j)\ne0\}\),
\[
 \boxed{|P_{S_N}(0)|\sim C_A\exp[-\log^2(2\pi N)/\pi]},\qquad 0<C_A<\infty.
\]
The same asymptotic holds if \(N\) counts survivors instead, since only \(o(N/\log N)\) of the first \(N\) sites are erased. That count follows by bounding any late tail of the convergent erased sum below by its deletion count times \(\lambda_{N-1}\).

For every fixed \(s<1\) the leading exponent is also sharp uniformly on \(|z|\le s\):
\[
 \log\sup_{|z|\le s}|P_{S_N}(z)|=-\pi^{-1}\log^2 N+O_{s,A}(\log N).
\]
For the upper bound omit finitely many initial factors of modulus at most one. For the rest write \(q_j=e^{-\lambda_j+i\theta_j}\). Taylor expansion in \(\lambda_j\) gives the log modulus of one factor as
\[
 -\lambda_j\frac{1-|z|^2}{|e^{i\theta_j}-z|^2}+O_s(\lambda_j^2).
\]
The squared errors sum, and the erased leading terms contribute only a bounded amount. Replace \(\theta_j=2\log|u_j|\) by \(2\log(\pi n)\), at summable cost. The Poisson kernel above minus one has mean zero in its angular variable and a uniformly bounded primitive. Its sum weighted by \(\log(2\pi n)/n\) differs from the corresponding integral by \(O_s(1)\), by the integrable derivative bound \(O_s(\log(2x)/x^2)\). With \(v=\log(\pi x)\), the integral is a linear weight times a periodic mean-zero function, hence \(O_s(\log N)\) by integration by parts. The value at zero supplies the lower bound.

Thus the exact interpolants converge locally uniformly to \(A\). Equivalently, two bounded candidates agreeing at the surviving sites have a difference with a divergent Jensen zero sum unless identical. This recovers the whole filter, including zero multiplicities. **An erased pole is identified by a filter zero at a genuine cosine site.** Other zeros are irrelevant. To recover erased roots one uses the fixed cosine geometry, for example the radius inversion at that site. A canceled pole does not reappear as a singularity of \(K\). If the entire observed germ is known, \(B=K-AH\) follows as well. Jumps alone do not determine \(B\).

## Limits of the conclusion

For an untested site \(w\), the filters \(\delta\) and \(\delta(1-P_S(z)/P_S(w))\) agree on \(S\) and differ on erasing \(w\). Both obey the same positive norm cap if \(\delta\) is sufficiently small. Thus finite jumps alone cannot certify every erasure, and an error disk containing zero does not prove equality.

Without a growth restriction, let \(W\) be the disk-holomorphic canonical product in [CalibrationReview](CalibrationReview.md) vanishing at every site, with \(W(0)=1\). Then \(WH\) is holomorphic throughout the disk. Replacing \((A,B)\) by \((A+W,B-WH)\) preserves **all of \(K\)**. Even the entire germ cannot distinguish those filters in the unrestricted holomorphic class. The boundedness assumption is a sufficient uniqueness condition. The proof also works for any class whose nonzero pairwise differences have finite Jensen zero sums.
