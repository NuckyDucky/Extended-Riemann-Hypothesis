# The relative Mellin term \(J(s;1)\)

I use the exact logarithm of the determinant ratio on the negative ray. At unit coupling the factorization is

$$
E(-t)=\cosh^2\sqrt t\,\bigl(1+h(t)\bigr),\qquad
h(t)=t\,\operatorname{sech}^2\sqrt t.
$$

The double half-integer reference has squared roots \(\pi^2(n+1/2)^2\). Writing \(n+1/2=(2n+1)/2\) turns its root sum into a sum over odd integers. The logarithmic derivative of the ratio \(1+h(t)\) accounts for the change in the determinant. Integration by parts in the Stieltjes transform gives the contribution

$$
J(s;1)=\frac{s\sin\pi s}{\pi}\int_0^\infty t^{-s-1}\log(1+h(t))\,dt
\qquad(\Re s<1).
$$

Taylor subtraction at zero and cancellation by the sine give the entire continuation. In \(0<\Re s<1/2\) the identity \(\mathcal Z(s;1)-J(s;1)=2\pi^{-2s}(2^{2s}-1)\zeta(2s)\) gives equality of the two spectral readings at each halved ordinary zero, with the same order of vanishing of their difference. [Determinant derivation](quartet-spectrum.md#eq-21) · [Mellin continuation](../../lean/SuperZeta/MellinContinuation.lean#L203) · [Equality and multiplicity](../../lean/SuperZeta/UnitSpectrum.lean#L56)

## Real readings and a positive series

For real \(0<s<1\), Lean proves \(J(s;1)>0\). Both the Mellin weight and \(\log(1+h(t))\) are positive for \(t>0\), and \(s\sin(\pi s)>0\). The same positivity theorem applies to the kernel with \(q\,h(t)\) for every real inverse squared coupling \(q>0\). Conjugation of the integral gives \(J(\overline s;1)=\overline{J(s;1)}\) on \(\Re s<1\), the domain checked by Lean for the continued term. The Taylor coefficients give \(J(1;1)=1\) and \(J(2;1)=3\). [Positivity and conjugation](../../lean/SuperZeta/CorrectionKernel.lean#L42) · [Integer evaluation](../../lean/SuperZeta/MellinContinuation.lean#L224) · [Second coefficient calculation](gaussian-ideals-and-super-zeta.md#L44)

I put \(r=h/(h+2)\), so \(0\le r\le1/5\) on the whole ray. The positive series

$$
F=\log(1+h)=2\sum_{k\ge0}\frac{r^{2k+1}}{2k+1}
$$

has a pointwise remainder \(0\le F-F_N\le25^{-N}F\) after keeping the first \(N\) terms. Lean checks the bound for every \(t\ge0\) and every \(N\). Consequently, on real \(0<s<1\) the same kernel replacement has relative error at most \(25^{-N}\) after integration. At a complex input \(s\) with \(\Re s<1\), the triangle inequality instead gives an absolute bound, \(25^{-N}|s\sin(\pi s)|/\pi\) times the positive integral \(\int_0^\infty t^{-\Re s-1}F(t)\,dt\). [Positive series and pointwise remainder](../../lean/SuperZeta/MellinKernelSeries.lean#L57)

## The high band in the reflected chart

Write \(u_1\) for the first upper quartet root. For \(7/32\le\Re s\le9/32\) and \(T=\Im s\ge100\), Lean proves

$$
\left|\mathcal Z(s;1)-J(s;1)\right|\le36T+48,\qquad
\left|\frac{J(s;1)}{u_1^{-2s}}-1\right|<\frac1{64}.
$$

The ordinary-zeta factor has a linear bound here by the floor-integral formula. The original spectrum has an independent first-quartet estimate with error at most \(70(T+2)e^{11T/10}\). Since \(|u_1^{-2s}|\ge e^{5T/4}/3\), both contributions to the error in \(J/u_1^{-2s}\) are smaller than \(1/128\). The same growing quartet term controls both chart readings. In this band \(J(s;1)\ne0\) and the exact quotient \(\mathcal Z(s;1)/J(s;1)\) equals one exactly when \(\zeta(2s)=0\). The estimates allow the quotient to be very close to one away from its exact contacts. [Ordinary-factor and relative bounds](../../lean/SuperZeta/CorrectionHighBand.lean#L10) · [Nonvanishing and quotient](../../lean/SuperZeta/CorrectionHighBand.lean#L83) · [Reflected chart](reflected-quarter-line.md)

## Proof and numerical replays

The three Lean proof modules add 13 theorem declarations, including two private lemmas. The 11 public transitive axiom reports list only \(\texttt{propext}\), \(\texttt{Classical.choice}\), and \(\texttt{Quot.sound}\). The three source modules and their project imports contain zero \(\texttt{sorry}\) or \(\texttt{admit}\), no project-declared axioms, and no import of an \(\texttt{external.lean}\) module. The package audit checked 1,945 theorem declarations in a cache-backed replay under Lean 4.19.0 and mathlib revision \(\texttt{c44e0c8e}\). [Core statements](../../lean/SuperZeta/Results.lean) · [Lean audit receipt](../../verification/mellin-interaction/lean-4.19-audit.txt)

A separate 224-bit Arb calculation integrates the logarithmic ratio on the real ray with explicit bounds on both tails. At the first ordinary zero halved it encloses the common reading at approximately

$$
-3607.867042135904001+1800.527662639399375\,i.
$$

At \(s=1/4\) it encloses \(J\) near \(0.07584530827250889\), and at \(s=1/2\) near \(0.28998773764948358\). Four positive-series terms give a relative error below \(3.402\times10^{-8}\) at \(s=1/4\). Eight terms at the first ordinary zero halved give an absolute error below \(7.971\times10^{-6}\). The same replay computes the first six integer values by exact rational recurrences for the two determinant traces. [Runnable Arb verifier](../../verification/mellin-interaction/check_correction.py) · [Numerical and exact output](../../verification/mellin-interaction/correction_values.json)
