# The size of a common error in the two recursions

Use the unnormalized stationary recurrence in [Stationary](Stationary.md). Add the **same** bounded function e to the two right-hand sides, with \(0\le e\le1\) and e supported on \(1<x<e^c\) for any fixed \(c>0\). No smoothness is imposed on e. Let \(N_+\) be the supremum of the increase in the coupled reading at Z, and \(N_-\) the supremum of the decrease. Then for the original fixed cutoff of [Joint](Joint.md), for each sign,
\[
 m\le\liminf\frac{\log(N_\pm/Z)}{L\log h/h}
   \le\limsup\frac{\log(N_\pm/Z)}{L\log h/h}\le m+1.
\]
For the inert correction with the width w of [JointWidth](JointWidth.md) one has
\[
 \log(N_\pm/Z)\asymp (L/h)(1+\log(h/w)).
\]
The upper bounds hold also if errors are allowed at all states. Thus the previously proved amplification estimates have the right order in the exponent even for common, nonnegative perturbations on a fixed initial interval. The perturbations may be chosen separately at each Z. This does not assert that rounding errors or errors from a smooth approximation align in this manner. The corresponding earlier result for different recursions appears in [DelayReview](../concave/DelayReview.md).

## Proof

Write \(f=b_0^{*-1}-b_1^{*-1}\), using the actual tapered tables as appropriate. Linearity and convolution give the exact output change \(\sum_n f(n)e(Z/n)\). Distinct n give distinct arguments. Thus \(N_\pm\) are the respective positive and negative sums of f over \(Z e^{-c}<n<Z\). The upper bounds follow from Joint and JointTaper.

For the lower bounds choose a fixed nonzero nonnegative Gevrey-\(3/2\) bump V of height at most one strictly inside \(e^{-c}<x<1\). With the restricted alphabets and variable w of the marked power series in Joint, the coefficient of degree r in the twisted difference of the two **inverse** series is
\[
 (-1)^r\left[
       \frac{(2U/A_0)^r}{A_0}
      -\frac{(-U/A_1)^r}{A_1}\right].
\]
For the wide taper use \(E U_*\) from JointWidth in place of U. The proof of the restricted absolute lower estimate in each note works with this substitution, as follows.

* There is no factor \(1/r\), and the Mellin numerator is \(\widehat V\) alone since no logarithm is needed. For the mass term its new prefactor \(A_0(\sigma)^{-1}>0\) is polynomially bounded in h and bounded below by a reciprocal polynomial. Uniformly on the line, \(|A_0(\sigma+it)^{-1}|/A_0(\sigma)^{-1}\ll1\) by the absolute inverse comparison. The corresponding ratio with \(A_1(\sigma+it)^{-1}\) in the numerator is also bounded, including the fixed local factor at d. All these bounds follow from the absolute residual estimates in the respective notes.
* In the central region, the logarithmic derivative of \(1/A_0\) is \(O(h)\) in a disk of sufficiently small constant radius divided by h. This follows from the d factor, the split prime sum with one log weight and the uniform relative error in a slightly larger disk. Hence at \(t=y/\sqrt{rv}\) its ratio to the central value tends to 1 for fixed y. The same bounds and characteristic gaps dominate all other regions, including the second row.
* The resulting absolute lower bound for \(\sum_n |f(n)| V(n/Z)\) is \((1+o(1)) Z^\sigma M^r\widehat V(1)/(A_0(\sigma)\sqrt{2\pi r v})\). Its exponent is unchanged in both cases. This uses the full stationary recurrence down to \(x\le1\). A different rule that replaces values below H by external base data would change the transfer operator.

To separate the two signs, \(\sum_n f(n)V(n/Z)\ll Z L^{m+1}\) suffices. In this last step one can use a bump of Gevrey order \(q_0=\min(q,3/2)>1\) throughout the proof instead, keeping all earlier tail estimates since its Fourier decay is at least as fast. Such a bump is obtained by replacing the endpoint inverse squares in Joint by sufficiently high even inverse powers, using the same Cauchy estimate. Mellin-invert the inverse difference at 4 and truncate at \(C_T L^q\). The errors cost \(O(1)\) for sufficiently large fixed constants. On the rectangle from 4 to \(1+1/L\), [JointModes (2)](JointModes.md) and the Euler inverse bound \(|1/(DF_i)|\ll L^{m+1}\) ensure that the two short inverses are analytic and bounded by \(O(L^{m+1})\). The horizontal integrals cost \(O(1)\) by the same Fourier bound. The new vertical line gives \(O(Z L^{m+1})\) as claimed. As in JointModes take a sufficiently large fixed H multiplier for this comparison. The signed reading is negligible compared with the proved total variation, so each weighted sign contributes half to relative \(o(1)\). Removing the bounded weight V in the positive and negative sums separately proves the result.
