# What is uncertain in the second-root estimate?

**The calculation at height 200 is accurate enough to see the error from the finite window.** With the original four-reading formula, that error is about \(6.39846\cdot10^{-17}\). The certified numerical radius of the unrounded estimate is below \(6.2\cdot10^{-62}\). The first number tells us how far the formula's answer is from the root. The second tells us how tightly we computed that answer.

## What was measured

The measurements here are evaluations of a mathematical integral. We used real-axis quadrature and complex interval arithmetic. There is no empirical noise distribution. Our separate \(10^{-40}\) relative perturbation experiment asks how much an adversary could change the result if allowed that much uncertainty in each observation.

| Starting height \(N\) | Max relative radius of the four computed readings | Absolute numerical radius after decoding | Absolute distance from the true second root |
|---:|---:|---:|---:|
| 100 | \(<5.10\cdot10^{-129}\) | \(<1.88\cdot10^{-108}\) | \(1.37503\cdot10^{-8}\) |
| 141 | \(<1.92\cdot10^{-150}\) | \(<9.81\cdot10^{-122}\) | \(5.27343\cdot10^{-12}\) |
| 143 | \(<1.65\cdot10^{-148}\) | \(<8.98\cdot10^{-120}\) | \(3.59293\cdot10^{-12}\) |
| 200 | \(<1.52\cdot10^{-101}\) | \(<6.17\cdot10^{-62}\) | \(6.39846\cdot10^{-17}\) |
| 209 | \(<2.06\cdot10^{-94}\) | \(<6.81\cdot10^{-53}\) | \(1.13808\cdot10^{-17}\) |

The 100 row uses [grid 360](../quadrature/Samples360.json). The other rows use [grid 480](../quadrature/Samples480.json). The runs used different quadrature settings. Radii include integration truncation, discretization, storage of the input balls and interval evaluation of the full decoder. The small radii refer to computations before rounding values to a few displayed digits. The distances are rounded. These are deterministic enclosures.

## Why errors can behave so differently

For \(x,y,z,t\) the four consecutive observations, define
\[
 R=t-z^2/y,\qquad Z=\frac{xR}{xz-y^2}.
\]
With the first three exact, changing the last by \(\eta\) gives \(\Delta Z/Z=\eta/R\). At 200 the ratio \(|R/t|\) is \(3.63581001584\cdot10^{-39}\). A permissible relative error of \(10^{-40}\) in \(t\) alone can change the raw shift by \(2.7504\%\). The actual integral calculation encloses each observation far more tightly. At 209 the stress test permits zeroing the shift. The unperturbed integral remains well resolved there.

A **common multiplier** cancels at every rank. More generally, replacing \(F(k)\) by \(c d^kF(k)\) for \(c,d\ne0\) multiplies \(H_r(N)\) by \(c^r d^{rN+r(r-1)}\), by extracting factors from rows and columns. Therefore \(Z_n\) changes to \(d Z_n\) exactly. If \(d=e^\beta\) and the rotated logarithm remains on its original branch, the decoded value is multiplied by \(e^{i\beta/2}\).

For arbitrary errors write the four multiplicative changes as \(e^{b_j}\), \(j=0,\ldots,3\), set \(d_j=b_{j+2}-2b_{j+1}+b_j\), and put \(\lambda_0=xz/(xz-y^2)\), \(\lambda_1=yt/(yt-z^2)\). Factoring out the two outside multipliers in each determinant gives
\[
 \frac{Z'}Z=e^{b_3-b_2}
 \frac{1+(1-\lambda_1)(e^{-d_1}-1)}
      {1+(1-\lambda_0)(e^{-d_0}-1)} .
\]
This is exact whenever the displayed ratios exist. **The large amplification multiplies second differences of the logarithmic errors.** A constant offset disappears. A linear trend leaves just its one-step multiplier. Abrupt changes can be costly. With the same \(10^{-40}\) upper budget, a real logarithmic slope \(5\cdot10^{-41}\) centered on the four tags moves the decoded root by about \(1.60\cdot10^{-40}\) at 200. A permitted change to the last tag alone can move it by \(0.08921\).

If \(|d_j|\le\kappa_j\), put \(p_j=|1-\lambda_j|(\exp(\kappa_j)-1)\). When both \(p_j<1\), define
\[
 D=|b_3-b_2|-\log(1-p_0)-\log(1-p_1).
\]
If \(D\) is below the distance in argument to the rotated logarithm cut, then \(|Y'-Y|\le |Y|(\exp(D/2)-1)\) for the decoded estimate \(Y\). This follows by the logarithm series in each factor. Thus bounds on differences between errors can be more informative than a single precision figure.

## A check that starts from the estimate

The unit-coupling targets solve \(\cos u=\pm u\). We computed the ratio and decoded it before importing any reference roots. Given this value \(Y\), take \(f(z)=\cos z-\sigma z\) with the sign \(\sigma\) giving the smaller residual. In these second-root checks \(\sigma=+1\). Set \(q=|f(Y)|/|f'(Y)|\), \(r=q(1+8q)\). Each sample passed
\[
 |f(Y)|+\tfrac12r^2\cosh(|\Im Y|+r)<r|f'(Y)|.
\]
The Taylor remainder bound and Rouché's theorem show that the disk about \(Y\) contains exactly one root of that equation. Only then did we read an independently bracketed second root to check the index and the distance. At 200 this gives an independent distance upper bound of \(6.399\cdot10^{-17}\). The local existence argument alone does not label the root.

## What changes with the assumed data quality

For a practical precision check, ask how small a relative tolerance makes every allowed input error move the answer by less than the error already present with perfect arithmetic. The table gives the **least integer \(d\)** for which \(|\delta F_k|\le10^{-d}|F_k|\) guarantees that comparison. The target is the clean finite-window error at that same height.

| Starting height | All four readings may vary | Only the last may vary |
|---:|---:|---:|
| 100 | 29 | 28 |
| 141 | 40 | 39 |
| 143 | 41 | 40 |
| 200 | 56 | 56 |
| 209 | 59 | 58 |

At 200, the \(10^{-56}\) budget for all four limits the displacement to \(4.858\cdot10^{-17}\). The \(10^{-55}\) budget allows a displacement above \(4.857\cdot10^{-16}\). Compare both with the clean \(6.39846\cdot10^{-17}\) error. The certified input radii at 200 are below \(1.52\cdot10^{-101}\), leaving over 44 decimal orders of margin. A working precision setting by itself would not certify those input radii.

For each entry we used section 4 of [the sensitivity proof](Precision.md) centered on the clean estimate, so the bias term in the linear response is zero. The upper bound at \(d\) falls strictly below the clean error. The lower bound at \(d-1\) exceeds it. The allowed error disks are nested, which proves minimality over integer exponents. Both the 340- and the 420-digit runs give the same rows.

If every reading is exact, the original estimator converges at each fixed rank. The precise finite optimum depends on the error model. With an imposed complex relative tolerance \(10^{-40}\), the [full calculation](Precision.md) proves the best start is 143 if only the last observation can be perturbed, or 141 if all four may be perturbed independently. Those optimal starts do not apply to the much smaller computed radii in the table. For an earlier exact four-reading window, dropping a suspect later reading is always an option.

[Calculation](Uncertainty.py) · [340 digits](Uncertainty340.json) · [420 digits](Uncertainty420.json) · [Integral error proof](../quadrature/Report.md) · [Lean last-sample theorem](../last-tag/LastTag31.lean) · [Independent conditioning review](Referee.md)
