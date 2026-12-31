# Independent Mellin measurements

The [earlier numerical test](../../hex-final31/Report.md) used the known spectral series to enclose the input. This experiment computes the input from the defining integral. [Direct.py](Direct.py) uses no root data. [Measured.py](Measured.py) reads its output and infers roots from the two quaternion channels. Only [Compare.py](Compare.py) opens the separate spectral reference. The numerical implementation and the following bounds have been reviewed mathematically. They are outside Lean.

## Normalization

Set \(s=1/4+iT\), \(T\ge0\), and \(x=e^u\). At this real part [entireCorrection_eq](../../grand-rh-publish/lean/SuperZeta/MellinContinuation.lean#L215) and [sqrt_transform](../../grand-rh-publish/lean/SuperZeta/Reference.lean#L172) give
\[
 F(T)=\frac{2s\sin(\pi s)}{\pi}\int_{\mathbb R}g_T(u)\,du,
 \qquad g_T(u)=e^{-2su}\log(1+(x/\cosh x)^2).
\]
The sign is negative in the exponent. The factor two comes from the original square-root substitution.

## Discretization

On \(|\Im u|\le1/2\), put \(r=e^{\Re u}\). Then \(\Re x\ge7r/8,\ |\Im x|\le r/2\). Hence
\[
 |\cosh x|^2=1+\sinh^2(\Re x)-\sin^2(\Im x)
 \ge1+\tfrac{33}{64}r^2+\tfrac{(7/8)^4}{3}r^4>\tfrac43r^2 .
\]
The last step follows by AM–GM on the constant and quartic terms. The logarithm is analytic there since its argument is within \(3/4\) of one. The constant and quartic terms separately give
\[
 |\log(1+(x/\cosh x)^2)|\le4\min(r^2,6r^{-2}).
\]
The integral of the absolute value on every horizontal line of this strip is bounded by \((8/3+48/5)e^T<13e^T\), splitting at \(\Re u=0\). For spacing \(1/m\) this gives
\[
 \left|\int g_T-\frac1m\sum_{j\in\mathbb Z}g_T(j/m)\right|
 \le \frac{26e^T}{e^{\pi m}-1}.
\]
Indeed each nonzero Fourier term at frequency \(km\) is at most \(13 e^{T-\pi |k|m}\) by contour translation. Summing gives the bound. This is also [Trefethen and Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=17).

## Finite sum

Keep the two endpoints and all nodes between \(-A\) and \(B\). For this grid both \(mA,mB\) are integers. On the left the elementary majorant \(e^{3u/2}\) gives a discarded sum at most \(e^{-3A/2}/(3/2)\). The baseline uses \(A=306, B=6\) at \(N=100\). On the right use \(4e^{3u/2-2e^u}\) and its tangent exponential at \(B\). The omitted bound is
\[
 4e^{3B/2-2e^B}/(2e^B-3/2).
\]
The production runs take \(B=9\). Crucially all error radii enter **before** multiplication by \(2s\sin(\pi s)/\pi\).

To accelerate the left half, let \(y=x^2\) and \(D(y)=\cosh^2\sqrt y\). The coefficients of \(D\) past its initial one are \(2^{2j-1}/(2j)!\). Compute the first \(J\) Taylor coefficients \(c_j\) of \(\log(D(y)+y)-\log D(y)\) with rational arithmetic by differentiating each formal logarithm. On \(|x|=1/2\), \(|\cosh x|^2\ge3/4\) and the original log has modulus below one. Cauchy's estimate gives \(|c_j|\le4^j\). For each retained term with \(p_j=2j-2s\) the infinite grid contribution left of \(-A\) equals
\[
 c_j\frac{e^{-p_j A}}{m(e^{p_j/m}-1)}.
\]
Using \(A=14,\ \nu=2(J+1)-1/2\), bound the rest by
\[
 \frac{4^{J+1}e^{-\nu A}}{\nu(1-4e^{-2A})}.
\]
Here the \(1/\nu\) bounds the grid tail of the increasing exponential by its integral. The code evaluates the central grid as a balanced polynomial in \(\exp(-2iT/m)\). This limits the overestimation caused by repeated rotations of rectangular complex balls.

## Cross-checks

Each primary run evaluated 10 unit tags and 9 of each fractional kind. The repeat used 10 of all three kinds so that both ordered quaternion tests could use all five ranks. All 140 shared enclosures overlap across these five pairs. At height 100 the separate, unaccelerated calculation supplied 28 more overlapping observations. Each height also gave overlapping complex determinant outputs on both grids. The two additional shifted tags per repeat have no counterpart in the primary calculation.

| Start \(N\) | Primary digits, \(m\) | Repeat digits, \(m\) | Repeat grid points | Repeat seconds |
|---:|---:|---:|---:|---:|
|100|285, 194|325, 220|5,061|0.36|
|200|405, 327|450, 353|8,120|0.67|
|400|735, 610|775, 640|14,721|2.25|
|600|1,025, 881|1,060, 913|21,000|4.46|
|800|1,320, 1,160|1,380, 1,200|27,601|8.04|

Wall times are one run per setting on this machine, including the complex estimates and JSON output. The 235-digit baseline took about 2.6 s for 52,417 grid points in the initial run. The 285-digit accelerated version took 0.30 s, inclusive of computing 28 observations. Settings differ. No claim of optimality.

## Measurement and reference

[Measured.json](Measured.json) stores the finite decoded estimates. The tiny radii on these values account for integration and computation only. The difference from the limiting root is usually much larger. [Comparison.json](Comparison.json) includes that difference, measured against the existing bisection enclosures. Both sources of uncertainty enter the comparison. No additional random noise is injected in this direct test.

The fifth root at \(N=800\), from the unit and \(1/\pi\) channels, has error within \(2.21036290\cdot10^{-18}\) rounded to nine significant figures. The earlier fixed-noise test is a different experiment. [Alias.py](Alias.py) modulates these measured channels by the exact factor \(e^{2\pi i mT}\), with \(m\) an integer. It re-runs the quaternion pivot inversion separately for each channel. These are synthetic variations of one set of integrals. [Paint.py](Paint.py) converts the measured windows to ordered unit-quaternion paths and checks the recovery from successive positions only.

Use the commands in [Run.ps1](../Run.ps1) from the workspace with the existing python-flint 0.9.0 environment. The script writes to a fresh destination and leaves these records untouched.

