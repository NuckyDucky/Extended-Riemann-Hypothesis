# Unit-coupling Mellin integrals at heights 0 through 320

[All.json](All.json) contains 321 consecutive readings in the same T, value, rel schema as [Direct.json](../../recheck/Direct.json). The value is a pair of outward real and imaginary decimal balls. At 760 decimal digits after reloading, the largest absolute radius is less than $2.589\cdot10^{-173}$ for the whole file and less than $9.504\cdot10^{-438}$ through height 153. The SHA-256 of All.json is `0994d52583a25ad3d824fa9d65974a8f5d23b9ad9dd1f247d685635c710b4278`.

[All.py](All.py) uses one python-flint 0.9.0 thread at 700 decimal digits. It reads no previous observations and uses no root or spectral data. [Verify.py](Verify.py) checks the hashes, ordering, finiteness, radii and containment by every older ball in Direct.json and [Samples480.json](../../quadrature/Samples480.json). The 173 checks passed at all 167 distinct overlapping heights. [Verification.json](Verification.json) records the results. Use at least 640 decimal digits when reading the enclosures to retain their precision. Downstream operations may require additional precision.

## Error control

The [derivation and strip proof](../../quadrature/Report.md) give, for $s=1/4+iT$,
\[
 F(T)=\frac{2s\sin(\pi s)}{\pi}\int_\mathbb R
 e^{-2sy} H(e^y)\,dy,\qquad
 H(x)=\log(1+x^2/\cosh^2x).
\]
The infinite trapezoidal grid has $h=1/1000$, and the finite central sum uses all 13,001 nodes $-6\le jh\le7$, including both endpoints. The strip error is at most $16e^{T/2}/(e^{500\pi}-1)$ and the omitted right sum at most $(2e^7+1)e^{-2e^7}$. The proof from the earlier computation also covers $T=0$.

For $|x|\le1/2$ we have $|\cosh x|\ge2-\cosh(1/2)\ge5/6$ by the absolute series. Consequently $|x^2/\cosh^2x|\le9/25$ and $|H(x)|\le9/16$. The principal logarithm is analytic and even there. Cauchy's bound for $H(x)=\sum_{j\ge1}c_j x^{2j}$ gives $|c_j|\le4^j$. The coefficients through $j=144$ come from the difference of the two formal log series $\log(C(t)+t)-\log C(t)$ where
\[
 C(t)=\cosh^2\sqrt t=1+\sum_{j\ge1} 2^{2j-1}t^j/(2j)! .
\]
Only coefficients below order $K=145$ are used. This identity of Taylor series holds near zero, with both logarithms zero at zero.

The omitted **discrete** left tail is summed for each of these 144 terms by a geometric series. Before multiplying by the final prefactor, its contribution is
\[
 h\sum_{j=1}^{K-1} c_j
 \frac{\exp(-6\beta_j)}{\exp(h\beta_j)-1},\qquad
 \beta_j=2j-\tfrac12-2iT .
\]
The omitted grid starts strictly to the left of $-6$, which accounts for the denominator as written. All $\Re\beta_j>0$. For $y\le-6$ the remaining absolute integrand is at most
$4^K e^{(2K-1/2)y}/(1-4e^{-12})$.
This is an increasing majorant, so its grid tail multiplied by h is bounded by the integral through $-6$,
\[
 \frac{4^K e^{-6(2K-1/2)}}{(2K-1/2)(1-4e^{-12})}.
\]
Before scaling, the strip, right and Taylor remainder bounds are respectively below $3.185\cdot10^{-612}$, $6.575\cdot10^{-950}$ and $2.935\cdot10^{-670}$. The code adds a square enclosing the sum of these three error disks to the computed integral, then multiplies by the complex prefactor. All other rounding, including that in the geometric ratios and the repeated phase multiplications, is propagated by ball arithmetic. Each serialized value is checked to contain its source. The claim is a written error proof with Arb computation. It does not certify the conditioning of any later determinant.

From the workspace root the read-only data check can be repeated with the existing environment by invoking

```powershell
$py = '.\work\orb-integrated30\review\maintest\Scripts\python.exe'
$q = '.\work\ellipse-research31\review-session\growing\data'
& $py -B "$q\Verify.py"
```

The checker rewrites only Verification.json. All.py regenerates All.json beside itself, so run a copy in a fresh directory for separate reproduction.

