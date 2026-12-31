# Direct quadrature for the unit-coupling Mellin readings

31 December 2026. Independent computation for the two first estimates at height 100 and for the second estimate in two later ranges. I used python-flint 0.9.0 and the real integration ray only. No quartet height, root, amplitude, spectral expansion, residual estimate, or earlier table of samples enters the quadrature. The numerical evidence consists of Arb enclosures plus the analytic error proof below. I performed no Lean build or registry mutation.

## Results

At $N=100$, all four readings from the finer quadrature lie inside the corresponding coarser enclosures. The largest reloaded relative radius is below $10^{-89}$ on the coarse grid and $10^{-128}$ on the fine grid. For **each** grid, applying the stated principal-log decoder and only then comparing with the two bracketed targets gives the following bounds.

| Index | Sample heights | Error without extra noise | Relative input tolerance | Error upper bound with that tolerance |
|---|---|---:|---:|---:|
| 0 | 100–101 | $(9.61931105992293\pm0.00000000000001)10^{-20}$ | $10^{-16}$ | $1.55\cdot10^{-15}$ |
| 1 | 100–103 | $(1.37503390738081\pm0.00000000000001)10^{-8}$ | $10^{-40}$ | $1.38\cdot10^{-8}$ |

The clean second-root error remains strictly positive even with the much finer integration. Its dominant contribution at this start is the finite-window bias. The tolerance in this table is an independent relative error disk for each complex reading. The implementation encloses each disk by its axis-aligned square.

For the second root and independent complex disks of radius $10^{-40}$, the starting height 141 minimizes the worst error among **the integers 135 through 148** in this computation. The maximum below is over allowed errors for the indicated start. The bounds use the exact linear term and a uniform remainder.

| Start | Clean error, approximate | Worst error interval, units of $10^{-12}$ |
|---:|---:|---:|
| 139 | $7.73994\cdot10^{-12}$ | $[8.827894687456,8.827894687458]$ |
| 140 | $6.38874\cdot10^{-12}$ | $[8.077594018121,8.077594018123]$ |
| 141 | $5.27343\cdot10^{-12}$ | $[7.895065474589,7.895065474592]$ |
| 142 | $4.35282\cdot10^{-12}$ | $[8.422436921898,8.422436921906]$ |
| 143 | $3.59293\cdot10^{-12}$ | $[9.910269397269,9.910269397286]$ |

At 200 the clean error is about $6.39846\cdot10^{-17}$ and the worst error at $10^{-40}$ lies in $[0.4328,0.5388]$. At $10^{-80}$ the worst error is below $6.399\cdot10^{-17}$. A zero of the second determinant is reachable at 206 with simultaneous errors in its three samples. A change in the final reading alone first reaches a zero at 209 among the starts 200 through 209. A separate argument would be needed to extrapolate either finite scan to all starts.

## Definition and normalization

With $s=1/4+iT$, the exact reading from the supplied Lean project is
\[
 F(T)=\operatorname{entireCorrection}(1,s)
  =\frac{2s\sin(\pi s)}{\pi}\int_{\mathbb R}
    e^{-2sy}\log\left(1+\frac{e^{2y}}{\cosh^2(e^y)}\right)\,dy .
\]
Indeed [MellinContinuation.lean](../../../../L37/revision-work/lean-ideal73/SuperZeta/MellinContinuation.lean#L220) gives the original correction for $q\ge0$, $\Re s<1$, as holds here. [Reference.lean](../../../../L37/revision-work/lean-ideal73/SuperZeta/Reference.lean#L109) defines the kernel, and [the correction and square-root substitution](../../../../L37/revision-work/lean-ideal73/SuperZeta/Reference.lean#L175) give the factor 2. The [Mathlib Mellin convention](../../../../L37/stable/.lake/packages/mathlib/Mathlib/Analysis/MellinTransform.lean#L93) uses the power $x^{z-1}$. Substituting $x=e^y$ leaves $e^{-2sy}$, with no extra $e^y$.

I checked the research guide, Night's entireCorrection_eq leads, the loaded declaration SuperZeta.Reference.entireCorrection_eq (ID 2556577, erh437, Lean 4.37.0, revision d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb), and the history and equivalents of SuperZeta.MellinRootPeeling.relative_error_bound. The first discovery bridge was SuperZeta.MellinFilter31.read_upper using positivity of the real part of the upper root for recovery with a positive step. This supplies no quadrature error estimate. The integral formula is the relevant input. The separate source-only snapshot of lean-ideal73 is a preview. I have not replayed the loaded dependency tree.

## Strip bound and sampling error

Write $f(y)$ for the integrand including the exponential and excluding the scale $2s\sin(\pi s)/\pi$. Put $x=e^{y+iv}=A+iB$ with real y and $|v|\le d=1/4$, and $r=e^y$. Then
\[
 |\cosh x|^2=1+\sinh^2 A-\sin^2 B
 \ge 1+\cos(2v)r^2+\tfrac13\cos^4(v)r^4
 \ge 1+\tfrac78r^2+\tfrac14r^4.
\]
Here $\cos(1/2)\ge7/8$ and $\cos(1/4)\ge31/32$. Since $1+r^4/4\ge r^2$, we have $|x^2/\cosh^2 x|\le\min(r^2,8/15)$. The principal logarithm is analytic throughout the closed strip and has modulus at most $3\min(r^2,1)$ by its power series. Thus on either edge
\[
 |f(y+iv)|\le 3e^{|T|/2}e^{-y/2}\min(e^{2y},1),\qquad
 \int_{\mathbb R}|f(y+iv)|dy\le8e^{|T|/2}.
\]
These bounds also give decay on the vertical sides of expanding rectangles. In the convention $\widehat f(\xi)=\int f(y)e^{-i\xi y}dy$, moving the contour to $-i\,\operatorname{sgn}(\xi)d$ bounds $|\widehat f(\xi)|$ by $8e^{|T|/2-d|\xi|}$. The periodization with period $1/m$ converges uniformly on one period by the same real bounds. Its Fourier coefficients are $m\widehat f(2\pi m k)$ by direct integration, absolutely summable by the contour bound. Evaluating its Fourier series at zero gives
\[
 \left|\int f-\frac1m\sum_{j\in\mathbb Z} f(j/m)\right|
 \le \frac{16e^{|T|/2}}{e^{\pi m/2}-1}.
\]

Keep all nodes from $-am$ through $bm$ inclusive, with positive integers a and $b=6$. On the negative axis $|f(y)|\le e^{3y/2}$ and this majorant is increasing. The omitted left sum is bounded by $\frac23e^{-3a/2}$ by integral comparison. On the right use the decreasing majorant $4e^{3y/2}e^{-2e^y}$ for $y\ge b$. Its integral is at most
$4\int_{e^b}^\infty x e^{-2x}dx=(2e^b+1)e^{-2e^b}$.
Together these are exactly the three analytic errors in the scripts. The finite sums include their own ball rounding errors. I add a square containing the disk of the total analytic error **before** multiplying by the complex scale. The relative-radius test uses the norm of the enclosed output itself, without a spectral lower bound.

| Script | T values | m | a | Working decimal digits | Distinct real nodes |
|---|---|---:|---:|---:|---:|
| [Sample.py](Sample.py) | 100–103 | 300 | 270 | 208 | 82,801 |
| [Sample.py](Sample.py) | 100–103 | 360 | 330 | 250 | 120,961 |
| [Around.py](Around.py) | 135–151 | 350 | 303 | 238 | 108,151 |
| [Extend.py](Extend.py) | 141–146, 200–212 | 480 | 414 | 315 | 201,601 |

The scripts call the real function log1p for small positive inputs. On each node they form the phase for the first T of a block and multiply by $e^{-2iy}$ to reach the others. This is a finite identity evaluated with balls. Serialization checks that each decimal ball encloses its source. The second pair of grids also cross-checks that the broader balls at 141–146 contain those of the finer calculation.

## Reference targets and the clean decoder

The [actual decoder](../../../hex-final31/grid/UnitGrid31.lean#L60) takes $H_0=1$, $H_1(N)=F_N$ and $H_2(N)=F_NF_{N+2}-F_{N+1}^2$. It forms $(H_{n+1}(N+1)/H_{n+1}(N))/(H_n(N+1)/H_n(N))$ and uses exactly the stated radius $\pi(n+1)$ for the logarithm. The determinant checks exclude zero, and the principal argument is kept off the nonpositive real ray.

Only for scoring the resulting estimates, [Check.py](Check.py) computes $\alpha=t/\sinh t$, $x=\cosh t\sqrt{1-\alpha^2}$ and finds the solution of $x+\arcsin\alpha=\pi(n+1)$ by 640 bisections with strictly certified signs. The target is $x+it$. See [QuartetRadius](../../../../L37/revision-work/lean-ideal73/SuperZeta/QuartetRadius.lean#L16), [UnitSpectrum](../../../../L37/revision-work/lean-ideal73/SuperZeta/UnitSpectrum.lean#L18), [RootBounds](../../../../L37/revision-work/lean-ideal73/SuperZeta/RootBounds.lean#L11) and [upper](../../../../L37/revision-work/lean-ideal73/SuperZeta/QuarterLine/QuartetShiftContinuation.lean#L10). For $t>0$, $\theta=\arccos(-\alpha)$ has negative derivative since $t\cosh t-\sinh t>0$. The derivative of $\theta+\cosh t\sin\theta$ is $\sinh t\sin\theta+(1-t\coth t)\theta'>0$. This proves uniqueness, with the endpoint signs proving existence for each tested root. The final enclosures have radii below $10^{-180}$.

## Four complex error disks and the exact vanishing threshold

For index 1 write $F_j=F(N+j)$ in this section. Let $\widehat u$ be the clean estimate and $u$ the true target. Give each input a relative perturbation $x_j$ of modulus at most $\varepsilon$ and put
\[
 H_j=F_jF_{j+2}-F_{j+1}^2,\quad
 \lambda_j=F_jF_{j+2}/H_j,\quad
 a=\lambda_0,\quad b=\lambda_1 .
\]
Here $H_j$ is a shifted second determinant for $j=0,1$. Its relative change is
\[
 y_j=\lambda_j(x_j+x_{j+2}+x_jx_{j+2})
     +(1-\lambda_j)(2x_{j+1}+x_{j+1}^2).
\]
Write $E_j=|\lambda_j|+|1-\lambda_j|$ and $B_j=(2\varepsilon+\varepsilon^2)E_j$. Then $|y_j|\le B_j$. If both $B_j<1$, the change in argument of the centered response is at most $\sum_j\arcsin B_j+2\arcsin\varepsilon$. The script checks this against the actual distance of the clean argument to the cut. In the resulting safe region the change of the principal logarithm is exactly
\[
 w=\log(1+y_1)-\log(1+y_0)+\log(1+x_0)-\log(1+x_1).
\]
Its linear term is $\sum_{j=0}^3g_jx_j$ with
\[
 g=(1-a,\ b-2(1-a)-1,\ 2(1-b)-a,\ b).
\]
With $L=\varepsilon\sum|g_j|$ and
\[
 Q=\varepsilon^2\sum E_j
    +\sum\frac{B_j^2}{2(1-B_j)}
    +\frac{\varepsilon^2}{1-\varepsilon},
 \qquad D=(L+Q)/2 ,
\]
the remainder has modulus at most Q by the log series. The perturbed estimate is $\widehat u e^{iw/2}$. Its distance from the first-order result is at most
\[
 R=|\widehat u|\left(Q/2+D^2 e^D/2\right).
\]
The maximum first-order error is $A=|\widehat u-u|+|\widehat u|L/2$. This is attained by choosing the phases of the four independent complex perturbations so all linear contributions point along the bias, or a common direction if the bias vanishes. Hence the true maximum lies in $[A-R,A+R]$. This calculation specifically uses relative **disks**, unlike an independent rectangle for each coordinate. [Condition.py](Condition.py) implements the formula and compares the lower and upper ends to establish the strict finite optimum.

For the final input alone the second determinant factor is $1+b x_3$, so $\varepsilon|b|\ge1$ is the exact threshold. More generally the exact threshold at which an entire three-entry block can vanish is
\[
 \varepsilon_*=\frac{|1-q|}{1+|q|}
 =\frac1{|\lambda_j|\,|1+q|\,(1+|q|)},\qquad
 q=\sqrt{1-1/\lambda_j},\quad\Re q\ge0.
\]
To prove it, write $z_j=1+x_j\in D(1,\varepsilon)$, the closed disk, with $0\le\varepsilon<1$. The principal log maps this disk to a convex region. Indeed for $z=e^{X+iY}$ in the right half-plane its membership is equivalent to
\[
 e^X+(1-\varepsilon^2)e^{-X}\le 2\cos Y,\qquad |Y|<\pi/2 .
\]
The left side is convex in X and the right side concave in Y. Thus the geometric mean of two allowed factors with averaged principal arguments is allowed. Vanishing means $z_jz_{j+2}=q^2 z_{j+1}^2$. It is possible exactly when the disk intersects one of $\pm q D(1,\varepsilon)$, since conversely the two outer factors may be taken equal. Comparing the center distances with the sum of the radii yields the claimed threshold. This tests singularity of the determinant. It does not by itself test the log branch.

The script also checks an explicit perturbation with $(x_0,x_1,x_2,x_3)=(0,d,-d,d)$. With $W=2b-1$, take $d=-1/(W+W\sqrt{1-1/W^2})$ using the branch near 1. The perturbed second block factor $1+2Wd+d^2$ vanishes identically. In particular the vanishing at 206 has a constructive witness, and the first determinant stays away from zero there.

| Start | $\varepsilon|b|$ for $10^{-40}$ | $\varepsilon_*(b)/10^{-40}$ |
|---:|---:|---:|
| 200 | 0.02750418739275 | 9.08952503959 |
| 205 | 0.24791528807286 | 1.00840896882 |
| 206 | 0.38484354557781 | 0.64961463658 |
| 208 | 0.92735496917988 | 0.26958393313 |
| 209 | 1.43955048969589 | 0.17366532247 |

The table rounds for display. [Condition.json](Condition.json) contains interval endpoints, both threshold fractions and branch margins. The exact threshold concerns failure of the unregularized ratio as an ordinary complex measurement operation. A totalized division convention in a formal system can assign a value to a singular expression.

## Reproduction and boundaries

Use PowerShell from the repository root, with the existing Python environment and assertions enabled.

```powershell
$py = '.\work\orb-integrated30\review\maintest\Scripts\python.exe'
$q = '.\work\ellipse-research31\review-session\quadrature'
& $py -B "$q\Sample.py"
& $py -B "$q\Sample.py" 250 360 330
& $py -B "$q\Decode.py"
& $py -B "$q\Check.py"
& $py -B "$q\Around.py"
& $py -B "$q\Extend.py"
& $py -B "$q\Condition.py"
```

The output files are [Samples300.json](Samples300.json), [Samples360.json](Samples360.json), [Decoded.json](Decoded.json), [Errors.json](Errors.json), [Samples350.json](Samples350.json), [Samples480.json](Samples480.json) and [Condition.json](Condition.json). Runs rewrite their own JSON. Timings vary. The primary computation and its checksum should be preserved before running copies elsewhere. The three quadrature scripts are independent of the score and decoder modules. [Decode.py](Decode.py) uses no target information. The extension [Condition.py](Condition.py) uses the bracketed root only to score the recorded estimates and to evaluate the bias. All sample positions are real, and the numerical proof trusts python-flint's outward ball arithmetic. No claim of a formally verified numerical integrator is made.

