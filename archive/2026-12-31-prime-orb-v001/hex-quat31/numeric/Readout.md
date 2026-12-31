# Packed Mellin readout

[Packed.py](Packed.py) ran at [640](Packed640.json) and [960](Packed960.json) decimal digits with python-flint 0.9.0. The 42 result records agreed exactly. These are finite enclosures under the original [spectral tail model](../../hex-final31/Report.md) and independent complex measurement errors. No new Lean check or direct integration is involved.

Each exponent \(k\) means absolute error \(<10^{-k}\). Each input complex value has relative error at most \(10^{-p}\). The packed columns use no modulation. The old complex column comes from [Balls.json](../../hex-final31/Balls.json). The adjacent single-channel column uses exactly the same ball operations and log bound as the packed run. This comparison separates improvements in error propagation from the effect of adding the second channel.

|Index|Start|\(p\)|Old complex \(u\)|Single radial \(u\)|Packed \(u\)|Packed \(w\)|Packed left \(z\)|Packed right \(b^{-1}zb\)|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|100|16|13|14|14|13|14|14|
|1|100|40|1|2|2|2|2|2|
|1|200|80|9|10|10|10|10|10|
|2|400|160|10|12|11|11|11|11|
|3|600|320|8|10|9|9|10|10|
|4|800|320|6|8|7|7|7|7|

The packed run uses \(2n+2\) quaternion tags, **twice** as many complex readings as the single channel. In the tested rows its root enclosure matches the single radial exponent or loses one decimal. These sufficient bounds do not estimate optimal conditioning. At \(n=1,N=200,p=40\) the plain left ball meets the real axis and the modulated version still fails the stereographic denominator test. Several lower precision trials fail at earlier pivots. These stops are inconclusive.

## Implementation

Set \(\alpha=1/\pi\). A mode of \(G_t=F(t)+F(t+\alpha)J\) is \(u^{-1/2}z^t b\), where \(z=e^{-2i\log u},\,w=e^{-2i\alpha\log u},\,b=1+wJ\). Each \(n\)-test uses the first \(n+1\) spectral terms and the original analytic remainder separately at both heights. For truncated value \(a\) and tail radius \(d\), use radius \(d+(|a|+d)10^{-p}\). Combine the two radii by the Euclidean norm. The unperturbed rows marked "None" retain the tail.

Write each quaternion as \(a+bJ\) with complex \(a,b\). Gaussian elimination in column \(k\) subtracts \(A_{ik}A_{kk}^{-1}A_{kj}\), preserving order. The successive pivots \(P_j,Q_j\) at starts \(N,N+1\) give left ratios \(s_j=Q_jP_j^{-1}\). Starting at \(y=s_n\), use \(y\gets(s_j-\bar y)^{-1}y(s_j-\bar y)\) for \(j=n-1,\ldots,0\), always with the original earlier ratios. The Hankel matrix is symmetric, so conjugating entries forms its adjoint. Its leading Schur pivots are \(\bar P_j,\bar Q_j\). Apply the identical left procedure to those pivots, then conjugate the output to get the right estimate.

For left and right outputs \(L,R\), use the complex projection of \(L\) in the old branch-corrected decoder. Put \(t=L_i\). Recover \(w=(R_k-iR_j)/(t+R_i)\) only when both \(t\) and \(t+R_i\) exclude zero. The modulated run applies \(i^t\) on the left to both input channels at integer tag \(t\). This replaces \(z\) by \(iz\) and leaves \(w\) unchanged. Undo this known modulation before the old log decoder. An exact synthetic real node fails the plain chart and succeeds after modulation. A separate test checks conjugate pivots by direct elimination.

## Bounds used by the radial run

* A quaternion ball \(B(c,r)\) off zero inverts to \(B(\bar c/d,r/d)\), \(d=|c|^2-r^2\). Product radii use the ordinary norm triangle bound. Nominal centers and all operations on radii are themselves enclosed with Arb.
* For \(v\in B(c,r)\), conjugation \(v^{-1}yv\) is isometric in \(y\). Relative to \(c^{-1}yc\) the extra error is at most \(2|\operatorname{Im}y|r/|c|\) for fixed \(y\). Indeed the unit quaternion of the relative rotation has imaginary norm equal to the sine of the angle between \(v,c\), bounded by \(r/|c|\). Apply this to the center of the \(y\)-ball, then add its radius. Independence of these two balls is unnecessary.
* A projected node disk of center \(z_0\) and radius \(r\) must avoid zero and the rotated log cut. The logarithm changes by at most \(r/(|z_0|-r)\) along each radius. The root error around the nominal decoded value \(u_0\) is bounded by \(|u_0|\operatorname{expm1}(r/(2(|z_0|-r)))\).
* For nominal \(w_0\), left and right radii \(r_L,r_R\), and nominal denominator \(D=t+R_i\), the additional error is at most \((|w_0|r_L+\sqrt{1+|w_0|^2}\,r_R)/(|D|-r_L-r_R)\). This follows by subtracting the fractions and applying Cauchy–Schwarz to the right coordinates. All reported errors include the difference of the nominal output from the enclosed target.

The JSON records also include direct rectangular arithmetic ("plain", "rotated"), Euclidean enclosures ("ball", "ball_i"), the prior scalar result ("old_u") and the scalar radial comparison ("single_u"). The decoder itself uses the data and index. Root information enters the synthetic observation enclosures and the comparison to target values. The catalogue lead MellinFilter31.node_norm supplies the node moduli for RawHankel31.node_inj via strict angle order and positive spacing. This checks the scalar distinctness argument in the source. The quaternion asymptotics require their own justification.

## Reproduction from ERH-Local

~~~powershell
$env:PYTHONPATH=(Resolve-Path work/orb-integrated30/review/maintest/Lib/site-packages).Path
$py="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
& $py -B work/hex-quat31/numeric/Packed.py 640
& $py -B work/hex-quat31/numeric/Packed.py 960
~~~
