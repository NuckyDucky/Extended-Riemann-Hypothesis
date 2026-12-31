# Irrational shifts and signed quaternion readings

**Written result, 31 December 2026.** For each fixed quartet index, the unit grid and one extra offset \(1/\pi\) or \(1/e\) determine the full shift exponent without a radius estimate in the decoder. Two perpendicular quaternion axes give an oriented pair of coordinates that **cannot both vanish at any nonzero phase**. Both offsets together improve the measured finite separation. The measurements at the fractional positions have to come from the signal.

[Parent problem](../../hex-final31/Report.md) · [Hankel source](../../hex-final31/hankel/RawHankel31.lean#L157) · [Finite filter](../../hex-final31/MellinFilter31.lean#L82) · [Enclosure script](CheckClocks.py)

## One turn

Use \(F\), \(H_r\) and \(u_n\) from the parent problem, with unit spacing in every Hankel matrix. Write
\[
 \lambda=-2i\log u_n=x+it,\qquad x=2\arg u_n,\quad t=-2\log|u_n|.
\]
For every fixed real \(a\), the existing RawHankel31.raw_limit gives
\[
 Z_a(N)=\frac{H_{n+1}(N+a)/H_{n+1}(N)}{H_n(N+a)/H_n(N)}
 \longrightarrow z_a=e^{a\lambda}.
\]
The unit observation leaves precisely \(\lambda+2\pi i\mathbb Z\) possible among unrestricted exponents. It corresponds to a radial factor \(e^{-\pi k}\) in \(u_n\). This statement concerns the exponent read from a node. The actual quartets have the extra radius information used in UnitGrid31.

The project's [one-positive-turn convention](../../orb-three29/Irrational.md) gives the \(\pi\)-th root of unity \(e^{2I}\). With the same convention the \(e\)-th root is \(e^{2\pi I/e}\). For \(a=1/\pi\) or \(1/e\), and **any** logarithm \(w\) of \(z_1\),
\[
 z_a e^{-aw}=(e^{2\pi i a})^k,\quad \lambda=w+2\pi i k.
\]
One such reading distinguishes all integers \(k\) by irrationality of \(a\). The argument uses the unit reading. Using just the two fractional offsets in its place would require irrationality of \(\pi/e\), which is not assumed. Principal powers of \(z_1\) alone give \(e^{aw}\), losing the displayed factor. A general one-mode signal \(C e^{\lambda T}\) agrees on every integer after replacing \(\lambda\) by \(\lambda+2\pi i k\) with \(C\) held fixed. Any deterministic transformation of those samples shares that ambiguity. The quartet model has additional structure.

## Two oriented axes

Fix perpendicular quaternion units \(I,J\) with \(IJ=K\). Put the measured unit response on the first axis, the other response on the second, and multiply in this order. In the limit
\[
 W=z_1(I)z_a(J)=e^{(1+a)x}Q(t),\qquad
 Q(t)=e^{It}e^{Jat}=(\cos t\cos at,\ \sin t\cos at,\ \cos t\sin at,\ \sin t\sin at).
\]
The norm gives \(x=\log|W|/(1+a)\). If \(Q(t)=Q(s)\), then \(e^{I(t-s)}=e^{-Ja(t-s)}\) lies in the intersection of the axes' unit circles, hence in \(\{1,-1\}\). Both \(t-s\) and \(a(t-s)\) are integral multiples of \(\pi\), so \(t=s\). More precisely
\[
 |Q(t)-Q(s)|^2=2-2\cos(t-s)\cos(a(t-s)).
\]
The \(I,J\) coordinates are odd and the other two even. Thus
\[
 Q_I^2+Q_J^2=\tfrac12(1-\cos(2t)\cos(2at))>0\qquad(t\ne0).
\]
This includes the negative-real unit node. For the actual roots \(|u_n|\ge\pi(n+1)-\pi/2>1\) already ensures \(t\ne0\). This last strip is needed only to exclude the trivial zero-phase case here. A rotation by \(\pi\) about \(K\) reverses both odd coordinates, so orientation must be retained. Each individual coordinate can vanish. The sign reversal is \(t\mapsto-t\), or conjugation of the normalized responses. Conjugating the original root instead changes \(x\) to \(-x\) and preserves \(t\). These are different experiments.

The packed quaternion itself allows inversion. Squaring and adding gives
\[
 (Q_0+iQ_I)^2+(Q_J+iQ_K)^2=e^{2it},\qquad
 (Q_0+iQ_J)^2+(Q_I+iQ_K)^2=e^{2iat}.
\]
Decode the doubled phase by the next rule and divide by two. Each displayed observation changes by at most \(2\|Q-Q'\|\) for unit quaternions, by Cauchy–Schwarz applied to the difference of squares. This construction uses two complex planes for the outputs and ordinary complex Hankel determinants upstream.

## A shorter experiment

The direct response needs \(2n+2\) integer tags and \(2n+1\) additional tags per fractional shift. **Only \(n+1\) additional tags per shift suffice.** Define
\[
 M_{ij}=F(N+i+j),\quad b_i=F(N+i+a)\quad (0\le i,j\le n),\quad
 c=M^{-1}b,\qquad P_N(z)=\sum_{j=0}^n c_j z^j.
\]
Then \(P_N(Z_1(N))\to z_a\). All three shifts use \(4n+4\) tags, and unit plus one uses \(3n+3\). No minimality is claimed.

To prove it, apply the same unit lower triangular change of rows from RawHankel31 to both \(M,b\), then divide row \(i\) by \(\mathrm{mode}_i(N)\). With \(z_i^*=e^{\lambda_i}\), \(g_i=\prod_{j<i}(z_i^*-z_j^*)\), this gives the limits
\[
 M'_{ij}\to g_i(z_i^*)^j,\qquad b'_i\to g_i e^{a\lambda_i}.
\]
Indeed the transformed new column is the filter on row \(i\) started at \(N+a\), divided by \(\mathrm{mode}_i(N)\). The ratio of the two starting modes is \(e^{a\lambda_i}\). Strict angular ordering makes the limiting diagonal times Vandermonde invertible. The limiting polynomial therefore interpolates \(e^{a\lambda_i}\) at every \(z_i^*\), including the desired last one. The same observation column can serve all earlier indices.

For either experiment at fixed \(n\), set \(\gamma=\min_{0\le i\le n}2(\arg u_i-\arg u_{i+1})>0\). The finite filter error at row \(i\), after division, is \(O_n((N+1)e^{-\gamma N})\), uniformly over these finitely many column offsets. This follows since each mode ratio across those fixed offsets is constant. The determinant ratios after factoring out the modes, the linear solve, and polynomial evaluation are locally Lipschitz near their limiting inputs. The raw response and the shorter variant therefore have this same error order on exact data. The argument does not transfer a fixed relative input-noise budget through an arbitrarily ill-conditioned matrix.

## Decoding and accuracy

Let \(A\) contain the chosen fractional shifts. Work in turns with \(\|y\|_{\mathbb T}=\operatorname{dist}(y,\mathbb Z)\). Given estimates of the nonzero responses, choose a log of the estimated unit response by
\[
 \widehat w=\operatorname{Log}(\sigma\widehat z_1)+
 \begin{cases}0&\sigma=1\\i\pi&\sigma=-1,\end{cases}
 \qquad \sigma\in\{1,-1\},\quad\Re(\sigma\widehat z_1)\ge0.
\]
This puts the logarithm away from its cut. Choose the integer \(|j|\le B\) minimizing
\[
 \max_{a\in A}\left\| \frac{\arg\widehat z_a-a\Im\widehat w}{2\pi}-aj\right\|_{\mathbb T},
 \qquad \widehat u=\exp((\widehat w+2\pi i j)/(-2i)).
\]
Take \(B\ge1\). For phase errors at most \(\epsilon_a\) turns, suppose the true lift in the unit chart is in the search range, using the closest lift to \(\Im\widehat w\). The correct index is unique if
\[
 2\max_{a\in A}(\epsilon_a+a\epsilon_1)<D_A(B),\qquad
 D_A(B)=\min_{1\le q\le2B}\max_{a\in A}\|qa\|_{\mathbb T}.
\]
Indeed the correct score is at most the maximum error and every other score is at least the gap minus that error. A relative complex error \(\eta<1\) gives at most \(\arcsin(\eta)/(2\pi)\) turns by the tangent to the error disk. Once the correct index is selected, if \(\eta\) bounds unit relative error, the logarithmic error is at most \(-\log(1-\eta)\) by the power series, hence \(|\widehat u/u_n-1|\le(1-\eta)^{-1/2}-1\).

For the \(\pi\)-clock alone with unit, the finite gap is positive and computable. Even without a quantitative irrationality estimate one may admit \(B\le N\) only while each of its first \(2B\) distances is certified above \(1/N\), using interval errors at most \(1/N\). The largest passing range tends to infinity and eventually contains the true lift. A failed comparison may conservatively stop the search. With the \(e\)-clock one may simply use \(B=N\), as proved next.

## A direct lower bound

For \(q\ge1\) let \(m\) be least such that \(qJ_m\le1/2\), with
\[
 J_m=\int_0^1 f_m(x)\,dx=\frac{m!}{(2m+1)!},\qquad f_m(x)=\frac{x^m(1-x)^m}{m!}.
\]
The integral follows by repeated integration by parts. Since \(J_0=1\) and \(J_{m-1}/J_m=2(2m+1)\), we have \(1\le m\le\lceil\log_6(2q)\rceil\) and \(qJ_m>1/[4(2m+1)]\).

Integrate \(I_m=\int_0^1e^{-x}f_m(x)\,dx\) by parts until derivatives vanish. Then \(J_m/e\le I_m\le J_m\) and
\[
 I_m=\sum_{r=0}^{2m}\left(f_m^{(r)}(0)-e^{-1}f_m^{(r)}(1)\right)=A_m+B_m/e.
\]
At zero the nonzero derivatives have values \((-1)^j\binom mj(m+j)!/m!\) at \(r=m+j\). Reflection gives endpoint values at one of common sign \((-1)^m\). Thus \(A_m,B_m\) are integers, \(B_m\ne0\), and
\[
 |B_m|=\sum_{h=0}^m\binom mh(2m-h)!/m!\ \le\ e(2m)!/m!.
\]
For the inequality divide by the last factorial scale and bound each term by \(1/h!\). Since \(0<qI_m\le1/2\),
\[
 |B_m|\,\|q/e\|_{\mathbb T}\ge\|qB_m/e\|_{\mathbb T}=qI_m,\qquad
 \|q/e\|_{\mathbb T}\ge q(2m+1)J_m^2/e^2>
 \frac1{16e^2q(2m+1)}.
\]
Consequently if \(1/e\in A\), substituting \(q=2B\) in the decreasing lower bound suffices. The exact-data errors above beat this gap at \(B=N\) for each fixed index. The lift index stays bounded even across unit chart changes. The decoder thus converges without a radius input.

There is no uniform positive separation over unrestricted windings. Partition the \(|A|\)-torus into \(L^{|A|}\) boxes of side \(1/L\). Among \(L^{|A|}+1\) successive multiples of the shift vector, two lie in one box, so some \(1\le q\le L^{|A|}\) has maximum distance at most \(1/L\). This covers both fractional readings jointly. The unrestricted inverse is discontinuous on its image. A uniform guarantee for actual quartet indices needs their extra geometry or a precision schedule.

## Finite checks

[640 digits](Checks.json) and [960 digits](Checks960.json) agree on all result fields. The script reuses [GridBalls.py](../../hex-final31/GridBalls.py) for spectral enclosures including the proven tail and independent relative perturbations. It tests both experiments, checking the three choices of shift set separately for all \(|j|\le N\). Each returned a unique minimizing lift and each signed quaternion pair was certified nonzero. The three-shift root errors below held in both experiments. These bounds concern enclosures of the data model, with spectral information used to generate the enclosures and compare the answer. There was no independent evaluation of the Mellin integral.

| Index | Start | Shorter three-shift tags | Relative error per tag | Absolute root error below |
|---:|---:|---:|---:|---:|
| 0 | 100 | 4 | \(10^{-16}\) | \(10^{-13}\) |
| 1 | 100 | 8 | \(10^{-40}\) | \(10^{-1}\) |
| 1 | 200 | 8 | \(10^{-80}\) | \(10^{-9}\) |
| 2 | 400 | 12 | \(10^{-160}\) | \(10^{-10}\) |
| 3 | 600 | 16 | \(10^{-320}\) | \(10^{-8}\) |
| 4 | 800 | 20 | \(10^{-320}\) | \(10^{-6}\) |

Synthetic negative-real unit readings at \(t=(2k+1)\pi\) with \(k=-8,-1,0,7\) also gave the correct lift. The following minimum distances in turns are rounded from exhaustive ball comparisons.

| \(B\) | Unit + \(1/\pi\) | Unit + \(1/e\) | All three |
|---:|---:|---:|---:|
| 10 | 0.04507034 | 0.01029062 | 0.04788784 |
| 100 | 0.00281750 | 0.00073215 | 0.04788784 |
| 800 | 0.00000959525 | 0.000345787 | 0.00770782 |
| 10000 | 0.00000959525 | 0.0000405725 | 0.00311208 |

Run Python 3.12 with python-flint 0.9.0, assertions enabled, using python -B CheckClocks.py 640 or 960. The finite results and the extensions here are outside Lean. The engine's first bridge from UnitGrid31.integer_grid was RawHankel31.node_inj to MellinFilter31.node_norm. The latter gives the modulus, and strict angle order with positive spacing gives injectivity in the **index**. Winding injectivity for one unknown exponent is proved above. The existing direct graph for node_inj at 86f4cb0c5e7f09f423b3b7fa9f840274d3cb6e3e1dfeb10b6c38b6abc45e5ba9 reached node_norm with zero missing and the three standard axioms. No new Lean compilation or independent replay was run.
