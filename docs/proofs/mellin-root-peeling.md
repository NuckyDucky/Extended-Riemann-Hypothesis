# Recovering the spire roots from the unit Mellin function

I first used the roots of $u=\pm\cos u$ to construct Super Zeta. This calculation goes in the other direction. The function I start with is $J(s;1)$, the Mellin transform of the logarithm of the determinant ratio at unit coupling. Its defining integral fixes the entire function before any root is subtracted. [Integral and continuation](mellin-interaction.md) · [Signed-cosine equations at multiplier one](../../lean/SuperZeta/Quartet.lean#L61)

## What is in the first remainder?

Write $u_j$ for the root in the first quadrant at the $j$th positive quartet level, with $j=1,2,\ldots$. The other three roots at that level follow by negation and complex conjugation. The real fold root is the positive solution $d=\cos d$. For the upper roots set

$$
s_T=\tfrac14+iT,\qquad L_j(T)=u_j^{-2s_T},\qquad
R_0(T)=J(s_T;1),\qquad R_j(T)=R_{j-1}(T)-L_j(T).
$$

I use the principal complex logarithm in each power. For every fixed $j$, Lean proves

$$
\lim_{T\to+\infty}\frac{R_{j-1}(T)}{L_j(T)}=1.
$$

For example, the error drawn after dividing by the first mode is $J/L_1-1=R_1/L_1$. Its predicted curve is $L_2/L_1$. Subtracting the first mode instead gives $R_1$, whose predicted curve is $L_2$. The first curve winds inward and the second winds outward as $T$ grows. [Subtraction identity](../../lean/SuperZeta/MellinRootPeeling.lean#L166) · [All-rank limit](../../lean/SuperZeta/MellinRootPeeling.lean#L392)

## Why the next root survives

Let $\theta_j=\arg u_j$. The quartet equations give $\theta_j>\theta_{j+1}>0$, and

$$
|L_j(T)|=|u_j|^{-1/2}e^{2\theta_jT}.
$$

Each root therefore contributes an exponential with a different growth rate. To control the sum of the later roots at $\Re s=1/4$, I keep each conjugate pair together with its reference term. The resulting series converges. After the first $j$ upper-root contributions have been removed, the proof bounds the entire remaining tail using the angle $\theta_{j+1}$. With the one-based index used here, for $T\ge100$ the result is

$$
\left|\frac{R_{j-1}(T)}{L_j(T)}-1\right|
 \le (100+3j)\sqrt{|u_j|}\,(T+2)e^{-2(\theta_j-\theta_{j+1})T}.
$$

The height required for a given accuracy can depend on $j$. The Lean source uses index zero for $u_1$. [Strict angular order](../../lean/SuperZeta/MellinRootPeeling.lean#L78) · [Convergent decomposition and tail](../../lean/SuperZeta/MellinRootPeeling.lean#L178) · [Explicit bound](../../lean/SuperZeta/MellinRootPeeling.lean#L371)

## Reading the root without supplying its coordinates

For a remainder $f$, compare its values a fixed real height increment $h$ apart. When $f=R_{j-1}$, the preceding estimate gives

$$
G_f(h)=\lim_{T\to+\infty}\frac{f(T+h)}{f(T)}
      = e^{-2ih\log u_j}.
$$

Write $u_j=\rho e^{i\theta}$. The magnitude of $G_f(h)$ is $e^{2h\theta}$, and its phase turns at $-2\log\rho$ radians per unit $h$. Taking the derivative at $h=0$ keeps the phase information without choosing a winding number from a single pair of samples. Thus

$$
G_f'(0)=-2i\log u_j,\qquad
u_j=\exp\!\left(\frac{G_f'(0)}{-2i}\right).
$$

The recursion in Lean begins with $J(s_T;1)$ alone. It applies this extraction rule, subtracts the power of the root it just extracted, and repeats. The theorem identifies the root returned at every finite rank. Along the positive real axis the same Mellin function gives separate one-sided enclosures for $d$, the root that determines the fold. [Height-shift limit](../../lean/SuperZeta/MellinRootPeeling.lean#L426) · [Extraction rule and recursion](../../lean/SuperZeta/MellinRootPeeling.lean#L445) · [Real fold enclosure](../../lean/SuperZeta/MellinDottieRecovery.lean#L292)

## Numerical comparison at the second root

I evaluated the log-determinant integral at 65 equally spaced heights from $100$ to approximately $102.796377$, an interval of one turn of the first root’s mode. For the second root I subtracted the contribution of $u_1$ and measured the change in magnitude and the accumulated phase of the remaining complex values.

| Calculation | Real part | Imaginary part |
| --- | ---: | ---: |
| Height ratios after subtracting the first root | 5.8695603835 | 2.5448857683 |
| Independently solving $u=\cos u$ in the second quartet | 5.8695603773 | 2.5448857669 |

The finite-height comparison subtracts the already identified roots at high precision. It uses the same 65 sampled heights for the first four ranks. Repeating the quadrature with 112 and 128 nodes per unit of the logarithmic integration variable gave the same exported binary64 values for both measured and predicted traces. The bound proved above holds for the exact function. [Numerical program](../../verification/mellin-root-peeling/compare_roots.py) · [Lean reports](../../verification/mellin-root-peeling/lean-4.19-audit.txt)

## Reading the prime cylinder at the same height

In the discriminant $-23$ sextic cylinder, the horizontal coordinate is the prime cutoff $x$. The signed log-prime score $b$ is constant between consecutive events where a prime enters or leaves the box $x/2\le p<x$. Let $\ell$ and $r$ be the endpoints of such a cell in $v=\log x$. With $w=2s_T=1/2+2iT$, the cell contributes

$$
\int_\ell^r b e^{-wv}\,dv=\frac{b}{w}(e^{-w\ell}-e^{-wr}).
$$

At $T=0$ the integral is $2b(e^{-\ell/2}-e^{-r/2})$. Adding cells gives the positive cylinder volume less its negative volume. At a nonzero height, $e^{-2iTv}$ rotates the contribution at log cutoff $v$. An individual prime with signed weight $b_p$ remains in the box for $p<x\le2p$. Summing its full contribution over a finite set $P$ yields

$$
\frac{1-2^{-w}}{w}\sum_{p\in P} b_p p^{-w}.
$$

For the displayed green-to-green interval the first and last prime boxes can be clipped. The figure integrates each cell only over the portion between the start of the segment and the selected cutoff. Both panels can use the same $w$. The cylinder sums actual prime weights and the root panel samples the log-determinant integral. An identity relating the two sums would be a further result. [Signed volume of a cylinder cell](../../validation/dottie-score/dedekind-mixed-theta/PrimeHornVolume.lean#L122) · [Cell at zero and at nonzero height](../../lean/SuperZeta/PrimeCylinderMellin.lean#L22) · [Finite prime transform](../../lean/SuperZeta/PrimeCylinderMellin.lean#L65)

## Following the Dottie branch across a cylinder box

The blue fourth-zero sweep and its seventh-zero continuation give an archived path of ordinary spectral inputs \(w(b)\). The path leaves the critical line. Evaluating the cylinder slice \(K(w,v)=\exp(-wv)\) at the full complex input retains both the change in radius and the change in angle. Along a simple branch of \(H(w,b)=0\),

$$
\frac{dK}{db}=-vK\,w'(b),\qquad w'(b)=-H_b/H_w.
$$

At cutoff \(x\), put \(v=\log x\). The change in log radius per unit \(b\) is \(-v\,\Re w'\), and the change in unwrapped phase is \(-v\,\Im w'\). This describes the motion of the spectral reading at a fixed rail coordinate. The recorded A/B/C pose there comes from the labeled sextic action. [Archived blue sweep](../../archive/2026-11-19-zero-transport-v001/Dottie-Forward-Iteration/sweep_2.json) · [Field comparison](spire-predicted-quaternion-paint.md)

For a finite set of unramified sextic primes let \(S_P(w)=\sum_{p\in P}c_p\log(p)\,p^{-w}\), with weights \(-2,0,+1\) for a fixed mark, swap and three-cycle respectively. Integrating each signed slice over its complete box gives \(F_P(w)=(1-2^{-w})S_P(w)/w\) for \(w\ne0\). At the shared landing and reset \(w_*=8\pi i/\log 2\), the phase makes four clockwise turns across one doubling and the radius stays constant. The value and slope there are

$$
F_P(w_*)=0,\qquad F'_P(w_*)=\frac{\log 2}{w_*}S_P(w_*).
$$

The slope recovers one complex reading of the selected signed prime spectrum. The two orientations of a three-cycle have the same coefficient. The formula applies to complete boxes for the selected primes. A window cutting through a box retains its boundary term. Along a sweep the derivative with respect to \(b\) also includes the branch velocity \(w'(b)\). [Lean 4.35 box, tangent and return theorems](../../verification/heat-landau-application/DottieCylinderBox.lean) · [Interactive cylinder](../figures/green-triangle-quaternion-lab.html)

In the widget, select **Dottie transport**, the interval containing \(134{,}220{,}181\), and **Landing**. At that cursor the four recorded primes from the start of the interval up to the cursor give \(\lvert F'_P(w_*)\rvert\approx0.357767\). Starting the second sweep at the reset gives the same reading. Advancing its angle then follows the branch toward the seventh zero. Both views use the same archived cutoff when switching back to A/B/C.

### Recovering weights from several returns

Take \(n\) distinct, known log marks \(v_j=\log p_j\) in one half-open interval of width \(\log 2\). Set \(z_j=\exp(-2\pi i v_j/\log 2)\) and \(a_j=c_{p_j}\log p_j\). At each positive dyadic return \(w_k=2\pi i k/\log 2\), normalize the slope by \(w_k/\log 2\). This gives the moment

$$
\frac{w_k}{\log 2}F_P'(w_k)=\sum_{j=1}^n a_j z_j^k.
$$

The phases \(z_j\) are nonzero and distinct within that interval. Thus the first \(n\) positive returns determine all \(a_j\) by a Vandermonde system with unknowns \(a_jz_j\). In particular they determine the signed sum \(\sum_j a_j\) for that shell. This statement assumes exact slopes at these spectral inputs and known mark locations. The archived Dottie sweep reaches \(k=4\). The two orientations of a three-cycle yield identical \(a_j\) at every spectral input. [Lean weight recovery](../../verification/heat-landau-application/DottieCylinderBox.lean)

The fourth return has a concrete resolution limit in the archived examples. For \(p<q\), the unwrapped phase separation at harmonic \(k\) is \(2\pi k\log(q/p)/\log 2\). For two unit marks the difference in the normalized spectral reading has magnitude \(2|\sin(\pi k\log(q/p)/\log 2)|\), at most that phase separation.

| Three-cycle mark | Fixed mark | Prime gap | Phase separation at \(k=4\) |
| ---: | ---: | ---: | ---: |
| 33,561,089 | 33,561,103 | 14 | \(1.51254\times10^{-5}\) rad |
| 134,220,137 | 134,220,143 | 6 | \(1.62087\times10^{-6}\) rad |
| 240,011,419 | 240,011,449 | 30 | \(4.53214\times10^{-6}\) rad |

The six-unit pair reaches one radian of unwrapped separation near \(k=2{,}467{,}812\). One radian is a scale comparison. The precision needed to distinguish the pair depends on the reading error and the other marks in the shell. [Archived marks](../../verification/formal-target-integration/evidence/liu-step5-20261210/late-cylinder-excerpts.json)

### Reading the signed sum of a short interval

For a log interval centered at \(v_0\), multiply the normalized slope by \(\exp(w_k v_0)\) and take its real part. For real weights \(a_j\) the result is \(\sum_j a_j\cos\theta_j\) with \(\theta_j=(\Im w_k)(v_j-v_0)\). Its error as an estimate of \(\sum_j a_j\) obeys

$$
\left|\sum_j a_j\cos\theta_j-\sum_j a_j\right|
\le \frac12\sum_j |a_j|\theta_j^2 .
$$

At \(k=4\), applying this to the marks inside the three displayed archive excerpts gives error budgets of approximately \(4.66\times10^{-9}\), \(4.96\times10^{-9}\), and \(3.91\times10^{-9}\), respectively. Each calculation uses the log midpoint of its archived interval and the complete boxes for the marks in that interval. These are numerical evaluations of the formula. The exact inequality is independent of any cutoff or class assignment. For Section 7 the remaining input is a field-side estimate for the normalized local slopes with the actual coefficients, including the error and the contributions from clipping and joining. [Lean projection bound](../../verification/heat-landau-application/DottieCylinderBox.lean) · [Sextic signed bound](../../validation/prime-cylinder/SexticBoxCriterion.lean)

## Reproducibility

1. From the repository root, run `python3 tools/check_lean.py --fetch-cache` with elan installed. This builds the pinned Lean 4.19.0 library and audits every theorem in the imported Super Zeta modules. The three new modules are available through `SuperZeta.Results`. [Named theorems](../../lean/SuperZeta/Results.lean) · [Recorded replay](../../verification/mellin-root-peeling/lean-4.19-audit.txt)
2. For the numerical traces, run `python3 verification/mellin-root-peeling/compare_roots.py --rate 112` and repeat with `--rate 128`. The program uses Python’s standard library, prints the extracted roots, and saves a JSON file beside the script for each mesh.
3. Download the standalone figure and open it in a browser. Choose **Second** and switch between **Magnified error** and **After subtraction**. Choose **Cylinder at w = 2s** to inspect the signed contribution to the current cutoff. **Zero frequency** compares it directly with the positive and negative volumes on the left. [Offline figure source](../figures/mellin-roots-prime-cylinder.html)
