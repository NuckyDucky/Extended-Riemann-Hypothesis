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

## Reproducibility

1. From the repository root, run `python3 tools/check_lean.py --fetch-cache` with elan installed. This builds the pinned Lean 4.19.0 library and audits every theorem in the imported Super Zeta modules. The three new modules are available through `SuperZeta.Results`. [Named theorems](../../lean/SuperZeta/Results.lean) · [Recorded replay](../../verification/mellin-root-peeling/lean-4.19-audit.txt)
2. For the numerical traces, run `python3 verification/mellin-root-peeling/compare_roots.py --rate 112` and repeat with `--rate 128`. The program uses Python’s standard library, prints the extracted roots, and saves a JSON file beside the script for each mesh.
3. Download the standalone figure and open it in a browser. Choose **Second** and switch between **Magnified error** and **After subtraction**. Choose **Cylinder at w = 2s** to inspect the signed contribution to the current cutoff. **Zero frequency** compares it directly with the positive and negative volumes on the left. [Offline figure source](../figures/mellin-roots-prime-cylinder.html)
