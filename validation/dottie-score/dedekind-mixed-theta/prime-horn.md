# Prime-box volume between fixed primes

I use a single cutoff $x$ for both views. On the left, the disks represent the positive and negative parts of the signed prime-box reading. On the right, the complex coordinate $C+i(A-B)/\sqrt3$ follows the same labeled triangle. The HTML file opens with the orbitable 3D view beside the complex plane. Use **Download raw file** on GitHub, then open the saved HTML in a browser. [Interactive figure](../../../docs/figures/sextic-prime-horn.html) · [Still image](../../../docs/figures/sextic-prime-horn.png) · [Coordinate proofs](PrimeHornCoordinates.lean)

For the splitting field of $X^3-X-1$, write $w_p=\sigma_p\log p$, where $\sigma_p=1$ for a three-cycle, $-2$ for a completely split prime, and $0$ for a transposition or the ramified prime $23$. I mark the completely split primes in green because their Frobenius fixes all three roots. The kernel calculation gives $59,101,167$ as the green markers in the figure. The slots reached by $A,B,C$ at the three cutoffs are respectively $(2,0,1),(0,1,2),(1,0,2)$, using slot numbers $0,1,2$. Thus a green marker fixes the current labels and the moves between markers can permute them. [Prime weights](SexticTraceArea.lean) · [Checked marker and slot data](PrimeHornFrobenius.lean)

## The two volumes

A prime enters just after $x=p$ and leaves just after $x=2p$. Write $S(x)=\sum_{x/2\le p<x}w_p$. At $u=\log x$, the two disks have areas $\max(S(x)/\sqrt x,0)$ and $\max(-S(x)/\sqrt x,0)$. The difference recovers the signed slice. Integrating each disk stack along $u$ gives its Lebesgue volume. The smaller volume on $[U,(1+\delta)U]$ is exactly the quantity in the sextic prime-area criterion. The corner tracks interpolate the labeled prime moves. Their angular clock can lose a constant weight through normalization, so I use the prime reading itself for the disk radii. [Disk volume and angular rate](PrimeHornVolume.lean) · [Identification with the field criterion](PrimeHornSexticVolume.lean)

## What a fixed-to-fixed block gives

On a cutoff interval $[X,Y]$ with $0<X<Y$, let $V_+,V_-$ denote the volumes. Each prime is active on the portion of $(p,2p]$ that lies in the interval. Integrating its signed contribution gives

$$
V_+-V_-=2\sum_{p<Y} w_p
 \left[\frac{1}{\sqrt{\max(X,p)}}-
       \frac{1}{\sqrt{\min(Y,2p)}}\right]_+,
\qquad [t]_+=\max(t,0).
$$

Between consecutive completely split primes, the negative contributions inside the block are all from primes $p\le X$. Dropping the positive contributions gives

$$
\min(V_+,V_-)\le
4\sum_{\substack{p\ \mathrm{completely\ split}\\X/2<p\le X}}
(\log p)\left(\frac{1}{\sqrt X}-\frac{1}{\sqrt{\min(Y,2p)}}\right).
$$

Lean states both results in logarithmic coordinates. Its carryover hypothesis says that every coefficient of an entry strictly inside the block is nonnegative. It includes the entry at the left marker and clips each exit at the right marker. The formulas apply at any height of the cutoff. [Clipped pulse and carryover bounds](PrimeHornSexticWindow.lean)

If the net volume in block $j$ is $D_j=V_{j,+}-V_{j,-}$, the minimum after joining blocks is

$$
\sum_j \min(V_{j,+},V_{j,-})
+\min\left(\sum_j[D_j]_+,\sum_j[-D_j]_+\right).
$$

The extra term is zero when the same side is smaller in every block. Returning the labels to their initial slots alone gives no such condition. A turn followed by its inverse and a swap followed by the same swap both return all three labels. Their sums of integer prime coefficients are $2$ and $0$ respectively. [Joining identity and kernel check of the two returns](PrimeHornWindowBounds.lean)

The analytical estimate still required is that the joined minimum is at most $e^{\kappa U}$ on $[U,(1+\delta)U]$ for arbitrarily large $U$. For each $0<\kappa<1/2$, $\delta>0$ must be fixed across those windows. That estimate and the Dirichlet critical-line input modulo $23$ give Dedekind RH for this sextic in the existing Lean criterion. [Cofinal condition and implication](PrimeHornSexticVolume.lean)

## Reproducibility

Use the Lean $4.35.0$-rc3 imports from the [mixed theta replay](README.md#replay) and its [exact trace-area stage](discriminant23-exact-trace-area-replay.txt). Pass the existing `SexticTraceArea.olean` directory and its dependency directories in `ImportPaths`. From the repository root run

~~~powershell
pwsh ./validation/dottie-score/dedekind-mixed-theta/replay-discriminant23-prime-areas.ps1 `
  -LeanBin <pinned-toolchain-bin> -ImportPaths <compiled-import-directories> `
  -OutputFolder <new-output-directory> -PrimeHorn
~~~

[Replay output and transitive axiom reports](prime-horn-replay.txt)
