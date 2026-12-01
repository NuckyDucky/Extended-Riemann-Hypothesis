# Prime-box volume between fixed primes

I use a single cutoff $x$ for both views. On the left, the disks represent the positive and negative parts of the signed prime-box reading. On the right, the complex coordinate $C+i(A-B)/\sqrt3$ follows the same labeled triangle. The HTML file opens with the orbitable 3D view beside the complex plane. Use **Download raw file** on GitHub, then open the saved HTML in a browser. [Interactive figure](../../../docs/figures/sextic-prime-horn.html) · [Still image](../../../docs/figures/sextic-prime-horn.png) · [Coordinate proofs](PrimeHornCoordinates.lean#L36)

For the splitting field of $X^3-X-1$, write $w_p=\sigma_p\log p$, where $\sigma_p=1$ for a three-cycle, $-2$ for a completely split prime, and $0$ for a transposition or the ramified prime $23$. I mark the completely split primes in green because their Frobenius fixes all three roots. The kernel calculation gives $59,101,167$ as the green markers in the figure. The slots reached by $A,B,C$ at the three cutoffs are respectively $(2,0,1),(0,1,2),(1,0,2)$, using slot numbers $0,1,2$. A green marker leaves every label in its current slot and contributes $-2\log p$ just after the cutoff. The moves between markers can permute the labels. [Prime weights](PrimeHornOrderedPath.lean#L38) · [Checked markers](PrimeHornFrobenius.lean#L63) · [Checked slots](PrimeHornFrobenius.lean#L76)

## The signed prime-cylinder volumes

A prime enters just after $x=p$ and leaves just after $x=2p$. Write $S(x)=\sum_{x/2\le p<x}w_p$. At $u=\log x$, the two disks have areas $\max(S(x)/\sqrt x,0)$ and $\max(-S(x)/\sqrt x,0)$. The difference recovers the signed slice. Integrating each disk stack along $u$ gives its Lebesgue volume. The smaller volume on $[U,(1+\delta)U]$ is exactly the quantity in the sextic prime-area criterion. These two stacks give the signed prime-cylinder reading. The corner tracks separately interpolate the labeled prime moves. Their angular clock can lose a constant weight through normalization, so I use the prime reading itself for the disk radii. [Disk volume](PrimeHornVolume.lean#L86) · [Angular rate](PrimeHornVolume.lean#L44) · [Identification with the field criterion](PrimeHornSexticVolume.lean#L53)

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

Lean states both results in logarithmic coordinates. Its carryover hypothesis says that every coefficient of an entry strictly inside the block is nonnegative. It includes the entry at the left marker and clips each exit at the right marker. The formulas apply at any height of the cutoff. [Clipped pulse identity](PrimeHornSexticWindow.lean#L55) · [Carryover bound](PrimeHornSexticWindow.lean#L93)

If the net volume in block $j$ is $D_j=V_{j,+}-V_{j,-}$, the minimum after joining blocks is

$$
\sum_j \min(V_{j,+},V_{j,-})
+\min\left(\sum_j[D_j]_+,\sum_j[-D_j]_+\right).
$$

The extra term is zero when the same side is smaller in every block. Returning the labels to their initial slots alone gives no such condition. A turn followed by its inverse and a swap followed by the same swap both return all three labels. Their sums of integer prime coefficients are $2$ and $0$ respectively. [Joining identity](PrimeHornWindowBounds.lean#L147) · [Kernel check of the two returns](PrimeHornWindowBounds.lean#L168)

The analytical estimate still required is that the joined minimum is at most $e^{\kappa U}$ on $[U,(1+\delta)U]$ for arbitrarily large $U$. For each $0<\kappa<1/2$, $\delta>0$ must be fixed across those windows. That estimate and the Dirichlet critical-line input modulo $23$ give Dedekind RH for this sextic in the existing Lean criterion. [Cofinal condition and implication](PrimeHornSexticVolume.lean#L57) · [Prime-area criterion](Discriminant23PrimeAreaClosure.lean#L13)

## A smaller-side switch at 829

I cut the rail at three consecutive completely split primes, $821,829,853$. The raw score is positive for $821<x\le829$ and negative for $829<x\le853$. The negative volume on the first block and the positive volume on the second are both zero. The smaller volume on their union is strictly positive. At $829$ the permutation fixes all three labels, and the contribution $-2\log829$ enters just after the cutoff. The proof compares the integer products in the two trace shells for all 32 integer cells. [Integer certificate](PrimeHornFlipData.lean) · [Consecutive markers](PrimeHornFlip829.lean#L67) · [Signs](PrimeHornFlip829.lean#L90) · [Volumes](PrimeHornFlip829.lean#L127)

Two successive quaternion marks determine the local permutation. I recover its weight as minus its standard trace times $\log p$. Either orientation of a three-cycle gives $+\log p$. With the prime positions retained, this recovers every signed block increment $D_j$ and the extra volume paid at a join.

$$
J=\frac{\sum_j |D_j|-\left|\sum_jD_j\right|}{2}.
$$

The sum of the drops on a consecutive decreasing run equals the difference between its endpoint readings. [Reading a local move](PrimeHornOrderedPath.lean#L68) · [Recovering the block increment](PrimeHornOrderedPath.lean#L101) · [Join formula](PrimeHornOutsideIn.lean#L25) · [Endpoint bound](PrimeHornOutsideIn.lean#L81)

## A bound from the distance between markers

Write $m(P,Q)$ for the smaller volume over the raw cutoffs $P$ to $Q$, measured along the log axis. For any positive integer markers $P\le Q$,

$$
m(P,Q)\le \frac{2\log Q}{P^{3/2}}(Q-P)^2.
$$

I take the sign whose reading at $P$ is nonpositive and integrate its maximum rise to $Q$. For that sign, an entry contributes the positive part of the signed prime weight and an exit contributes the positive part of its negative. Between two cutoffs, I charge the primes whose shell membership differs at the two ends. Their favorable gain minus their adverse gain is the exact displacement of the signed raw reading. Each charged change uses a distinct integer position, $p$ or $2p$, since twice a prime is composite. Each change weighs at most $2\log Q$. On a finite sequence of marker blocks, the sum of the squared-gap bounds plus $J$ bounds the joined minimum. [Exact gain identity](PrimeHornCrossings.lean#L51) · [Raw displacement bound](PrimeHornCrossingGaps.lean#L67) · [Squared-gap bound](PrimeHornCrossingGaps.lean#L105) · [Partition bound](PrimeHornCrossingGaps.lean#L126)

There is also a sufficient condition for a whole late window. Fix $\delta>0$ and write $u=\log x$. Suppose that on arbitrarily late windows $U<u\le(1+\delta)U$ I can choose one sign such that for every $u$ there is an earlier or equal cutoff $v$ with that signed reading nonpositive and

$$
\lceil e^u\rceil-\lceil e^v\rceil\le e^{u/2}.
$$

Then the smaller volume is at most $2\delta(1+\delta)U^2$. This fits the $e^{\kappa U}$ budget eventually for every $\kappa>0$. What remains is to establish those visits for the sextic primes, or to bound the event gains directly. [Window bound](PrimeHornCrossingGaps.lean#L146) · [Cofinal criterion](PrimeHornCrossingGaps.lean#L173)

For the completed class factor, a zero at $w$ with $\Re w>1/2+\kappa$ and $0<\kappa<1$ forces both prime areas above $e^{\kappa U}$ on every sufficiently late window of fixed relative width $\delta>0$. For either sign, Lean then finds a cutoff $u$ in that window where every preceding or equal nonpositive reading at $v$ satisfies

$$
\lceil e^u\rceil-\lceil e^v\rceil >
\frac{e^{\kappa U+u/2}}{2\delta Uu}.
$$

This uses the class factor's prime Mellin pole and its two signed area bounds. In the covered band $1/2<\Re w\le127/128$, the same class zero forces a boundary point on a Dottie disk at $T=\Im w+1/512$ where a proposed signed margin fails. That conclusion uses the modulus-$23$ Dirichlet input, a chart containing the disk and a complex differentiable weight on the closed disk. [Prime Mellin pole](Discriminant23PrimeMellin.lean#L45) · [Both area bounds](Discriminant23PrimeArea.lean#L32) · [Forced excursions](PrimeHornCrossingGaps.lean#L196) · [Painted boundary test](SexticTraceArea.lean#L183) · [Witness at the zero's height](PrimeHornOutsideIn.lean#L208)

## Reproducibility

Use the Lean $4.35.0$-rc3 imports from the [mixed theta replay](README.md#replay) and its [exact trace-area stage](discriminant23-exact-trace-area-replay.txt). Pass the directory containing `SexticTraceArea.olean` and its dependency directories to `-ImportPaths`, including the import for `Discriminant23PaintedFrobenius.olean`. From a PowerShell 7.4 or newer prompt at the repository root, use the pinned toolchain's bin directory, an array of compiled import directories and a fresh output directory.

~~~powershell
& ./validation/dottie-score/dedekind-mixed-theta/replay-discriminant23-prime-areas.ps1 `
  -LeanBin $leanBin -ImportPaths $importPaths -OutputFolder $outputFolder -PrimeHorn
~~~

[Original horn replay](prime-horn-replay.txt) · [Ordered path, crossing bounds and finite switch replay](prime-horn-ordered-replay.txt)
