# The axial trace and the recovered spire rotations

## Reading the dashed line from 821 to 853

I measure each triangle corner's displacement along the prime rail, relative to the triangle's center and in units of its radius. Write those three signed numbers as $A,B,C$. The dashed line in the three-dimensional view plots the prime cutoff $x$ together with the complex number

$$
Z(x)=C+i(A-B)/\sqrt3.
$$

I call this curve the **axial trace**. The center of the triangle gives $A+B+C=0$. From one complex reading I recover $C=\Re Z$, $A=(-\Re Z+\sqrt3\Im Z)/2$, and $B=(-\Re Z-\sqrt3\Im Z)/2$. A zero trace means all three axial offsets are zero. The triangle can still turn in the plane perpendicular to the rail. [Lean inverse and rail rotation](../../validation/prime-cylinder/CylinderAxialTrace.lean)

The cubic $X^3-X-1$ gives two transpositions on this segment, at 827 and 839. Both swaps use B as their hinge. The first sends A ahead of the center and C behind it. The second exchanges those roles. Put $d=(-\sqrt3+i)/2$. With the widget's midpoint timing, Lean checks the two displayed excursions

| Cutoff $x$ | Axial trace $Z(x)$ | Crest |
| --- | --- | --- |
| $825<x<828$ | $d\sin(\pi(x-825)/3)$ | $x=826.5$, A ahead |
| $834<x<846$ | $-d\sin(\pi(x-834)/12)$ | $x=840$, C ahead |

The rest of the segment has $Z=0$. The second excursion covers four times as many cutoff units. Both have peak modulus one. The prime permutations specify the corner landings. The sine interpolation specifies the motion between them. At cutoffs 829 and 830 the trace is zero at both positions, while the signed box weight changes from positive to negative. The new contribution is the green prime 829 with weight $-2\log829$. It enters just after 829 because the box includes $x/2\le p<x$. [Prime cells and incoming labels in Lean](../../validation/prime-cylinder/CylinderAxialTrace.lean) · [Arithmetic sign change at 829](../../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean) · [Download the interactive figure](https://raw.githubusercontent.com/NuckyDucky/Extended-Riemann-Hypothesis/main/docs/figures/axial-trace.html)

## Which Mellin rotation can I see in the cylinder?

Let $u_j$ be the first-quadrant root of $u=\pm\cos u$ at positive quartet rank $j$. I recover it from the Mellin function $J(s;1)$ by subtracting the first $j-1$ root contributions. At $s_T=1/4+iT$, increasing $T$ by $h$ gives a limiting residual ratio with magnitude $e^{2h\arg u_j}$ and unit phase $e^{-2ih\log|u_j|}$. A cylinder slice at cutoff $x$ and input $w=2s_T$ picks up the unit phase $e^{-2ih\log x}$. Their angular rates agree exactly at $x=|u_j|$. Here I vary the spectral height and hold the cutoff fixed. In the axial trace above I vary the cutoff and follow the triangle. [Residual ratio and cylinder slice](../../lean/SuperZeta/MellinCylinderRotation.lean) · [Reading a root from the Mellin function](mellin-root-peeling.md)

For every real $x>\pi$ I can pick the root directly from $x$. With $j=\lfloor x/\pi+1/2\rfloor$, its log radius satisfies

$$
\big|\log|u_j|-\log x\big|\le\frac{\pi}{x-\pi}.
$$

This lets me replace each prime's **unit rotation** by the rotation of a specified spire root and keep the original sextic coefficient. Write $c_p=-2,0,+1$ for a completely split prime, a transposition, or a three-cycle, respectively, and omit the ramified prime 23. For any subset $P$ of primes in $N\le p<2N$, where $N$ is an integer and $N\ge2\pi$, the sum of the absolute errors satisfies

$$
\sum_{p\in P}\frac{|c_p|\log p}{\sqrt p}
 \left|e^{-2ih\log p}-e^{-2ih\log|u_{j(p)}|}\right|
\le \frac{8\pi|h|\log(2N)}{\sqrt N}.
$$

The bound holds for every shell and tends to zero for fixed $h$. It already counts each error with its absolute value, so it requires no cancellation among primes. The coefficients and the cutoff are arithmetic inputs to this comparison. [Nearest quartet theorem](../../lean/SuperZeta/MellinCylinderRotation.lean) · [Shell error in Lean](../../lean/SuperZeta/MellinCylinderShell.lean) · [Sextic weights from the Frobenius action](../../validation/dottie-score/dedekind-mixed-theta/PrimeHornOrderedPath.lean)

## Measuring the smaller volume

At log cutoff $v=\log x$, write $g(v)=e^{-v/2}\sum_{x/2\le p<x}c_p\log p$. On an interval $I=[U,V]$ the smaller volume $M$ is the smaller of the integrals of $\max(g,0)$ and $\max(-g,0)$. For a single reference $a$ on the whole window, use $h=\pi/[6(1+|U-a|+|V-U|)]$. The projection $k(v)=\cos(2h(v-a))$ then lies between $1/2$ and $1$ throughout $I$. Two measurements of the actual sextic give

$$
D=\int_I |g(v)|k(v)\,dv-\left|\int_I g(v)k(v)\,dv\right|,
\qquad M\le D\le 2M.
$$

The order in this formula matters. I add the prime weights in each slice before taking $|g(v)|$. In the figure, set the reference to quartet 266. On the interval from cutoff 821 to 853, numerical integration gives $M\simeq0.00180958$ and $D\simeq0.00361897$. Switching to quartet 2 gives $D\simeq0.00234216$ with the same $M$. [Projection bounds](../../lean/SuperZeta/CylinderPhase.lean) · [Sextic volume inequality](../../validation/prime-cylinder/SexticCylinderRotation.lean)

For the discriminant $-23$ sextic, Lean gives the critical-line conclusion if, for each $0<\kappa<1/2$, some $\delta>0$ admits arbitrarily large $U$ with $D\le e^{\kappa U}$ on $[U,(1+\delta)U]$. The reference $a$ can vary with the window. [Cofinal equivalence and Dedekind conclusion](../../validation/prime-cylinder/SexticCylinderRotation.lean)

### What an off-line sextic zero would do to the spire reading

I can also use a different root for every prime. Fix a height increment $h$ in the Mellin variable $s$. For each prime $p$, project its selected root's unit rotation onto that prime's own unit rotation. The resulting real number is

$$
m_p=\cos\!\bigl(2h(\log|u_{j(p)}|-\log p)\bigr).
$$

I multiply the prime's original signed weight $c_p\log p$ by $m_p$, add the weights in each box, then integrate the positive and negative parts. Write $\widetilde M_h(U,V)$ for the smaller of those two integrals. If $X=e^U\ge4\pi$, the change from the original smaller volume satisfies

$$
\big|\widetilde M_h(U,V)-M(U,V)\big|
\le 32\pi |h|\,\frac{\log X+2}{\sqrt X}
\qquad(V\ge U).
$$

The right side tends to zero for fixed $h$, even if the far endpoint moves arbitrarily far away. The spire proof gives the required inequality for the actual recovered roots on Lean 4.19. The field proof applies that same inequality to the prime weights of the splitting field of $X^3-X-1$ on Lean 4.35.0-rc3. [Root projection and volume bound](../../lean/SuperZeta/MellinCylinderShell.lean) · [Decay as the window moves out](../../lean/SuperZeta/CylinderWindowStability.lean) · [Sextic weights and volume](../../validation/prime-cylinder/SexticRootWindow.lean)

These two ways of measuring the cylinder give equivalent answers to the late-window test. If for every $0<\kappa<1/2$ there is a $\delta>0$ for which arbitrarily large $U$ satisfy $\widetilde M_h(U,(1+\delta)U)\le e^{\kappa U}$, the sextic's Dedekind zeta function satisfies RH. The contrapositive gives a prediction for an off-line zero. For each fixed $h$, there would be one $0<\kappa<1/2$ such that **every** $\delta>0$ gives $\widetilde M_h(U,(1+\delta)U)>e^{\kappa U}$ for all sufficiently large $U$. The starting point may depend on $\delta$. [Criterion and contrapositive in Lean](../../validation/prime-cylinder/SexticRootWindow.lean) · [Spectral axiom report](../../verification/mellin-root-peeling/cylinder-rotation-spectral-audit.txt) · [Field kernel replay](../../verification/mellin-root-peeling/cylinder-rotation-field-audit.txt)

## Reproducibility

1. From the repository root, run `python3 tools/check_lean.py --fetch-cache` to build the spire results with Lean 4.19.0 and audit the imported declarations. [Spectral replay](../../verification/mellin-root-peeling/cylinder-rotation-spectral-audit.txt)
2. With the field compiler, Mathlib checkout, and import-directory manifest from the field replay, run `python3 validation/prime-cylinder/replay.py rotations --lean PATH_TO_LEAN --mathlib PATH_TO_MATHLIB --imports PATH_TO_MANIFEST`. The script checks the pins, compiles into a fresh directory, audits the axiom reports, and replays the selected modules in the kernel. [Field replay script](../../validation/prime-cylinder/replay.py) · [Field replay receipt](../../verification/mellin-root-peeling/cylinder-rotation-field-audit.txt)
3. Download [the standalone HTML](https://raw.githubusercontent.com/NuckyDucky/Extended-Riemann-Hypothesis/main/docs/figures/axial-trace.html) and open it in a browser. Choose either crest to inspect the corner offsets. Choose **Mellin rotations** to compare a root and a cylinder slice at the same height increment.
