# Painting the prime line before the transform

[Parity jumps](../../verification/liu-cylinder/LiuParity.lean) recover a prime's mark before taking a sum. [The tagged cylinder reading](../../verification/liu-cylinder/LiuTagged.lean) applies the signed crossing rule at those entries.

Take a finite set of primes in \(x/2<p\le x\). Give each prime a mark and a real weight \(c_p\). For the restricted sextic score a turn weighs \(8\), a fixed prime weighs \(-16\), and a swap weighs zero. The residue filter sets \(c_p=0\) unless \(p\equiv1\bmod12\). The widget also accepts counterfactual marks and other residue filters. [Editable prime lines](../figures/painted-prime-lines.html)

## What the four readings remember

| Reading | Established connection | Condition for using it |
|---|---|---|
| Dottie height and the Gaussian ring | The marked return selects a disk containing the spectral input. A strict boundary margin propagates a signed exclusion into the disk. | The boundary estimates must hold for the factor and heights under consideration. [Height selection and margin](../../validation/dottie-score/dottie-height-signed-coverage.md) |
| Super-zeta and ordinary zeta | In \(0<\Re s<1/2\), the continued root sum meets its entire correction precisely when \(\zeta(2s)=0\), with matching vanishing order. | The identity applies to the unit spectrum at the doubled coordinate. [UnitSpectrum.lean](../../lean/SuperZeta/UnitSpectrum.lean) |
| Signed Gaussian Euler factors | Opposite signs above a split prime give \((1-p^{-2s})^{-1}\). Those primes disappear from the first-degree reading, as do inert primes of norm \(p^2\). | The signs come from the quartic character. Remaining higher-degree terms have a separate analytic bound. [Gaussian prime exclusion](gaussian-ideals-and-super-zeta.md#which-prime-signs-detect-an-off-line-gaussian-zero) |
| Restricted prime cylinder | The prime coefficient is determined by the cubic root count and the residue filter. The relative Dedekind transform restores the higher-prime-power correction. | The four-twist application still assumes cofinal area control. The rational Dirichlet GRH check applies on the abelian side. [Relative identity](../../validation/dottie-score/dedekind-mixed-theta/DedekindRelativePrimeArea.lean) · [Four twists](../../verification/formal-target-integration/evidence/liu-step5-20261210/cofinal/source/MinimalFourTwistApplicability.lean) · [Abelian scope](../../validation/prime-cylinder/DirectAbelianScope.lean) |

## Two square-zero marks

Use commuting \(u,w\) with \(u^2=w^2=0\) and an independent mixed coefficient \(uw\). Write \(a_p=p^{-s}\). The finite painted product is exactly

\[
\prod_p(1-u a_p(1+w c_p\log p))^{-1}
 =1+u\sum_p a_p+uw\sum_p a_pc_p\log p.
\]

At \(s=0\) the mixed coefficient is the raw score. The outer mark retains the first prime degree, and the inner mark records the paint on that degree. The product is finite, so evaluation at zero requires no continuation. The scalar arithmetic reading uses two nested real dual numbers. The quaternion trajectory can retain its order-dependent rotation separately. [Lean product, sign and span theorems](../../verification/cylinder-painting-research/CylinderCounterexampleLines.lean)

## Two controls

On the synthetic line \(97,109,157\), place one fixed mark and two identical turns. Moving the fixed mark from the first prime to the last preserves the ordinary prime layer, the multiset of marks, and the final rotation in both directions. The scores become \(8\log(109\cdot157/97^2)>0\) and \(8\log(97\cdot109/157^2)<0\). On the complete natural shell \(60<p\le120\), keep the original motion at every prime. Selecting residue 1 gives \(8\log73\), while selecting residue 5 gives \(-16\log101\). Only the first mask is the restricted target. [Control data](../../verification/formal-target-integration/evidence/liu-step5-20261210/counterexample-lines.json)

## Measuring complete triples and unmatched primes

Pair the first two turns with the first fixed prime inside the shell, then repeat by rank. For two turn positions \(t_1,t_2\) and fixed position \(f\), the triple contributes \(8\log(t_1t_2/f^2)\). With smallest and largest positions \(\ell,r\), the absolute contribution is at most \(16\log(r/\ell)\). Adding these bounds controls the complete triples. If at most \(K\) spans cover any position, integrating their indicator functions against \(dp/p\) gives total log span at most \(K\log2\). The Lean shell theorem takes this total span bound as a hypothesis. For the unmatched counts \(n_T,n_F\), the raw remainder has absolute value at most \((8n_T+16n_F)\log x\). [Earlier two-turn arrival inequalities](../../validation/dottie-score/dedekind-mixed-theta/prefix-deadlines.md)

The four cutoffs below are the archived outer green endpoints. Bounds use integer enclosures and round upward. Height is the raw score divided by \(\sqrt x\).

| Cutoff \(x\) | Complete triples | Unmatched turns / fixed | Upper bound from matched spans in height units | Upper bound on full absolute height | Observed absolute height, upper endpoint |
|---:|---:|---:|---:|---:|---:|
| 33,560,249 | 41,045 | 1 / 75 | 0.078673 | 3.692140 | 3.548923 |
| 67,115,603 | 78,749 | 293 / 0 | 0.206341 | 5.362747 | 4.951624 |
| 134,225,827 | 151,655 | 1,094 / 0 | 0.196470 | 14.334207 | 13.956396 |
| 240,007,109 | 263,223 | 1 / 184 | 0.074535 | 3.751383 | 3.605854 |

These measurements identify the unmatched primes as the main source of endpoint height at these four cutoffs. To transfer the estimate to Step 5, one needs quantitative control of the matching spans and the imbalance along enough arbitrarily late windows, including arrivals and departures between endpoints. [Reproduce the outward bounds](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_counterexample_lines.py)

## Two corner wheels and their return chords

For any projected corner path with vertices \(z_0,\ldots,z_n\), the phase planimeter adds the signed return chord \(\det(z_n,z_0)/2\) to the sum of its motion edges. A straight chord is already part of the measured area. For two synchronized paths \(A,B\) on the same oriented plane, let \(G\) denote this closed reading. There is also a mixed term \(M\):

\[
G(A+tB)=G(A)+tM+t^2G(B).
\]

On each edge \(M\) adds \((\det(A_i,B_{i+1})+\det(B_i,A_{i+1}))/2\), including the closing edge from \(n\) to 0. For \(C=-A-B\), area is unchanged by simultaneous negation of both planar coordinates, giving \(G(C)=G(A)+G(B)+M\). The coefficient of a square-zero perturbation of \(A\) in direction \(B\) reads precisely \(M\). Recovering \(G(C)\) also requires \(G(B)\). [Lean edge and closed-path identities](../../verification/cylinder-painting-research/CylinderPlanimeter.lean)

In the plane perpendicular to the rail, at the clockwise turn at 73, each corner contributes approximately \(-1.047198\) along the arc and \(+0.433013\) on its return chord, for \(-0.614185\) closed. The two-wheel mixed contribution is \(+0.614185\) closed. Summing the A and B readings alone therefore doubles the magnitude of C in this fixture. At 163 the orientations reverse. The replay samples the source quaternion poses along each arc and checks the analytic unit-circle arc and chord magnitudes. These are geometric areas. The Step 5 arithmetic endpoint height and positive rail area have separate definitions. [Pair-of-wheels replay](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_green_planimeter.cjs)

## From the motion to a bound on the positive area

On an isolated rail turn, the mixed A/B edge is the negative of the signed edge of one unit corner, including its closing chord. Its full magnitude is \(\pi/3-\sqrt3/4\) in either direction. During a swap, the tracks projected across the rail are straight and retrace on closure. In the \(xz\) plane through the rail, two corners sweep semicircles of radius \(\sqrt3/2\); their unsigned areas add to \(3\pi/4\). A fixed prime leaves both meters at zero. Reading sampled corner positions recovered 23 clockwise turns, 18 counterclockwise turns, 69 swaps and 21 fixed marks at the 131 primes from 59 to 853 under both published single-move clocks. This calibration uses a unit corner radius and known event boundaries. A completely stationary mark requires a prime tick to detect it. [Motion test](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_green_planimeter.cjs)

In the shell \(x/2<p\le x\), start a counter at zero and select \(p\equiv1\bmod12\). Add one for a turn, subtract two for a fixed mark, and leave the counter unchanged for a swap. Call its value at \(y\) inside the shell \(D_x(y)\), and its minimum there \(m_x\), including the initial zero. The raw arithmetic score \(S(x)\) obeys the finite partial-summation identity

\[
 S(x)/8=D_x(x)\log x-\int_{x/2}^x D_x(y)\,\frac{dy}{y}
 \ \le\ D_x(x)\log x-m_x\log2 .
\]

The signed integral is the area of the count staircase in log position. Each plateau and its width give an ordinary signed rectangle. The earlier corner return chord and this staircase integral are distinct measurements. The finite upper bound uses only the ending count and the lowest count. Taking positive parts and integrating with weight \(x^{-3/2}\,dx\) bounds the specified Step 5 area. Lean checks the finite identity, the lower bound on the signed integral, and the sum on the field's clipped log windows. [Count identity](../../verification/cylinder-painting-research/CylinderWheelCountArea.lean) · [Field application](../../verification/ordered-mass-cylinder/minimal-compositum/MinimalCompositumWheelArea.lean)

| Full cutoff interval | Archived positive area, approximately | Count-only bound, rounded up | Allowance |
|---|---:|---:|---:|
| \([32^4,32^5]\) | 8.89304 | 9.415354 | 32 |
| \([36^4,36^5]\) | 8.57912 | 9.108735 | 36 |
| \([40^4,40^5]\) | 8.22960 | 8.734880 | 40 |
| \([48^4,48^5]\) | 12.87259 | 13.518698 | 48 |

The full-window test consumes cubic orientation labels, filters by residue, and updates both ends of the prime shell. It does not render the late paths or use the measured score to calculate the bound. The allowance tests cover four finite windows. A cofinal proof requires control of the signed ending imbalance and the minimum-prefix correction as the windows move out. [Exact enclosures](../../verification/formal-target-integration/evidence/liu-step5-20261210/wheel-count-area.json) · [Integer replay](../../verification/formal-target-integration/evidence/liu-step5-20261210/check_wheel_count_area.py)
