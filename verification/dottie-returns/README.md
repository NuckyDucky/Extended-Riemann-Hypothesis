# Two clocks inside the Dottie Spire

**[Zoom to the fan](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/#fan)** · [New interval results, method and replay](DEPTH.md) · [Deep 4K image](../../site/widgets/dottie-spire/depth.png)

The Deep pass reduces the 418,229 black arithmetic limits in the hybrid image to 104,216. Of those newly colored pixels, 13,593 now have a paired period and 300,420 have one known path. Pairs shows only changes with a paired period, including 252,684 previously single-path pixels. The tables below describe the original hybrid pass.

[Paint all 32 cycles and explore Sirius](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/paint/) · [Quaternion results, formulas and interval tests](PAINT.md)

[Open the 4K atlas](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/) · [Original render](../../site/widgets/dottie-spire/original.png) · [Refined render](../../site/widgets/dottie-spire/refined.png) · [Recovery map](../../site/widgets/dottie-spire/recovery.png)

**The paired period alone loses information about the two scalar orbits.** In the viewer choose **1,932 A**, then **1,932 B**. Both return after 1,932 updates. In A the two scalar periods are 42 and 23. In B they are 42 and 46. Advancing by one step exchanges the two scalar periods. No choice of starting phase can turn one unordered pair into the other.

The table uses zero-based columns and rows measured from the upper left of the full image. The calculation uses binary64 parameters, with the right half sampled by NumPy linspace. Read the integers in this table to reproduce the exact inputs instead of retyping the rounded coordinates in the viewer.

| Sample | Column, row | Directed first returns (+, −) | Paired period | Two-step periods (P, Q) |
|---|---|---|---|---|
| A | 2186, 967 | 46, 84 | 1932 | 42, 23 |
| B | 2170, 398 | 92, 84 | 1932 | 42, 46 |
| Long return | 2110, 483 | 80, 126 | 5040 | 63, 40 |
| 32 orbits | 2163, 379 | 128, 64 | 128 | 32, 64 |
| Disagreement | 2074, 409 | 128, 17 | 128 | mixed case |

Across the data, **151 of 399** distinct periods with two even returns have at least two unordered decompositions. Period 120 has ten. Dropping the even restriction gives 219 of 468, but some of those differences can come from a transient. Only the even-even count supports the two scalar clocks interpretation directly. The parameter changes from point to point. The observation does not assert that two different phases on one orbit have different unordered scalar periods.

## Hold P fixed and advance Q

Select A or B, then choose **One scalar step** or **Two steps**. These moves change the independent scalar phases at the same parameter. They do not change the original starting cap in the image.

Two paired updates advance both scalar clocks once. When their lengths differ, odd times exchange the lengths and cannot realize a shift that keeps the original ordering. To hold $P$ fixed and move $Q$ forward one scalar step, we need

$$k=0 \pmod{42},\qquad k=1 \pmod{q}.$$

* **A** has $q=23$. Take $k=714$, or 1,428 paired updates. In fact every combination of phases is on the same paired orbit.
* **B** has $q=46$. No such $k$ exists. The independently shifted point has the same primitive period 1,932 on a second orbit. Moving $Q$ by two steps works at $k=462$, or 924 paired updates. The two orbits cover the whole product of the scalar cycles.

[Phase.lean](Phase.lean) proves the orbit statements for the given scalar lengths, then connects them to the first-return assumptions with Dottie.from_A and Dottie.from_B. In B, the parity of the relative offset distinguishes the two orbits. This is a discrete distinction between phase choices. It does not measure a geometric distance in the parameter plane, or show that the original cap visits both cycles.

## How many orbits have the same period?

Choose **32 orbits · period 128**. Keep P fixed and drag the Q slider. At shift 1 the pair moves to a different orbit. At shift 32 it is back on the original orbit, 64 paired updates further along. At shift 64 it is back at the starting point. These are independent phase choices on the limiting scalar cycles. The picture marks one parameter throughout.

For positive unequal scalar periods $p,q$, label a phase choice by $(i,j)$ and write $g=\gcd(p,q)$. Each pair of updates increments both indices, so $j-i$ modulo $g$ stays fixed. Odd times swap the unequal periods. Conversely, the Chinese remainder theorem gives a common time whenever two relative offsets agree modulo $g$. Thus the product of the two phase sets meets exactly

$$g=\gcd(p,q)\quad\text{paired orbits, each of primitive period}\quad 2\mathrm{lcm}(p,q).$$

[Clocks.partition](Classes.lean) proves this rule. The viewer numbers the residues from 1 through $g$, starting at relative offset zero. The theorem Dottie.thirty_two uses the directed return hypotheses 128 and 64 to give 32 pairwise disjoint cycles. It makes no claim about other cycles outside this product or the size of their basins.

Of 693 distinct unordered unequal pairs of even returns in the table, 273 give more than one orbit. The largest value of $g$ in that sample is 32. These counts are over return pairs, not the area of the image.

### Distance on one cycle

[Clocks.displacement](Classes.lean) proves an exact criterion. Hold $P$ fixed. A shift of $t$ scalar steps in $Q$ stays on the original orbit **and** moves $Q$ a positive complex distance if and only if $\gcd(p,q)\mid t$ and $q\nmid t$.

For the 32-orbit example, [the interval calculation](phase_distances.py) encloses the chord $|Q_t-Q_0|$ and the modulus $|Q_t|$ of the limiting phase. The first column counts scalar updates of $Q$ alone. The other time column counts updates of the original paired map.

| Shift | Original orbit? | Paired time to reach it | Chord | Modulus |
|---|---|---|---|---|
| 0 | Yes | 0 | 0 | 1.000000 |
| 1 | No | Unreachable | 0.914482 | 1.602308 |
| 32 | Yes | 64 | 30.705277 | 31.695410 |
| 64 | Yes | 0 modulo 128 | 0 | 1.000000 |

Each displayed decimal is within $10^{-6}$ of the quantity under the interval tests. On the mirrored sample choose shift 31. The real exponent exceeds binary64 range. Both base-ten logarithms lie between $5.82381\times10^{322}$ and $5.82382\times10^{322}$. The calculation divides the real exponent by $\log 10$ and uses the triangle inequality to bound the chord without exponentiating that value. These numeric enclosures come from FLINT, outside Lean.

## From the original tower to a return

The original [reciprocal map](../../lean/SuperZeta/Reciprocal.lean) starts at $(P,Q)=(1,1)$ and sends the pair to $(\exp(LQ),\exp(-LP))$. Follow its exponents instead of taking logarithms of observed values. The two marked strands start at $(L,0)$ and $(-L,0)$ and evolve by

$$R(K,E)=(-K,K\exp E).$$

The ordered map applies $R$ to each strand and exchanges their slots. The first strand starts at $Q$, so the order of the scalar periods reverses in the table. Equality after exponentiation determines the entire next lifted state. This is why projection preserves the primitive period on a periodic orbit even though the complex exponential itself is many-to-one.

For $E=a+ib$ the sign of the next real coordinate comes from a bounded calculation,

$$\Re(K\exp E)=e^a H,\qquad H=\Re K\cos b-\Im K\sin b.$$

When $a\ge700$ and $H\le-10^{-100}$, the next real coordinate lies below $-(a+10^6+24596)$. The following exponential returns to a tiny box near zero. [Dottie.shortcut](Bounds.lean) also accounts for the gain or loss accumulated before the jump. The CPU can use this bound without expanding the tower. The GPU pass uses a separate numerical shortcut with FP64 guards.

For each initial sign, the interval pass checks a square $D$ about zero of coordinate radius $2^{12-p}$, using $p=192,1152,4096$ bits in turn. It tracks the entire starting box, excludes every intermediate visit to the box, checks strict return, and bounds the log derivative above by a negative number. Each derivative factor has modulus $|K|\exp(\Re E)$. The bound is uniform in the initial exponent for one fixed parameter. The contraction theorem gives an attracting periodic orbit. The marked starting cap can approach it asymptotically.

## How the clock is read

| First returns | Period rule |
|---|---|
| Both even | The least common multiple. Both paths keep their signs. |
| Both odd and equal | The common length. The two paths exchange simultaneously. |
| Both odd and unequal | The sum. Both directed arcs must be traversed. |
| Even length $r$, odd length $o$ | The odd path joins the even loop. A half turn suffices exactly when $2(o\bmod r)=r$. Otherwise the period is $r$. |

For the last row of the sample table the odd offset is 17, far from the half turn of 64. The FP64 candidate of 144 and its reflection are the two disagreements among 83,977 overlap locations. Both readings are retained. At the original point, the full GPU search had stopped before the Triton pass.

## What Lean checked

| File | Result |
|---|---|
| [ReturnClocks](ReturnClocks.lean) | Minimality for independent loops, an exchanged pair, and a single loop with an offset |
| [Capture](Capture.lean) | Closed contracting arcs give a limiting phase along a positive stride of the marked pair |
| [Spire](Spire.lean) | Tagged lift, exact projection, reflected clock symmetry and periodicity in the project's original step |
| [Bounds](Bounds.lean) | Derivative, overflow shortcut, and the implication from the two uniform first-return tests to capture |
| [Geometry](Geometry.lean) | Two scalar periods on the same limiting phase, the one-step swap, and a counterexample to recovering the smaller scalar clock from the total on all positive even inputs |
| [Phase](Phase.lean) | Reachability of independent scalar phases and the second 1,932-cycle |
| [Classes](Classes.lean) | Relative phase modulo the gcd, exact partition into paired orbits and the 32-cycle family |
| [QuaternionPaint](QuaternionPaint.lean) | Paint axes, cyclic trace, cosine determinant, phase-independent gains and the odd-period lift |
| [Sample](Sample.lean) | All 4,060 distinct triples in the stored half and the reversed inputs pass the clock formula by kernel reduction |
| [Audit](Audit.lean) | [Transitive axioms](axioms.txt) of the audited results |

**Proof boundary.** Dottie.conclusion assumes the two analytic Test propositions. The concrete complex enclosures are checked by [a separate FLINT replay](interval_replay.py). Lean does not check FLINT, binary64 rounding, the renderer, or the table decoder. The unconditional finite calculation Dottie.Sample.all_records checks integer arithmetic on the generated table. The Python audit binds that table to the viewer records. No conclusion about an entire parameter pixel follows from its center. This is a dynamics experiment separate from the ERH theorem and its dependencies.

## Repeat the checks

Run from the repository root. The first command uses only Python's standard library. For the numerical commands use Python 3.12 with the indicated wheels.

~~~sh
python verification/dottie-returns/audit.py
python -m pip install numpy==2.5.5 python-flint==0.9.0
python verification/dottie-returns/phase_distances.py
python verification/dottie-returns/paint_study.py
python verification/dottie-returns/interval_replay.py --examples
python verification/dottie-returns/interval_replay.py --workers 4
~~~

Use the pinned Lean 4.35.0 toolchain and mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The verification script builds fresh objects in a temporary directory, compares the axiom output and optionally replays Audit including its imports from an empty environment.

~~~sh
lake exe cache get Mathlib.Algebra.Quaternion Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Dynamics.PeriodicPts.Defs Mathlib.Topology.MetricSpace.Contracting Mathlib.Tactic.Ring Mathlib.Analysis.Calculus.MeanValue Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Analysis.Complex.ExponentialBounds
lake env python verification/dottie-returns/verify.py --fresh
~~~

[Local replay record](replay.txt) · [Source and asset hashes](hashes.txt) · [Hosted workflow](../../.github/workflows/dottie-returns.yml)

## Render again

On Windows x64 with Python 3.12 and a compatible NVIDIA GPU, use an isolated Python environment. The first run compiles the Triton kernel. The output directory must be new. The headless renderer uses the same kernels as the lab. No GPU is needed for the online viewer or the proof checks.

~~~sh
python -m pip install -r verification/dottie-returns/renderer/requirements.txt
python verification/dottie-returns/renderer/render_spire.py Spire4K --width 4097
~~~

The new period.png corresponds to the published refined.png. The published recovery map marks both conflicting samples white. FP64 candidates can vary by device. The numerical arrays and the alternate GPU readings are retained in the new output. The Python script audit.py --generate only regenerates the Lean arithmetic table from the published arcs.js.

The grid spans $[-0.14,0.14]\times[0.505,0.745]$. The half grid includes the center column. Left-side data use reflection $L\mapsto-\overline L$ and exchange the directed lengths. The viewer's arcs.js contains base64 records of six signed little-endian 16-bit integers, in order of column offset from center, row, plus length, minus length, minimal period and earlier code. A prior code of −6 denotes an interval return multiple. A positive prior code records a GPU candidate.

Of 14,388,664 locations, the initial render left 1,506,879 unresolved. The new GPU pass produced 388,322 additional candidates. The CPU found return multiples at 128,788 additional locations, of which 128,628 passed the minimality checks. A further 507,452 have one returning path only. The remaining 482,317 have neither a new period nor a partial return. A resource limit gives no evidence of escape.

[Original counts](../../site/widgets/dottie-spire/counts.json) · [First-return counts](../../site/widgets/dottie-spire/first-returns.json)
