# Verification inventory for Lean 4.37.0

The twelve existing files have separate local checks with the matching basename in a .log file, including axiom reports on selected endpoints. These are local single-file results. No pass on a new remote project is inferred. `Pin.json` records the joint project and `WalkPin.json` the loaded quaternion import group. Unqualified imports below are exact module names. Mathlib suffixes are shown in full.

| Claim | Existing source | Direct imports | Checked endpoints, selected |
|---|---|---|---|
| README and Details, cyclic reference quaternion | [CornerCube](../../../../orb-cylinder/proofs/CornerCube.lean) | LiuTriplet | orbit_product, orbit, synchronise, phase_gap, phase_sharp, absolute |
| Same, cubic isometry and stability | [FibreCubic](../../../../orb-cylinder/proofs/FibreCubic.lean) | LiuOpposite, Mathlib.Tactic.Linarith, Mathlib.Tactic.Ring, Mathlib.Tactic.Positivity | global_skew, recover, cylinder_stability |
| Gaussian, finite signed balancing | [GaussianBalance](../../../../orb-cylinder/proofs/GaussianBalance.lean) | LiuAverage, Mathlib.Tactic.Tauto | partial_signs, moment_signs |
| Gaussian, closed-window inverse | [GaussianEdge](../../../../orb-cylinder/proofs/GaussianEdge.lean) | LiuAverageField, Mathlib.Tactic.FunProp, Mathlib.Tactic.FieldSimp | jump, visible, inverse |
| Precision, early selector and angular atom | [EarlyBand](../../../../orb-cylinder/proofs/EarlyBand.lean) | LiuAverageAngularUniform | full, robust, exact_mass, paint_mass |
| Precision, bounded log contrast | [Unbanded](../../../../orb-cylinder/proofs/Unbanded.lean) | LiuAverage | stable, stable_bounded, sharp |
| Precision, matched templates | [MatchedMarks](../../../../orb-cylinder/proofs/MatchedMarks.lean) | LiuRingDiagonal | matched, rare_agreement, separate |
| Cyclic, reconstruction after recutting | [Walk](../../../../orb-cylinder/proofs/Walk.lean) | PrimeOrbQuaternionProduct29 | tile_cut, cubic_K, decode, localize |
| SharedMark, compatibility | [SharedMark](../../../../orb-cylinder/proofs/SharedMark.lean) | PrimeOrbQuaternionProduct29 | no_cancel, bound, target, glue |
| AffineProbe, finite algebraic comparison | [AffineProbe](AffineProbe.lean) | LiuFrequency | reciprocal, variance, transfer, compare |
| Readers, inverse row height | [Height](Height.lean) | RecoveryMatrix, Mathlib.Algebra.Polynomial.Eval.Degree | cost, inverse_row |
| SpireShift, three signed reads | [SignedOrbit](../../../../orb-cylinder/proofs/SignedOrbit.lean) | DottieWords, DottieMarks | three_rounds, fixed |

## Second local batch, Lean 4.37.0

All rows below use Pin.json project_libs in order. The clean checks have one matching .log per module and print at most propext, Classical.choice and Quot.sound. All files also import Mathlib.Tactic.

| Source and log basename | Other direct imports | Local scope |
|---|---|---|
| EllipseShift29 | HelixCorners, EllipseCurvature, EllipseInert, HelixTracePopulation | Clean. Both ellipses, arbitrary integer multiplier, forward, exchange, quartic, trade, triangle and the 2,3,13 identity |
| EllipseTrade29 | HelixCorners, EllipseInert, HelixTracePopulation | Clean. Four-axis census, all divisors of 2262 and disagreement at 116 |
| EllipseAlternating29 | HelixCorners | Clean. Alternating identity at all exponent triples under the two second-order recurrences, applied to both ellipses |
| EllipseDirected29 | HelixCorners, EllipseCurvature, EllipseInert | Clean. Classification for zero-diagonal real weights on a finite family of independent positive balanced primes, all positive multipliers, either ellipse |
| TraceDegree29 | Mathlib.Algebra.Quaternion, Mathlib.LinearAlgebra.Matrix.Rank | Pass with two deprecated names. Unit quaternion degree reduction and matrix rank at most (d+1)^3 (e+1)^3 |

Four more files passed the final local checks. The logs carry the suffix `-wrap.log`. The earlier attempts on TraceRank29 and TracePrice29 apply to older source text.

| Module | Axiom reports | Scope |
|---|---:|---|
| TraceRank29 | 9 | Modular rank bounds, including paired tolerance |
| TraceLetters29 | 4 | Twelve-letter quaternion code |
| EllipseFlows29 | 2 | Free triangle coordinates and conditional rank |
| TracePrice29 | 8 | Equality denominator bounds and attainments |

## Remaining claims and suggested split

These are the original assignments. The tables above supersede them where explicit endpoints are listed. Integer scripts, rational checks, interval checks and the independent ReviewQuaternion.md support the notes but do not alter this status. The priorities indicate order within each family.

| Lead or suggested lane | Priority | Source notes | Further formal obligations |
|---|---|---|---|
| Unexpected | 2 | PrimeTrade | Remaining rank, integral circulation kernel and minimal collision size |
| Unexpected or commutative algebra | 3 | ShiftRing | Full polynomial annihilator ideal, free basis, Hankel determinant, lattice index, Smith invariants and 3-torsion quotient |
| Unexpected after shifts | 1 | TraceRank | Precise binomial dimension, borderline precision, matching constructions and bounds beyond the checked endpoints |
| Unexpected after shifts | 2 | RawLabels, QuadraticLabels | Integral reduction for arbitrary degree, word equality denominators, rational axes, quadratic selectors, sharp denominator obstructions and split thresholds |
| Parent | 1 | Mellin §§1–4,6 | Paired contour, precise truncation, discrete dyadic version, log derivative protection, lifted error measure, polynomial decrement and two full readings |
| Parent | 2 | Mellin §5 | Nonlinear root clusters, centroid and rate recovery, real interpolation at polylog cutoff |
| Parent | 3 | GapSquares | Shifted coefficient contour, positive Fourier weights, alias control, shorter square approximants A and B, eventual directions and uniform rank lower bound |
| Simultaneous | 1 | OddInverse, SparseTest | Even factorial inverse, conditioning, sharpness and Gaussian criterion |
| Simultaneous | 2 | MeshTilt, PrimeBarrier, Rotation | Mesh extrapolation with moving cutoffs, prime transport lower bound, simultaneous marked rotations and analytic tilt |
| Review | 1 | MarkedStrip, StripRate, StripResults, BeyondTip | Disk enclosure including neutral corners, two seed entry, convergence, strip optimality, uniform scaling and exterior cusp |
| Review | 2 | QuaternionStrip, BasinRadius, QuaternionResults | Genuine quaternion projection, tip asymptotic, sharp scale of the basin, matching nonplanar failure |
| Review | 3 | NormalProfile, NormalMaximum | Uniform transverse profile, maximization and sharp extremizers |
| Helix plans | 1 | HelixFaults, HelixForward | Distance capacities, designs and exponent minima, adaptive strategies, forward-only recovery with faults |
| Helix plans | 2 | HelixSums, HelixSparse | Aggregate function spaces, minimal binary and extra sampling, signed obstruction and positive adaptive sparsity |
| Additional quaternion | 1 | Cyclic, Boundary, SharedMark | Complete-rectangle cuts through degree seven, stability, sharp collisions, auxiliary observations and sharpness beyond the checked algebra |
| Additional quaternion | 2 | README, Details | Explicit inverse and optimal independent scalar selection, integer cubic gap and counterexample to a universal single probe |
| Additional dynamics | 1 | Rings, SpireShift | Distinct-radius fixed circles, monotonic tests, invariant full shift and winding precision beyond SignedOrbit |
| Additional Gaussian | 1 | Gaussian, Precision, Records | Infinite-tail and moving-boundary estimates, almost indistinguishable binary label assignments, fixed transcript lower bound and fresh queries |
| Additional shell | 1 | AffineProbe, OneBit | Original sampling and translation estimates beyond finite algebra, four offsets and sign comparison |
| Additional shell | 2 | AffineLimits, QuarterAudit | Matching sample-count obstructions, finite prime example, quarter normalization |
| Additional reconstruction | 1 | Readers, Minimax | Joint coordinate scaling, exact common denominator and conditioning, upper and lower growing-order transition including entire tails |

The assignments outside the three named partner lanes are suggestions for the coordinating lead. The source index records the verification state at publication. Recheck direct imports against the intended public project before use.



### Saved route for the remaining Hankel determinant

A short written reduction uses the first four powers of one axis as the base. The matrix C on these rows has rows (1,1,1,−1), (1,0,1,0), (0,1,0,1), (−1,1,1,1). The forward and exchange identities give CA=2B and CB=A+B for the count matrices. Adjoining a new independent axis replaces either matrix H by the block matrix with first row H, CH and second row CH, (C²−I)H. Subtract C times the upper block row from the lower. The new absolute determinant is the previous absolute determinant squared, and diag(C,C) preserves both identities. This is a proof strategy for the existing ShiftRing calculation. Lean integration remains unverified.
