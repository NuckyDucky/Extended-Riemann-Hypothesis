# The final sample in a Hankel window

[LastTag31.lean](LastTag31.lean) imports UnitGrid31 with the original [GridPin](../../../hex-final31/grid/GridPin.json). All declarations are in SuperZeta.UnitGrid31. Write Hᵣ(m) for block f r m and let g agree with f except that g(N+2n+1)=f(N+2n+1)+η.

The three earlier blocks are unchanged by block_before. Expanding the last row of Hₙ₊₁(N+1) leaves every minor unchanged. The last cofactor is Hₙ(N+1) with sign +1. Thus block_last adds η Hₙ(N+1). By ratio_last,

    ratio g n N = ratio f n N + η Hₙ(N)/Hₙ₊₁(N).

The formal identity needs only Hₙ(N+1) ≠ 0 since Lean defines inverse zero to be zero. For ordinary complex division require also Hₙ(N) and Hₙ₊₁(N) nonzero. No nonvanishing assumption on the perturbed numerator is needed.

For fixed n, eventually_valid gives the required nonzero blocks for the actual data at every sufficiently large N. Then data_last holds simultaneously for all η. The stronger data_force says each target z has a unique perturbation

    η = (z − ratio data n N) Hₙ₊₁(N)/Hₙ(N).

In particular, the earlier samples alone cannot determine this raw ratio for arbitrary extensions. This experiment changes one window at a time. It does not impose an analytic model on the changed samples, bound the required perturbation, or give a joint perturbation of all overlapping windows. It concerns the complex ratio before nonlinear decoding.

## Evidence

The Lean research engine discovery seed SuperZeta.UnitGrid31.ratio had ID 5313697 on the GridPin revision. The first connection supplies recovered_radius_strip to phase_margin for the centering inequalities. Its role is in decoding. The cofactor argument uses Matrix.det_succ_row instead. History and equivalent queries and the Night prior index were consulted without inferring novelty.

The shared Lean 4.37 checker ran through the standard gate. Check1.log is an unsuccessful draft. The final [Check2.log](Check2.log) has seven reports using only propext, Classical.choice and Quot.sound. Verification with python -B Verify.py Check2.log checks 56 library hashes against the pinned manifest, UnitGrid31 source, the new source, matching capture and object, library order and axiom reports. [Verified.json](Verified.json) stores the hashes and consumer paths. This is a local check with pinned imports, without a fresh transitive rebuild.
