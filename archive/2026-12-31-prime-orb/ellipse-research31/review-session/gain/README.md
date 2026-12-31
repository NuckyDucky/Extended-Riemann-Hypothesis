# Common gain, geometric drift and independent factors

[Gain31.lean](Gain31.lean) uses SuperZeta.UnitGrid31.block and ratio directly via [GridPin](../../../hex-final31/grid/GridPin.json). Complex observations may be arbitrary.

For g(k)=c dᵏ f(k), block_drift proves Hᵣ(g,N)=cʳ d^(rN+r(r−1)) Hᵣ(f,N). Each index contributes a factor d to its own power, once across rows and once across columns. The doubled sum of indices is r(r−1). This works at r=0 too. For nonzero c,d the rank-r consecutive block quotient gains dʳ. The consecutive-rank quotient therefore gains exactly d by ratio_drift. At d=1 a common multiplier cancels by ratio_gain. This handles structured observation changes only.

For n=1 (the second-root estimate) let x,y,z,t be the four readings at N through N+3 and let u₀ through u₃ multiply them. Define

    K₀ = 1 + (1 − xz/(xz−y²)) (u₁²/(u₀u₂) − 1)
    K₁ = 1 + (1 − yt/(yt−z²)) (u₂²/(u₁u₃) − 1).

Then ratio_four proves Z′=(u₃/u₂)(K₁/K₀)Z assuming the two original 2×2 determinants and all four factors are nonzero. The relative equation ratio_four_relative also requires Z≠0. For uⱼ=exp(bⱼ), curvature_exp gives the exponential of minus the second difference inside each factor, as used in [Uncertainty](../recheck/Uncertainty.md).

Lean makes division by zero total. For ordinary complex quotients use only cases where the original and transformed formulas are defined, including K₀≠0 for the four-factor expression. Neither the branch condition for decoding nor the numerical uncertainty estimates are established by these algebraic identities.

## Verification

The engine's first discovery bridge for SuperZeta.UnitGrid31.ratio (ID 5313697) connects recovered_radius_strip to phase_margin for the decoder, independently of the row and column determinant identities needed here. The Night prior query surfaced TurnWindow.ratio. No historical novelty or full replay is claimed.

Check1.log is a failed draft. [Check2.log](Check2.log) records Lean 4.37 via the shared gate with exactly ten standard-axiom reports. The verifier command is python -B Verify.py Check2.log. It validates all 56 library hashes in the pinned grid manifest, the grid source, the new source and capture, the object and the ordered import list. [Verified.json](Verified.json) contains the resulting hashes and local paths.
