# Routes for `PhaseSigned29.WindowBound`

`lib-phase-signed29-181d308193` · `9b3e5d26ec1e7dfd9a8c76c3dad7074c82fe7bcc4b3db97a88da1a7e5ecff38e`

Bounded loaded type references. Signatures and disjunctions are source previews. Inputs can include parameters and already proved premises. Check suppliers and audit each application separately.

Omitted by limit 0 · Search limits `[]` · Ambiguous names `[]`

## Direct conclusions (4)

- `ClaudeRung30.window_of_rates`  
  `(h : ∀ ε : ℝ, 0 < ε → MertensRate ε) : WindowBound`  
  `lib-proofs-ee369d3d10` · ID 5304716 · `a129ee5bdbb9cbb9f3b80d64d61b4b64a5a88ee47cb89f5eac9240687eebe166`
- `PhaseDistance29.of_comparison`  
  `(h : ∀ P : ScaleParams, ∃ D T : ℝ, ∀ᶠ n : ℕ in atTop, let X :=  … n^P.J : ℕ) : ℝ) ∃ Y : ℝ, X < Y ∧ Nonempty (Comparison X Y n P.c m D) ∧ (∫ y in box n, tail X Y n P.c y) ≤ T / m) : WindowBound`  
  `lib-phase-distance29-396b37248f` · ID 5127761 · `eaf9ad12a3aabdf93e867b4afd70caf0f8bab1466771a4d2f357b096b035208f`
- `SignedOrb23.bridge`  
  `(h : Input) : WindowBound`  
  `lib-phase23-c2b49df14d` · ID 5127246 · `26e220b581264fcd202f0f2e73659d00e0425e5a42821aac32c5f3fb63500370`
- `WindingEnergy.bridge`  
  `(h : Bound) : WindowBound`  
  `lib-classwalk-ace6de86c2` · ID 5127651 · `7616dd6882214a01ed808ff9516c97021e7eaee5f9d97e5b22e86b32772daf0a`

## Equivalences (4)

- `AmaralDual30.window_iff`  
  `: MaskBound ↔ WindowBound`  
  `lib-amaral-dual30-5ea14c0a3e` · ID 5128356 · `8931ca781ccfed8cb0b8213b24fd1ebd87568a8e2fc1f7e5a667f3317bbe2368`
- `AmaralSquare30.equivalent`  
  `: SampleBound ↔ WindowBound`  
  `lib-amaral-square30-959737f886` · ID 5128297 · `6af7a34fee5c016b794616c7534ab2dba8ad90bd99a74aaba3de10099d1758ce`
- `AmaralSquare30.harmonic_window`  
  `: HarmonicBound ↔ WindowBound`  
  `lib-amaral-square30-959737f886` · ID 5128311 · `6af7a34fee5c016b794616c7534ab2dba8ad90bd99a74aaba3de10099d1758ce`
- `WindingEnergy.equivalent`  
  `: Bound ↔ WindowBound`  
  `lib-classwalk-ace6de86c2` · ID 5127653 · `7616dd6882214a01ed808ff9516c97021e7eaee5f9d97e5b22e86b32772daf0a`

## Other type references (2)

- `OrbCrofton.Probe18.of_window`  
  `(h : PhaseSigned29.WindowBound) : AggregateNoExcess W`  
  `lib-phase-probe-orb29-d03893e32b` · ID 5036498 · `8cc1fdec3a3c8d9cde15380f2a421667fd2cfbf0038ada374d6e6c18f665b231`
- `PhaseSigned29.strict_of_window`  
  `(h : WindowBound) : StrictSigned`  
  `lib-phase-signed29-181d308193` · ID 5035977 · `9b3e5d26ec1e7dfd9a8c76c3dad7074c82fe7bcc4b3db97a88da1a7e5ecff38e`
