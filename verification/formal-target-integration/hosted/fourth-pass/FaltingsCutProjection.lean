import FormalTargets.EffectiveFaltingsCosets

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open EffectiveFaltingsCosets.AbelianSetting
namespace FourthPassHosted

/-- Drop only the additional cut-out certificates; retain the exact subgroup
witness, infinite-coset alternative and quantitative bound. -/
theorem cutCosets_implies_offCosets (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ)
    (e : ℕ → ℕ) (h : OffCutCosetsWith a B e) : OffCosetsWith a B := by
  intro g F _ A r c X m n σ law hhom hcut hlaw hsize hσ hl P z hz hP
  rcases h g F A r c X m n σ law hhom hcut hlaw hsize hσ hl P z hz hP with hc | hh
  · obtain ⟨H,hInf,_hH,_hPH,hall⟩ := hc
    exact Or.inl ⟨H,hInf,hall⟩
  · exact Or.inr hh

#print axioms cutCosets_implies_offCosets
end FourthPassHosted
