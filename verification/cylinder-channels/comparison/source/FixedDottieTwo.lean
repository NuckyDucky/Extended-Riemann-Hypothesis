import FixedDottiePowerTail

/-! # An arithmetic cap from the absolutely convergent value at two

At two the completed function exceeds its regularized part by f₀/2.
After this correction, twice the real part is a single field constant
controlling every outer disk and every finite radial cutoff.
-/

namespace FieldTarget.FixedDottieMesh

open Complex Metric
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.Hecke

noncomputable section

variable (K : Type) [Field K] [NumberField K]

/-- The pole correction on the side of absolute convergence. -/
theorem regularized_eq_dedekind {w : ℂ} (hw : 1 < w.re) :
    (Theta.mixedThetaPair K).Λ₀ w = zetaGammaFactor K w * NumberField.dedekindZeta K w -
      (Theta.mixedThetaPair K).f₀ / (w * (w-1)) := by
  let P := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  have hw₀ : w ≠ 0 := by rintro rfl; norm_num at hw
  have hw₁ : w ≠ 1 := by rintro rfl; norm_num at hw
  have hp := mul_ne_zero hw₀ (sub_ne_zero.mpr hw₁)
  have hm : P.Λ w = zetaGammaFactor K w * NumberField.dedekindZeta K w :=
    (P.hasMellin (s := w) (by rwa [hk])).2.symm.trans (Theta.hasMellin_mixedThetaPair K hw).2
  change P.Λ₀ w = _ - P.f₀ / _
  apply mul_left_cancel₀ hp
  rw [← hm, mul_sub (w * (w-1)), mul_div_cancel₀ _ hp, ← poleCleared_eq P hk w hw₀ hw₁,
    poleCleared, show P.g₀ = P.f₀ from mixedThetaPair_global_g₀_eq_f₀ K,
    show P.ε = 1 from mixedThetaPair_global_ε_eq_one K]
  ring

def twoMass : ℝ :=
  2 * (zetaGammaFactor K 2 * NumberField.dedekindZeta K 2 - (Theta.mixedThetaPair K).f₀ / 2).re

def twoCap : ℝ :=
  twoMass K + (65536 / 255) * ‖(Theta.mixedThetaPair K).f₀‖

theorem twoMass_eq : twoMass K = 2 * ((Theta.mixedThetaPair K).Λ₀ 2).re := by
  rw [regularized_eq_dedekind K (w := 2) (by norm_num), twoMass]
  norm_num

theorem thetaTail_le_twoMass {S : ℝ} (hS : 1 ≤ S) :
    thetaTail K S ≤ twoMass K / S := by
  rw [twoMass_eq]
  exact thetaTail_le_two K hS

theorem thetaTail_one_le_twoMass : thetaTail K 1 ≤ twoMass K := by
  simpa only [div_one] using thetaTail_le_twoMass K le_rfl

theorem twoMass_nonneg : 0 ≤ twoMass K :=
  (thetaTail_nonneg K 1).trans (thetaTail_one_le_twoMass K)

theorem fieldCap_le_twoCap : fieldCap K ≤ twoCap K :=
  add_le_add (thetaTail_one_le_twoMass K) le_rfl

theorem outer_bound_two (a : Address) :
    ∀ z ∈ closedBall (point a) (outer a), ‖mixedThetaCompletedReading K z‖ ≤ twoCap K :=
  fun z hz => (outer_bound K a z hz).trans (fieldCap_le_twoCap K)

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.regularized_eq_dedekind
#print axioms FieldTarget.FixedDottieMesh.twoMass_eq
#print axioms FieldTarget.FixedDottieMesh.thetaTail_le_twoMass
#print axioms FieldTarget.FixedDottieMesh.thetaTail_one_le_twoMass
#print axioms FieldTarget.FixedDottieMesh.twoMass_nonneg
#print axioms FieldTarget.FixedDottieMesh.fieldCap_le_twoCap
#print axioms FieldTarget.FixedDottieMesh.outer_bound_two
