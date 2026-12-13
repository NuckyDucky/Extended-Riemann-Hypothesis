import DeterminantExact
import DeterminantLayer

/-! # One exact precision for every dilation at a scale

All primes visible to any admissible dilation satisfy p ≤ m² b¹⁰².
The squared factorial of that bound supplies a common modulus. This
choice is explicit and need not be small.
-/

namespace FieldTarget.PrimePairs.CylinderDet

open DeterminantBudget Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

noncomputable section

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

theorem core_upper {t : ℝ} (ht : t ∈ s.H.carrier)
    {p : Nat.Primes} (hp : p ∈ s.core.primes (t / s.X)) :
    p.val ≤ s.m ^ 2 * s.b ^ 102 := by
  have hb : 0 < (s.b : ℝ) := Nat.cast_pos.mpr s.b_pos
  have h₁ := (s.regH.subset ht).1
  have h₂ := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).2
  rw [div_mul_eq_mul_div, div_le_iff₀ s.X_pos] at h₂
  have h₃ : (p.val : ℝ) ≤ (s.m : ℝ)^2 * (s.b : ℝ)^102 := by
    calc
      _ = (1 / (s.b : ℝ)) * p.val * s.b := by field_simp
      _ ≤ t * p.val * s.b := by gcongr
      _ ≤ s.b * s.X * s.b := by gcongr
      _ = _ := by rw [s.X_eq, show 102 = 100 + 2 from rfl, pow_add]; ring
  exact_mod_cast h₃

def scaleModulus : ℕ := (Nat.factorial (s.m ^ 2 * s.b ^ 102)) ^ 2

theorem scaleModulus_pos : 0 < scaleModulus s :=
  pow_pos (Nat.factorial_pos _) _

theorem scaleModulus_dvd {t : ℝ} (ht : t ∈ s.H.carrier)
    (p : Nat.Primes) (hp : p ∈ s.core.primes (t / s.X)) :
    p.val ^ 2 ∣ scaleModulus s :=
  pow_dvd_pow_of_dvd (Nat.dvd_factorial p.property.pos (core_upper s ht hp)) 2

variable {K : Type} [Field K] [NumberField K]

theorem exact_scale (g : Gal(K/ℚ)) {t : ℝ} (ht : t ∈ s.H.carrier) :
    let A := copies (s.core.primes (t / s.X)) (count (scaleModulus s) g)
    (∀ p ∈ s.core.primes (t / s.X),
      (loss A p : ℝ) = precision K (scaleModulus s) * localFactor g p) ∧
    height A = precision K (scaleModulus s) * s.core.weight (t / s.X) (primeWeight g) := by
  refine ⟨?_, ?_⟩
  · exact fun p hp => exact_loss _ g hp (scaleModulus_dvd s ht p hp)
  · rw [exact_height _ g (scaleModulus_dvd s ht), localFactor_total]

theorem exact_scale_pass (g : Gal(K/ℚ)) {t : ℝ} (ht : t ∈ s.H.carrier) {u : ℝ} :
    height (copies (s.core.primes (t / s.X)) (count (scaleModulus s) g)) <
      precision K (scaleModulus s) * u ↔ s.core.weight (t / s.X) (primeWeight g) < u := by
  rw [(exact_scale s g ht).2, mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr
    (precision_pos K (scaleModulus_pos s)))]

end
end FieldTarget.PrimePairs.CylinderDet

namespace FieldTarget.PrimePairs.RelativeGrid

open Filter NumberField ArtinPrimitiveRootsConjecture
open CylinderDet RelativeSelector FixedDottieMesh MinimalCompositum DeterminantBudget
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {K k : Type} [Field K] [NumberField K] [Field k] (i : k →+* K)

/-- One explicit matrix for each direction and dilation, using the
same positive integer precision throughout each scale. -/
def ExactCap (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
    ∀ g : Layer i, ∃ t ∈ s.H.carrier,
      height (copies (s.core.primes (t / s.X)) (count (scaleModulus s) g.val)) <
        precision K (scaleModulus s) *
          (Real.log q / Module.finrank ℚ K + (s.b : ℝ) / s.m)

theorem exactCap_iff (q : ℕ) : ExactCap i q ↔ Cap i q := by
  refine forall_congr' fun P => eventually_congr ?_
  filter_upwards with s
  exact forall_congr' fun g => exists_congr fun _ =>
    and_congr_right fun ht => exact_scale_pass s g.val ht

/-- Test either one of the two nonidentity elements. -/
def ExactTurnCap (g : Turn) (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P, ∃ t ∈ s.H.carrier,
    height (copies (s.core.primes (t / s.X)) (count (scaleModulus s) g.val)) <
      precision Upper (scaleModulus s) * (Real.log q / 24 + (s.b : ℝ) / s.m)

theorem exactTurnCap_iff (g : Turn) (q : ℕ) :
    ExactTurnCap g q ↔ Cap lowerInclusion q := by
  rw [← turn_rankCap_iff g q, TurnRankCap, ExactTurnCap]
  refine forall_congr' fun P => eventually_congr ?_
  filter_upwards with s
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [exact_scale_pass s g.val ht, band_rankPass_iff]

theorem exact_turn_records (g : Turn) {q : ℕ} (hq : q.Prime)
    (cap : ExactTurnCap g q) (ha : FrobAnalytic Upper)
    (hk : DedekindZetaRH CommutatorField) (B : ℚ) (hB : twoCap Upper ≤ B) (N H : ℕ) :
    ∃ (t : ℕ) (D : GridData N H t),
      Measured Upper t t D ∧ checkGrid N H t t t B D = true :=
  records lowerInclusion hq ((exactTurnCap_iff g q).mp cap) ha hk B hB N H

end FieldTarget.PrimePairs.RelativeGrid

#print axioms FieldTarget.PrimePairs.CylinderDet.core_upper
#print axioms FieldTarget.PrimePairs.CylinderDet.scaleModulus_pos
#print axioms FieldTarget.PrimePairs.CylinderDet.scaleModulus_dvd
#print axioms FieldTarget.PrimePairs.CylinderDet.exact_scale
#print axioms FieldTarget.PrimePairs.CylinderDet.exact_scale_pass
#print axioms FieldTarget.PrimePairs.RelativeGrid.exactCap_iff
#print axioms FieldTarget.PrimePairs.RelativeGrid.exactTurnCap_iff
#print axioms FieldTarget.PrimePairs.RelativeGrid.exact_turn_records
