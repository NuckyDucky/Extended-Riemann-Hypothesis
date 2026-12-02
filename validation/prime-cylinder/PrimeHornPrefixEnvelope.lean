import PrimeHornSexticWindow

/-! What the discriminant −23 cylinder can already exclude when the
sextic classifications stop at a fixed prefix. -/
namespace PrimeHorn.PrefixEnvelope

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget Finset NumberField
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open private logWindow_eq_pulses from PrimeHornSexticWindow
open scoped Classical

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

def Eligible (p : ℕ) : Prop :=
  relativeGoodPrime F23 L23 p ∧ rationalPrimeSplitsCompletely F23 p

def Green (p : ℕ) : Prop := rationalPrimeSplitsCompletely L23 p

/-- Beyond m, only eligible primes contribute. The supplied predicate
classifies which of them receive the coefficient −2. -/
def weightUsing (m : ℕ) (split : ℕ → Prop) (p : ℕ) : ℝ :=
  if p ≤ m then discriminant23PrimeLogWeight p
  else if Eligible p then (if split p then -2 else 1) * Real.log p else 0

private theorem true_weight (p : ℕ) :
    discriminant23PrimeLogWeight p =
      if Eligible p then (if Green p then -2 else 1) * Real.log p else 0 := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have h := relativeGoodPrimeScore_eq_twice_classLogWeight p
  by_cases hp : relativeGoodPrime F23 L23 p
  · rw [relativeGoodPrimeScore, ite_eq_left hp,
      relativeDedekindPrimeScore_of_splitTower F23 L23 hp.1 hp.2.1 hp.2.2,
      discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank] at h
    by_cases hF : rationalPrimeSplitsCompletely F23 p <;>
      by_cases hL : rationalPrimeSplitsCompletely L23 p <;>
      norm_num [Eligible, Green, hp, hF, hL] at h ⊢ <;> linarith only [h]
  · simp [relativeGoodPrimeScore, hp] at h
    simpa [Eligible, hp] using h

private theorem modeled_true_weight (m : ℕ) :
    weightUsing m Green = discriminant23PrimeLogWeight := by
  funext p
  by_cases h : p ≤ m
  · simp [weightUsing, h]
  · simpa [weightUsing, h] using (true_weight p).symm

/-- The log mass newly classified green when passing from a to b. -/
def addedWeight (m : ℕ) (a b : ℕ → Prop) (p : ℕ) : ℝ :=
  if m < p ∧ Eligible p ∧ b p ∧ ¬ a p then Real.log p else 0

private theorem refinement_at_prime (m : ℕ) (a b : ℕ → Prop)
    (hab : ∀ p, a p → b p) (p : ℕ) :
    weightUsing m a p - weightUsing m b p = 3 * addedWeight m a b p := by
  by_cases hp : p ≤ m
  · simp [weightUsing, addedWeight, hp, Nat.not_lt.mpr hp]
  by_cases he : Eligible p
  · by_cases ha : a p
    · simp [weightUsing, addedWeight, hp, he, ha, hab p ha]
    · by_cases hb : b p
      · simp [weightUsing, addedWeight, hp, Nat.lt_of_not_ge hp, he, ha, hb]
        ring
      · simp [weightUsing, addedWeight, hp, he, ha, hb]
  · simp [weightUsing, addedWeight, hp, he]

theorem refinement_at_cutoff (m : ℕ) (a b : ℕ → Prop)
    (hab : ∀ p, a p → b p) (u : ℝ) :
    logWindow (weightUsing m a) (1/2) u - logWindow (weightUsing m b) (1/2) u =
      3 * logWindow (addedWeight m a b) (1/2) u := by
  unfold logWindow
  rw [← sub_mul, ← mul_assoc]
  apply congrArg (· * Real.exp (-(1/2 : ℝ)*u))
  simp only [window_eq_sum _ (Real.exp_pos u).le, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact sum_congr rfl fun p _ => refinement_at_prime m a b hab p

/-- Certifying greens lowers the upper bound. Certifying cycles raises
the lower bound. Both gaps measure precisely the missing class log mass. -/
theorem sextic_envelope_gaps (m : ℕ) (greens cycles : Finset ℕ)
    (hg : ∀ p ∈ greens, Green p) (hc : ∀ p ∈ cycles, ¬ Green p) (u : ℝ) :
    let a := fun p => p ∈ greens
    let b := fun p => p ∉ cycles
    logWindow (weightUsing m a) (1/2) u - exactTraceReading u =
        3 * logWindow (addedWeight m a Green) (1/2) u ∧
      exactTraceReading u - logWindow (weightUsing m b) (1/2) u =
        3 * logWindow (addedWeight m Green b) (1/2) u := by
  dsimp only
  rw [exactTraceReading_eq, ← modeled_true_weight m]
  exact ⟨refinement_at_cutoff m _ _ hg u,
    refinement_at_cutoff m _ _ (fun p hG hmem => hc p hmem hG) u⟩

private theorem added_reading_nonneg (m : ℕ) (a b : ℕ → Prop) (u : ℝ) :
    0 ≤ logWindow (addedWeight m a b) (1/2) u := by
  unfold logWindow
  apply mul_nonneg _ (Real.exp_pos _).le
  rw [window_eq_sum _ (Real.exp_pos u).le]
  apply sum_nonneg
  intro p _
  unfold addedWeight
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem sextic_envelope_bounds (m : ℕ) (greens cycles : Finset ℕ)
    (hg : ∀ p ∈ greens, Green p) (hc : ∀ p ∈ cycles, ¬ Green p) (u : ℝ) :
    logWindow (weightUsing m (fun p => p ∉ cycles)) (1/2) u ≤ exactTraceReading u ∧
      exactTraceReading u ≤ logWindow (weightUsing m (fun p => p ∈ greens)) (1/2) u := by
  obtain ⟨hu,hl⟩ := sextic_envelope_gaps m greens cycles hg hc u
  exact ⟨sub_nonneg.mp (hl.symm ▸ mul_nonneg (by norm_num) (added_reading_nonneg ..)),
    sub_nonneg.mp (hu.symm ▸ mul_nonneg (by norm_num) (added_reading_nonneg ..))⟩

open MeasureTheory Set in
/-- The volume between the extreme readings is a sum over the unresolved
eligible primes. Each contributes only where its pulse meets the window. -/
theorem integrated_envelope_width (m : ℕ) (greens cycles : Finset ℕ)
    (hd : ∀ p, p ∈ greens → p ∉ cycles) {a b : ℝ} {N : ℕ} (hN : Real.exp b < N) :
    (∫ u in Ioc a b, logWindow (weightUsing m (fun p => p ∈ greens)) (1/2) u -
      logWindow (weightUsing m (fun p => p ∉ cycles)) (1/2) u) =
      3 * ∑ p ∈ range N, addedWeight m (fun q => q ∈ greens) (fun q => q ∉ cycles) p *
        pulseVolume a b (Real.log p) (Real.log (2 * (p : ℝ))) := by
  let w := addedWeight m (fun q => q ∈ greens) (fun q => q ∉ cycles)
  calc
    _ = ∫ u in Ioc a b, 3 * ∑ p ∈ range N, primePulse (Real.log p)
        (Real.log (2 * (p : ℝ))) (w p) u := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      change logWindow _ _ u - logWindow _ _ u = 3 * ∑ p ∈ range N, _
      rw [refinement_at_cutoff m _ _ hd,
        logWindow_eq_pulses _ ((Real.exp_le_exp.mpr hu.2).trans_lt hN)]
    _ = _ := by rw [integral_const_mul, pulse_sum_integral_eq]

/-- The full lifetime uncertainty from one eligible prime. -/
theorem full_prime_width {p : ℝ} (hp : 0 < p) :
    3 * Real.log p * pulseVolume (Real.log p) (Real.log (2*p))
      (Real.log p) (Real.log (2*p)) =
      6 * Real.log p * ((Real.sqrt p)⁻¹ - (Real.sqrt (2*p))⁻¹) := by
  have he {t : ℝ} (ht : 0 < t) :
      Real.exp (-(1/2 : ℝ)*Real.log t) = (Real.sqrt t)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
  have hlt := Real.log_lt_log hp (show p < 2*p by linarith)
  rw [pulseVolume, max_self, min_self, ite_eq_left hlt, he hp, he (by positivity)]
  ring

end

end PrimeHorn.PrefixEnvelope

#print axioms PrimeHorn.PrefixEnvelope.refinement_at_cutoff
#print axioms PrimeHorn.PrefixEnvelope.sextic_envelope_gaps
#print axioms PrimeHorn.PrefixEnvelope.sextic_envelope_bounds
#print axioms PrimeHorn.PrefixEnvelope.integrated_envelope_width
#print axioms PrimeHorn.PrefixEnvelope.full_prime_width
