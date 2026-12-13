import TraceGood

namespace CylinderBand.Twelve
open PrimeHorn Real MeasureTheory Filter Set CylinderBand.Order CylinderBand.Sieve
open scoped Classical
noncomputable section

/-- Both endpoint conventions and all twelve channels use a single offset
given by the closed cut at the right endpoint. -/
theorem eventual_twelve_pointwise (P : PlaceChoices) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/1000) (l : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let z := Order.state P (cutoff T) 0 true b
      ∀ k : Idx, ∀ x ∈ Icc a b, ∀ s : Bool,
        exp x * (channel (sieveState P T a z s x) k)^2 ≤ exp (δ/2*T) :=
  eventually_all.mpr fun k => sieve_channel_of_raw_bound P k hd hd' l
    (all_twelve_raw P k (by positivity) (by linarith))

/-- The path cost uses the ordered turn difference at the actual cut. -/
theorem eventual_twelve_path (P : PlaceChoices) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/1000) (l : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let z := Order.state P (cutoff T) 0 true b
      ∀ x ∈ Icc a b, ∀ s : Bool, pathCost P (cutoff T) z s x ≤ 50*exp (δ*T) := by
  filter_upwards [eventual_twelve_pointwise P hd hd' l, geometry (l := l) hd hd',
    eventual_unit] with T hc hg he
  obtain ⟨hT,_,ha,hb⟩ := hg
  dsimp only
  intro x hx s
  apply Sieve.transfer P (by linarith) ha (hx.2.trans hb) hd _ s he
  have hh := Finset.sum_le_sum (s := Finset.univ) fun k _ => hc k x hx s
  rw [← Finset.mul_sum, parseval, Finset.sum_const, Finset.card_univ, dimension, nsmul_eq_mul] at hh
  push_cast at hh
  have hm : exp (δ/2*T) ≤ exp (δ*T) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  linarith only [hh, hm, exp_pos (δ*T)]

theorem eventual_all_test (P : PlaceChoices) {δ B l : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ,
      B * test P (cutoff T) H T (radius T δ) l ≤ l^2/2 * exp (2*δ*T) := by
  filter_upwards [path_test P hd hd' hB hl, eventual_twelve_path P hd hd' l] with T ht hp
  exact ht _ hp

/-- All separations and all choices of primes above the rational primes
share the same threshold. -/
theorem eventual_uniform_test {δ B l : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : PlaceChoices) (H : ℕ),
      B * test P (cutoff T) H T (radius T δ) l ≤ l^2/2 * exp (2*δ*T) := by
  by_cases h : Nonempty PlaceChoices
  · obtain ⟨P⟩ := h
    filter_upwards [eventual_all_test P hd hd' hB hl] with T ht Q H
    rw [test_independent Q P]
    exact ht H
  exact Eventually.of_forall fun _ P => (h ⟨P⟩).elim

/-- Keep the packet, Gram and strictly chronological readings at the
same scale, cutoff and separation, including their centering terms. -/
theorem eventual_ordered_test {δ B l : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : PlaceChoices) (H : ℕ),
      let N := cutoff T
      let R := radius T δ
      let a := T-2*R
      let b := T+2*R
      packetTest P N H T R l = test P N H T R l ∧
      gramTest P N H T R l = test P N H T R l ∧
      test P N H T R l = 2 * forward P N H a b l +
        center (sample N) primeFactor a b l 1 / 24 ∧
      B * test P N H T R l ≤ l^2/2 * exp (2*δ*T) := by
  filter_upwards [eventual_uniform_test hd hd' hB hl] with T ht P H
  exact ⟨packetTest_eq .., gramTest_eq .., chronological .., ht P H⟩

/-- The zero-separation instance suffices for every translated measurable
band. The bound for all separations remains available at that same T. -/
theorem eventual_good_and_all_test {δ B l : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, 0 ≤ T ∧ ∀ P : PlaceChoices, Good P δ B l T ∧
      ∀ H : ℕ, B * test P (cutoff T) H T (radius T δ) l ≤ l^2/2 * exp (2*δ*T) := by
  filter_upwards [eventually_ge_atTop (0:ℝ), eventual_uniform_test hd hd' hB hl,
    all_escape (η := 0) le_rfl (show 0 < 2*δ by positivity) hB hl] with T hT ht he
  refine ⟨hT,fun P => ⟨?_,ht P⟩⟩
  intro i hi L hL hsub hb v hv hv'
  have hm : MeasurableSet (shiftBand T v l L) := hL.preimage (measurable_const.add measurable_id)
  obtain ⟨u,hu,hu'⟩ := he P (cutoff T) 0 (radius T δ) (cutoff_log hT) (by simp)
    (ht P 0) i hi _ hm (shifted_subset hl.le hv hv' hsub) (by rw [shift_width]; exact hb)
  rw [shifted_mask] at hu'
  exact ⟨v+u,⟨by linarith [hu.1],by linarith [hu.2]⟩,hu'⟩

theorem eventual_good_twelve (P : PlaceChoices) {δ B l : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, 0 ≤ T ∧ Good P δ B l T :=
  (eventual_good_and_all_test hd hd' hB hl).mono fun _ h => ⟨h.1,(h.2 P).1⟩

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.eventual_twelve_pointwise
#print axioms CylinderBand.Twelve.eventual_twelve_path
#print axioms CylinderBand.Twelve.eventual_all_test
#print axioms CylinderBand.Twelve.eventual_uniform_test
#print axioms CylinderBand.Twelve.eventual_ordered_test
#print axioms CylinderBand.Twelve.eventual_good_and_all_test
#print axioms CylinderBand.Twelve.eventual_good_twelve
