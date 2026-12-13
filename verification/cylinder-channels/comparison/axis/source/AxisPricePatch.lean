/-
Uses the arithmetic gluing lemma and mean expansion of OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0),
Price/Height/Arithmetic.lean. The rates and gluing terms use the
conventions of Price/Height/Spec.lean and Price/Height/Obstruction.lean.
-/
import AxisPriceRates
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec

/-!
# The bound at one finite collection of places

Patching p approximations costs the logarithm of p times the width.
After this cost the remaining gap times the mean is bounded below by
minus twice the binary fee times the negative finite-place mass.
-/

namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price (archEu archEu_tpow archEu_pos)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height (glue hasMean_of_support)
open NumberField Real Filter

variable {K X : Type} [Field K] [NumberField K] [Finite X] {C : ColdPrice K}

omit [NumberField K] in
private lemma loss_mul (r : Place K → ℝ) (n : ℕ) :
    loss (fun v => n * r v) = (fun v => n * loss r v) := by
  funext v
  cases v with
  | inf => simp [loss]
  | fin =>
    simp only [loss, mul_max_of_nonneg _ _ (Nat.cast_nonneg (α:=ℝ) n), mul_zero, mul_neg]

/-- A single power already satisfies a quantitative estimate. -/
theorem individual (bound : Radius C) {S : Finset Plane} (hs : S.Nonempty)
    {L : Layout Plane X} (hl : L.supp ⊆ S) {T : X → K}
    (ht : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ} {n : ℕ} (hn : 0 < n)
    (room : Flat.width S * log (Fintype.card s) < n * δ)
    (localData : ∀ v : s, ∃ Z, C.val (L.pow n) Z ≤ ↑((n:ℝ) * (C.real L T - δ)) ∧
      ∀ x, v.val.abv ((tpow T n - Z) x) ≤ exp (n * a v)) :
    0 ≤ (n * δ - Flat.width S * log (Fintype.card s)) *
      ((∑ v : s, v.val.place.weight * a v) + Price.arch T) +
      2 * fee S * (∑ v : s, v.val.place.weight * max 0 (-a v)) := by
  classical
  let r : Place K → ℝ
    | .inf w => log (archEu w T)
    | .fin v => if hv : v ∈ s then a ⟨v, hv⟩ else 0
  have rin (v : s) : r (.fin v) = a v := dite_eq_left v.property
  have rout (v : FinPlace K) (hv : v ∉ s) : r (.fin v) = 0 := dite_eq_right hv
  have hr := hasMean_of_support s rout
  simp_rw [rin] at hr
  have hneg : HasMean (loss r) (∑ v : s, v.val.place.weight * max 0 (-a v)) := by
    have ho (v : FinPlace K) (hv : v ∉ s) : loss r (.fin v) = 0 := by simp [loss, rout v hv]
    simpa only [loss, rin, mul_zero, Finset.sum_const_zero, add_zero] using hasMean_of_support s ho
  let R := L.pow n
  let V := tpow T n
  let w := Flat.width S * log (Fintype.card s)
  have supp : R.supp ⊆ S := (L.supp_pow n).trans hl
  have integral (x) : IsIntegral ℤ (V x) := IsIntegral.prod _ (fun i _ => hi (x i))
  choose Z price fin using localData
  obtain ⟨d, hd⟩ := glue (Z := Z) (r := fun v => n * r (.fin v))
    (fun v hv => by rw [rout v hv, mul_zero]) integral (by simpa only [rin])
  let U := ∑ v, d v • Z v
  have cheap : C.val R U ≤ ↑(n * C.real L T - (n * δ - w)) := by
    refine (C.val_sum_le hs supp (fun v => (price_le ..).trans (price v))).trans_eq ?_
    rw [← WithBot.coe_add, WithBot.coe_eq_coe]
    unfold w
    ring
  have full : C.val R V = ↑(n * C.real L T) := by
    rw [show C.val R V = _ from C.val_tpow L T n,
      C.val_eq_real L ht, ← WithBot.coe_nsmul, nsmul_eq_mul]
  have arch (u) : archEu u V ≤ exp (n * r (.inf u)) := by
    rw [show archEu u V = _ from archEu_tpow u T n, exp_nat_mul]
    change _ ≤ exp (log (archEu u T)) ^ n
    rw [exp_log (archEu_pos u ht)]
  have neg := hneg.const_mul n
  rw [← loss_mul] at neg
  have est := rate_gap bound hs supp integral full (sub_pos.mpr room) cheap hd arch
    (hr.const_mul n) neg
  apply nonneg_of_mul_nonneg_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  unfold Price.arch
  linarith only [est]

/-- Taking arbitrarily large good powers removes the explicit finite loss. -/
theorem height {C : ColdPrice K} (bound : Radius C) : C.height := by
  classical
  intro X _ L T ht hi s a δ hδ freq
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hl : L.supp ⊆ S := by simp [S]
  let w := Flat.width S * log (Fintype.card s)
  let m := (∑ v : s, v.val.place.weight * a v) + Price.arch T
  let d := 2 * fee S * (∑ v : s, v.val.place.weight * max 0 (-a v))
  by_contra! hm
  have pos : 0 < -m := neg_pos.mpr hm
  obtain ⟨n, data, hn, room, big⟩ := (freq.and_eventually
    ((eventually_gt_atTop 0).and
      (((tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually_gt_atTop w).and
       ((tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hδ pos)).eventually_gt_atTop
         (d - w * m))))).exists
  have low : 0 ≤ (n * δ - w) * m + d := individual bound hs hl ht hi s a hn room data
  linarith only [low, big]

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.individual
#print axioms FieldTarget.AxisPrice.height
