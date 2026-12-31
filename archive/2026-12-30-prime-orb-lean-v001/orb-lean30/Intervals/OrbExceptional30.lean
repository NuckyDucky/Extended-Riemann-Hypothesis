import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exceptional dilations on the prime cylinder

The real-variable deductions of §21.3 from the prefix estimate in §28.4.
The prefix bound appears as an explicit analytic hypothesis. The cut can
be made at any nonnegative distance from the right end.
-/
noncomputable section
namespace PrimeOrb.Exceptional
open MeasureTheory Real Set
set_option maxHeartbeats 750000
variable {S : ℝ → ℝ} {R Q A D r h δ b M K : ℝ}

def bad (S : ℝ → ℝ) (Q δ R r : ℝ) : Set ℝ :=
  Icc (-R) r ∩ {v | Q+δ ≤ S v}

def Prefix (S : ℝ → ℝ) (A D R : ℝ) : Prop :=
  ∀ r ∈ Icc (-R) R, (∫ v in Icc (-R) r, (S v-A)^2) ≤ D*exp (r-R)

theorem charge (hs : Measurable S) (ha : A ≤ Q) (hd : 0 < δ)
    (hi : IntegrableOn (fun v => (S v-A)^2) (Icc (-R) R))
    (bound : Prefix S A D R) (hr : r ∈ Icc (-R) R) :
    volume.real (bad S Q δ R r) ≤ D*exp (r-R) / δ^2 := by
  let B := bad S Q δ R r
  have bm : MeasurableSet B := measurableSet_Icc.inter
    (measurableSet_le measurable_const hs)
  have sub : B ⊆ Icc (-R) r := inter_subset_left
  have fin : volume B ≠ ⊤ := measure_ne_top_of_subset sub (by simp)
  have j : IntegrableOn (fun v => (S v-A)^2) (Icc (-R) r) :=
    hi.mono_set (Icc_subset_Icc_right hr.2)
  have hc : IntegrableOn (fun _ => δ^2) B := integrableOn_const fin
  rw [le_div_iff₀ (sq_pos_of_pos hd)]
  have first : (∫ _v in B, δ^2) ≤ ∫ v in B, (S v-A)^2 := by
    apply setIntegral_mono_on hc (j.mono_set sub) bm
    intro v hv
    have ge : Q+δ ≤ S v := hv.2
    exact pow_le_pow_left₀ hd.le (show δ ≤ S v-A by linarith) 2
  rw [setIntegral_const,smul_eq_mul] at first
  have step := setIntegral_mono_set (s := B) j
    (Filter.Eventually.of_forall (fun x => sq_nonneg (S x-A)))
    (Filter.Eventually.of_forall (fun _x => fun hx => sub hx))
  exact first.trans (step.trans (bound r hr))

theorem cut (hr : 0 ≤ R) (hs : Measurable S) (ha : A ≤ Q) (hd : 0 < δ)
    (hi : IntegrableOn (fun v => (S v-A)^2) (Icc (-R) R))
    (bound : Prefix S A D R) (hD : 0 ≤ D) (hh : 0 ≤ h) :
    volume.real (bad S Q δ R R) ≤ D*exp (-h)/δ^2 + h := by
  by_cases hx : -R ≤ R-h
  · let B := bad S Q δ R (R-h)
    have s : bad S Q δ R R ⊆ B ∪ Icc (R-h) R := by
      rintro v ⟨⟨hl,hr⟩,hb⟩
      rcases le_total v (R-h) with l|r
      · exact Or.inl ⟨⟨hl,l⟩,hb⟩
      · exact Or.inr ⟨r,hr⟩
    have f : volume B ≠ ⊤ := measure_ne_top_of_subset
      (show B ⊆ Icc (-R) (R-h) from inter_subset_left) (by simp)
    have u := measureReal_mono s (measure_union_ne_top f (by simp))
    have w := u.trans (measureReal_union_le _ _)
    rw [volume_real_Icc_of_le (by linarith : R-h ≤ R),sub_sub_cancel] at w
    apply w.trans
    refine add_le_add ?_ le_rfl
    simpa only [show R-h-R = -h by ring] using
      charge hs ha hd hi bound (show R-h ∈ Icc (-R) R from ⟨hx,by linarith⟩)
  · have u := measureReal_mono (μ := volume)
      (show bad S Q δ R R ⊆ Icc (-R) R from inter_subset_left) (by simp)
    rw [volume_real_Icc_of_le (by linarith : -R ≤ R)] at u
    exact u.trans (le_trans (by linarith : R - -R ≤ h)
      (le_add_of_nonneg_left (by positivity)))

/-- The same estimate holds for every threshold, including the two
larger ones. The split point minimizes A exp(-h) + h for h ≥ 0. -/
theorem optimized (hr : 0 ≤ R) (hs : Measurable S) (ha : A ≤ Q) (hd : 0 < δ)
    (hi : IntegrableOn (fun v => (S v-A)^2) (Icc (-R) R))
    (bound : Prefix S A D R) (hD : 0 ≤ D) :
    let m := D/δ^2
    volume.real (bad S Q δ R R) ≤ min m (1+log (max 1 m)) := by
  intro m
  refine le_min ?_ ?_
  · simpa only [neg_zero,exp_zero,mul_one,add_zero] using
      cut hr hs ha hd hi bound hD (le_refl (0:ℝ))
  have h : 1 ≤ max 1 m := le_max_left ..
  have p : 0 < max 1 m := by linarith
  apply (cut hr hs ha hd hi bound hD (log_nonneg h)).trans
  refine add_le_add ?_ le_rfl
  rw [exp_neg,exp_log p,mul_div_right_comm,← div_eq_mul_inv,div_le_iff₀ p,one_mul]
  exact le_max_right ..

/-- The three allowances in Theorem 21.3, with one constant for all three.
Here log M = J log b when M = b^J. -/
theorem three (hb : 0 < b) (hm : 0 < M) (hK : 0 ≤ K)
    (hM : 1 ≤ log M) (hr : 0 ≤ R) (hs : Measurable S) (ha : A ≤ Q)
    (hi : IntegrableOn (fun v => (S v-A)^2) (Icc (-R) R))
    (bound : Prefix S A (K * (log M)^2 / (M^2 * b^98)) R) :
    volume.real (bad S Q (6*b/M) R R) ≤ K * (log M)^2/(36*b^100) ∧
    volume.real (bad S Q (6/M) R R) ≤ K * (log M)^2/(36*b^98) ∧
    volume.real (bad S Q (6/(M*b^49)) R R) ≤ K/36 + 2*log (log M) := by
  have lm : 0 < log M := by linarith
  have p : R ∈ Icc (-R) R := ⟨by linarith,le_rfl⟩
  refine ⟨?_,?_,?_⟩
  · apply (charge hs ha (by positivity : 0 < 6*b/M) hi bound p).trans
    rw [sub_self,exp_zero]
    exact le_of_eq (by field_simp; ring)
  · apply (charge hs ha (by positivity : 0 < 6/M) hi bound p).trans
    rw [sub_self,exp_zero]
    exact le_of_eq (by field_simp; ring)
  · apply (cut hr hs ha (by positivity : 0 < 6/(M*b^49)) hi bound (by positivity)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (log_nonneg hM))).trans
    refine add_le_add ?_ le_rfl
    rw [exp_neg,two_mul,exp_add,exp_log lm]
    exact le_of_eq (by field_simp; ring)

theorem best_cut {m u : ℝ} (hm : 1 ≤ m) :
    1+log m ≤ m*exp (-u)+u := by
  have p : 0 < m := by linarith
  have y := add_one_le_exp (log m + -u)
  rw [exp_add,exp_log p] at y
  linarith

/-- The first h units of a run suffice. The estimate on the signed
integral is needed only at this one length. -/
theorem right_edge {l a : ℝ} (hd : 0 < δ) (ha : A ≤ Q) (hh : 0 < h)
    (hl : -R ≤ l) (hr : r ≤ R) (hw : h ≤ r-l)
    (hi : IntegrableOn (fun v => S v-A) (Icc l (l+h)))
    (he : (∫ v in Icc l (l+h), S v-A)^2 ≤ a*δ^2*h*exp (l+h-R))
    (failure : ∀ v ∈ Icc l r, Q+δ ≤ S v) :
    Icc l r ⊆ Icc (R-(h+log (a/h))) R := by
  have hb : (∫ _v in Icc l (l+h), δ) ≤ ∫ v in Icc l (l+h), S v-A := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) hi measurableSet_Icc
    intro v hv
    have hv' : v ∈ Icc l r := ⟨hv.1,hv.2.trans (by linarith)⟩
    linarith [failure v hv']
  rw [setIntegral_const,smul_eq_mul,volume_real_Icc_of_le (by linarith : l ≤ l+h),
    add_sub_cancel_left] at hb
  have w := (pow_le_pow_left₀ (by positivity) hb 2).trans he
  have e : h ≤ a*exp (l+h-R) := by
    apply le_of_mul_le_mul_right _ (show 0 < δ^2*h by positivity)
    linarith
  have z : exp (R-(l+h)) ≤ a/h := by
    rw [le_div_iff₀ hh,← neg_sub (l+h) R,exp_neg,inv_mul_eq_div,
      div_le_iff₀ (exp_pos _)]
    exact e
  have cut' := (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) z)).mpr z
  exact Icc_subset_Icc (by linarith) hr

end PrimeOrb.Exceptional
end
#print axioms PrimeOrb.Exceptional.charge
#print axioms PrimeOrb.Exceptional.cut
#print axioms PrimeOrb.Exceptional.optimized
#print axioms PrimeOrb.Exceptional.three
#print axioms PrimeOrb.Exceptional.best_cut
#print axioms PrimeOrb.Exceptional.right_edge
