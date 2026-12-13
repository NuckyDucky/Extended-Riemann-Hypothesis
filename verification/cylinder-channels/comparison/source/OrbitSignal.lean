import OrbitPhase

/-!
# Phase-sensitive lower bounds

The Gaussian phase, score, and the final compatibility statement follow OpenAI math
Primes/Select/Dominance, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The score identity and Gaussian conjugation below adapt those computations.
We count both leading labels when present and charge each remaining label its own
weighted exponential error.
-/
namespace FieldTarget.OrbitPhase
open Real Filter Topology
open scoped ComplexConjugate Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection

theorem real_signal (A e : ℂ) :
    (A * Complex.exp e).re = (‖A‖ * cos (A.arg + e.im)) * exp e.re := by
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im, cos_add,
    ← Complex.norm_mul_cos_arg A, ← Complex.norm_mul_sin_arg A]
  ring

theorem leading_term (A e : ℂ) {κ : ℝ} (hcos : κ ≤ cos (A.arg + e.im)) :
    (‖A‖ * κ) * exp e.re ≤ (A * Complex.exp e).re := by
  rw [real_signal]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (norm_nonneg _))
    (exp_pos _).le

variable {c : ℝ} {S : Finset ℂ} {z : ℂ}

/-- The second copy of the leader is present exactly for a nonreal conjugate in the set. -/
theorem weighted (hz : z ∈ S) (C : ℂ → ℂ) (hconj : C (conj z) = conj (C z))
    {T u κ : ℝ} (hcos : κ ≤ cos ((C z).arg + (phase c T u z).im)) :
    ((if conj z ∈ S.erase z then 2 else 1 : ℝ) * (‖C z‖ * κ)) * exp (phase c T u z).re -
        (∑ w ∈ (S.erase z).erase (conj z), ‖C w‖ * exp (phase c T u w).re) ≤
      ∑ w ∈ S, (C w * Complex.exp (phase c T u w)).re := by
  let f (w : ℂ) := (C w * Complex.exp (phase c T u w)).re
  let R := (S.erase z).erase (conj z)
  have ht : -(∑ w ∈ R, ‖C w‖ * exp (phase c T u w).re) ≤ ∑ w ∈ R, f w := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [neg_le]
    unfold f
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul,Complex.norm_exp]))
  have hlead : (‖C z‖ * κ) * exp (phase c T u z).re ≤ f z := leading_term _ _ hcos
  have hsum : (∑ w ∈ S, f w) =
      (if conj z ∈ S.erase z then 2 else 1 : ℝ) * f z + ∑ w ∈ R, f w := by
    rw [← Finset.add_sum_erase S f hz]
    by_cases h : conj z ∈ S.erase z
    · have he : f (conj z) = f z := by
        have heq : phase c T u (conj z) = conj (phase c T u z) := by simp [phase,map_ofNat]
        unfold f
        rw [heq,hconj,Complex.exp_conj,← map_mul,Complex.conj_re]
      rw [ite_eq_left h, ← Finset.add_sum_erase (S.erase z) f h, he]
      unfold R
      ring
    · unfold R
      rw [ite_eq_right h, Finset.erase_eq_of_notMem h, one_mul]
  change _ ≤ ∑ w ∈ S, f w
  rw [hsum, sub_eq_add_neg, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hlead (by split <;> norm_num)) ht

private theorem ordinate (c T u : ℝ) (z : ℂ) (hT : 0 < T) :
    (phase c T u z).re = score c z (u/T) * T := by
  simp [phase, score, pow_two]
  field_simp

/-- Each competing score may have its own positive gap. The target gap is independent. -/
theorem nonuniform (hz : z ∈ S) (C : ℂ → ℂ) (hnz : C z ≠ 0)
    (hconj : C (conj z) = conj (C z)) {B d κ : ℝ} (hd : 0 < d) (hκ : 0 < κ)
    (gap : ℂ → ℝ) (hg : ∀ w ∈ (S.erase z).erase (conj z), 0 < gap w) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      B + d ≤ score c z (u/T) →
      (∀ w ∈ (S.erase z).erase (conj z), score c w (u/T) + gap w ≤ score c z (u/T)) →
      κ ≤ cos ((C z).arg + (phase c T u z).im) →
      exp (B*T) ≤ ∑ w ∈ S, (C w * Complex.exp (phase c T u w)).re := by
  let R := (S.erase z).erase (conj z)
  let M := (if conj z ∈ S.erase z then 2 else 1 : ℝ) * (‖C z‖ * κ)
  have hm : 0 < M := by
    have hnorm := norm_pos_iff.mpr hnz
    exact mul_pos (by split <;> norm_num) (mul_pos hnorm hκ)
  have decay {a : ℝ} (ha : 0 < a) :
      Tendsto (fun T : ℝ => exp (-a*T)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have ht : Tendsto (fun T : ℝ => ∑ w ∈ R, ‖C w‖ * exp (-(gap w)*T)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum R (fun w hw => (decay (hg w hw)).const_mul ‖C w‖)
  have hsmall := ((decay hd).add ht).eventually (ge_mem_nhds (by simpa using hm : 0 + 0 < M))
  filter_upwards [hsmall, eventually_gt_atTop 0] with T h Tpos u hB hrest hcos
  let E := exp (phase c T u z).re
  have scale {s a : ℝ} (hs : s + a ≤ score c z (u/T)) :
      exp (s*T) ≤ exp (-a*T) * E := by
    unfold E
    rw [← exp_add, ordinate _ _ _ _ Tpos, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs Tpos.le]
  apply le_trans _ (weighted hz C hconj hcos)
  apply le_sub_iff_add_le.mpr
  change exp (-d*T) + (∑ w ∈ R, ‖C w‖ * exp (-(gap w)*T)) ≤ M at h
  apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [add_mul, Finset.sum_mul]
  refine add_le_add (scale hB) (Finset.sum_le_sum fun w hw => ?_)
  rw [ordinate _ _ _ _ Tpos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale (hrest w hw)) (norm_nonneg _)

theorem sum_lower_bound (hz : z ∈ S) (C : ℂ → ℂ) (hnz : C z ≠ 0)
    (hconj : C (conj z) = conj (C z)) {B gap : ℝ} (hgap : 0 < gap) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      B + gap ≤ score c z (u / T) →
      (∀ w ∈ S, w ≠ z → w ≠ conj z → score c w (u / T) + gap ≤ score c z (u / T)) →
      1 / 2 ≤ cos ((C z).arg + (phase c T u z).im) →
      exp (B * T) ≤ ∑ w ∈ S, (C w * Complex.exp (phase c T u w)).re := by
  filter_upwards [nonuniform (c := c) (B := B) (κ := 1/2) hz C hnz hconj hgap
    (by norm_num) (fun _ => gap) (fun _ _ => hgap)] with T h u hb hr hc
  refine h u hb (fun w hw => ?_) hc
  obtain ⟨hne',hw'⟩ := Finset.mem_erase.mp hw
  obtain ⟨hne,hw''⟩ := Finset.mem_erase.mp hw'
  exact hr w hw'' hne hne'

end FieldTarget.OrbitPhase

#print axioms FieldTarget.OrbitPhase.real_signal
#print axioms FieldTarget.OrbitPhase.leading_term
#print axioms FieldTarget.OrbitPhase.weighted
#print axioms FieldTarget.OrbitPhase.nonuniform
#print axioms FieldTarget.OrbitPhase.sum_lower_bound
