import AxisGaussian
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

/-!
# A single polynomial for a finite weighted prime reading

The logarithmic support confines the primes to the positive integers
at most exp(3T). The loss in the pointwise approximation is thus
at most exp(3T), even for signed coefficients of absolute value at most one.
-/

namespace FieldTarget.AxisGaussian
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

private theorem card {T : ℝ} {P : Finset Nat.Primes}
    (hp : ∀ p ∈ P, |log p.val - T| ≤ 2*T) :
    (P.card : ℝ) ≤ exp (3*T) := by
  rw [← Nat.le_floor_iff (exp_pos _).le]
  have h : P.card ≤ (Icc 1 ⌊exp (3*T)⌋₊).card := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
    intro p hmem
    have hval : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
    have hlog := (abs_le.mp (hp p hmem)).2
    exact mem_Icc.mpr ⟨p.prop.pos, (Nat.le_floor_iff (exp_pos _).le).mpr
      ((log_le_iff_le_exp hval).mp (by linarith only [hlog]))⟩
  simpa [Nat.card_Icc] using h

theorem weighted_abs (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ T →
      ∀ (P : Finset Nat.Primes) (w : Nat.Primes → ℝ),
      (∀ p ∈ P, |log p.val - T| ≤ 2*T) → (∀ p ∈ P, |w p| ≤ 1) →
      ∃ f : Polynomial ℝ, (f.natDegree : ℝ) ≤ C*T ∧ ∀ u : ℝ, |u| ≤ T →
        |(∑ p ∈ P, w p * weight B (c*T) (log p.val - T + u)) - f.eval u| ≤ exp (-3*T) := by
  obtain ⟨C,hC,h⟩ := approx c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with T ht hT
  intro B hb hb' P w hp hw
  have ha := fun p hmem => ht B hb hb' (log (p : Nat.Primes).val - T) (hp p hmem)
  choose! f hf he using ha
  refine ⟨∑ p ∈ P, Polynomial.C (w p) * f p, ?_, ?_⟩
  · rw [← Nat.le_floor_iff (mul_nonneg hC.le hT)]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun p hmem => ?_)
    exact (Polynomial.natDegree_C_mul_le ..).trans
      ((Nat.le_floor_iff (mul_nonneg hC.le hT)).mpr (hf p hmem))
  · intro u hu
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      ← sum_sub_distrib, ← mul_sub]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _p ∈ P, exp (-6*T) := by
        refine sum_le_sum fun p hmem => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw p hmem)).trans (he p hmem u hu)
      _ = (P.card : ℝ) * exp (-6*T) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ exp (3*T) * exp (-6*T) := mul_le_mul_of_nonneg_right (card hp) (exp_pos _).le
      _ = exp (-3*T) := by rw [← exp_add]; congr 1; ring

theorem weighted (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ T →
      ∀ (P : Finset Nat.Primes) (w : Nat.Primes → ℝ),
      (∀ p ∈ P, |log p.val - T| ≤ 2*T) → (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) →
      ∃ f : Polynomial ℝ, (f.natDegree : ℝ) ≤ C*T ∧ ∀ u : ℝ, |u| ≤ T →
        |(∑ p ∈ P, w p * weight B (c*T) (log p.val - T + u)) - f.eval u| ≤ exp (-T) := by
  obtain ⟨C,hC,h⟩ := weighted_abs c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with T ht hT
  intro B hb hb' P w hp hw
  obtain ⟨p,hp',he⟩ := ht B hb hb' P w hp fun p hmem =>
    (abs_of_nonneg (hw p hmem).1).trans_le (hw p hmem).2
  exact ⟨p,hp',fun u hu => (he u hu).trans (exp_le_exp.mpr (by linarith only [hT]))⟩

end FieldTarget.AxisGaussian

#print axioms FieldTarget.AxisGaussian.weighted_abs
#print axioms FieldTarget.AxisGaussian.weighted
