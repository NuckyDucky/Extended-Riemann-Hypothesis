import WidthExcess

/-! ## One logarithm of the number of intervals, or an arbitrary allocation -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



variable {K : Type} [Field K] [NumberField K]
  {sa : ScaleParams} {q : ℕ} {s : Scale q sa} {E : ℝ} {I : Type} [Fintype I]

def Family.cut (R : Family I) {u : ℝ} (hu : 0 < u) : Family I where
  l := R.l
  w := fun i => min (R.w i) u
  pos i := lt_min (R.pos i) hu
  sep i j h := (R.sep i j h).imp
    (fun h => (add_le_add le_rfl (min_le_left _ _)).trans h)
    (fun h => (add_le_add le_rfl (min_le_left _ _)).trans h)

lemma Family.cut_length (R : Family I) {u : ℝ} (hu : 0 < u) (h : u ≤ ∑ i, R.w i) :
    u ≤ ∑ i, (R.cut hu).w i := by
  by_cases big : ∃ i, u ≤ R.w i
  · obtain ⟨i,hi⟩ := big
    have e : (R.cut hu).w i = u := min_eq_right hi
    exact e.ge.trans (Finset.single_le_sum (f := (R.cut hu).w)
      (fun j _ => ((R.cut hu).pos j).le) (Finset.mem_univ i))
  have small (i : I) : R.w i ≤ u := le_of_not_ge (fun hi => big ⟨i,hi⟩)
  exact h.trans (Finset.sum_le_sum fun i _ => (min_eq_left (small i)).ge)

def margin (d : ℕ) (E : ℝ) := E + d*E + 1 + log 8

/-- In normalized units the sum of exp(-surplus) has a fixed positive lower bound
as soon as the interval lengths add to dE. Arbitrary widths are allowed. -/
theorem Bound.negative (b : Bound K s E) (he : 0 < E) (R : Family I) (g : Gal(K/ℚ))
    (F : I → ℝ) (len : (Module.finrank ℚ K:ℝ)*E ≤ ∑ i, R.w i)
    (hot : R.Hot s (Module.finrank ℚ K) g 0 F) :
    exp (-margin (Module.finrank ℚ K) E) < ∑ i, exp (-(F i)) := by
  let D := Module.finrank ℚ K
  have hT : 0 < (D:ℝ)*E := mul_pos (by exact_mod_cast Module.finrank_pos) he
  let S := R.cut hT
  have high : S.Hot s D g E (fun i => F i-E) := by
    intro i x hx
    have mem : x ∈ Set.Icc (R.l i) (R.l i + R.w i) :=
      ⟨hx.1,hx.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
    rw [show E + (F i-E) = F i by ring]
    simpa only [zero_add] using hot i x mem
  have h := b S g _ (R.cut_length hT len) high
  unfold Family.Trim.total at h
  have m : 1 < (∑ i, exp (-(F i))) * exp (margin D E) := by
    refine lt_of_lt_of_le h ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← exp_add,show (8:ℝ) = exp (log 8) from (exp_log (by norm_num)).symm,← exp_add]
    apply exp_le_exp.mpr
    have cap : S.w i ≤ D*E := min_le_right _ _
    unfold margin
    linarith only [cap]
  rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _)]
  exact m

theorem Bound.dip (b : Bound K s E) (he : 0 < E) (R : Family I) (g : Gal(K/ℚ))
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (mass : ∑ i, p i ≤ 1)
    (len : (Module.finrank ℚ K:ℝ)*E ≤ ∑ i, R.w i)
    (dom : ∀ i, R.right i ≤ s.b/s.X) :
    ∃ i, ∃ x ∈ Set.Icc (R.l i) (R.l i + R.w i),
      s.core.weight (exp x) (primeWeight g) <
        log q / Module.finrank ℚ K + (margin (Module.finrank ℚ K) E - log (p i))/s.m := by
  by_contra! high
  let M := margin (Module.finrank ℚ K) E
  have h := b.negative he R g (fun i => M - log (p i)) len (fun i x hx =>
    ⟨(exp_le_exp.mpr hx.2).trans (dom i),by rw [zero_add];exact high i x hx⟩)
  have eq (i : I) : exp (-(M - log (p i))) = exp (-M) * p i := by
    rw [neg_sub,sub_eq_add_neg,add_comm,exp_add,exp_log (hp i)]
  simp_rw [eq] at h
  rw [← Finset.mul_sum] at h
  exact h.not_ge (mul_le_of_le_one_right (exp_pos _).le mass)

theorem Bound.uniform_dip (b : Bound K s E) (he : 0 < E) (R : Family I)
    (g : Gal(K/ℚ)) [Nonempty I]
    (len : (Module.finrank ℚ K:ℝ)*E ≤ ∑ i, R.w i)
    (dom : ∀ i, R.right i ≤ s.b/s.X) :
    ∃ i, ∃ x ∈ Set.Icc (R.l i) (R.l i + R.w i),
      s.core.weight (exp x) (primeWeight g) <
        log q / Module.finrank ℚ K + (margin (Module.finrank ℚ K) E +
          log (Fintype.card I))/s.m := by
  have hc : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have h := b.dip he R g (fun _ => (Fintype.card I:ℝ)⁻¹) (fun _ => inv_pos.mpr hc)
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']) len dom
  simpa only [log_inv,sub_neg_eq_add] using h

#print axioms Family.cut_length
#print axioms Bound.negative
#print axioms Bound.dip
#print axioms Bound.uniform_dip
end OrbArithmetic.Width.Intervals
