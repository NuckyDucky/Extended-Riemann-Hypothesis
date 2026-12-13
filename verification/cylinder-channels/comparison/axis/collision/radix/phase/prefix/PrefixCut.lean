import PrefixRate

/-!
# Finite root prefixes and finite ideal counts

Each n uses the positive Dottie square and both conjugate branches up
to level 4^n. The two ideal sums use norms below the same cutoff.
The half-plane nonvanishing input for the ideal majorant is AxisLayer.right,
using OpenAI math, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace FieldTarget.Prefix
open Filter Topology NumberField SuperZeta UnitSpectrum Asymptotics
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped ComplexConjugate

def coeff (K : Type) [Field K] [NumberField K] (j : ℕ) : ℂ :=
  Nat.card {I : Ideal (𝓞 K) // I.absNorm = j}

def ideals (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  ∑ j ∈ Finset.range (width n), LSeries.term (coeff K) (2*x n) j

variable (K : Type) [Field K] [NumberField K]

/-- Nonvanishing also certifies that the infinite sum has not taken
Lean's default value for a nonsummable family. -/
theorem ideal_sum {s : ℂ} (hs : 1 < s.re) : Summable (LSeries.term (coeff K) s) := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  by_contra bad
  have hzero : dedekindZeta K s = 0 := tsum_eq_zero_of_not_summable bad
  exact AxisLayer.right hf hs.le (by rw [hf.eqOn _ hs,hzero,mul_zero])

theorem doubled {n : ℕ} (hn : 8 ≤ n) : 7/4 ≤ (2*x n).re := by
  rw [Rooted.twice]
  linarith [(strip hn).1]

theorem ideal_term {n j : ℕ} (hn : 8 ≤ n) (hj : width n ≤ j) :
    ‖LSeries.term (coeff K) (2*x n) j‖ ≤ rate n * ‖LSeries.term (coeff K) (5/4) j‖ := by
  have h0 : j ≠ 0 := ne_of_gt ((by unfold width; positivity : 0 < width n).trans_le hj)
  simp only [LSeries.norm_term_eq, ite_eq_right h0]
  have e : ((5:ℂ)/4).re = 5/4 := by norm_num
  rw [e,div_eq_mul_inv ‖coeff K j‖,div_eq_mul_inv ‖coeff K j‖,
    ← Real.rpow_neg (Nat.cast_nonneg j),← Real.rpow_neg (Nat.cast_nonneg j),
    mul_left_comm (rate n)]
  exact mul_le_mul_of_nonneg_left
    (discount (by exact_mod_cast hj) (by linarith [doubled hn])) (norm_nonneg _)

theorem ideal_approx : Approx (ideals K) (fun n => dedekindZeta K (2*x n)) (dedekindZeta K 2) := by
  constructor
  · obtain ⟨f,hf,_⟩ := existsContinuation K
    have h : Tendsto (fun n => 2*x n) atTop (𝓝 2) := by
      simpa only [mul_one] using x_one.const_mul 2
    rw [← hf.meromorphicZeta_eq (by norm_num : 1 < (2:ℂ).re)]
    apply (((hf.analyticAt (by norm_num : (2:ℂ) ≠ 1)).continuousAt.tendsto).comp h).congr'
    filter_upwards [eventually_ge_atTop 8] with n hn
    exact hf.meromorphicZeta_eq (by linarith [doubled hn] : 1 < (2*x n).re)
  · apply IsBigO.of_bound (∑' j, ‖LSeries.term (coeff K) (5/4) j‖)
    filter_upwards [eventually_ge_atTop 8] with n hn
    rw [Real.norm_of_nonneg (rate_pos n).le]
    exact tail (ideal_sum K (by linarith [doubled hn] : 1 < (2*x n).re))
      (ideal_sum K (by norm_num : 1 < ((5:ℂ)/4).re)).norm (fun _ => norm_nonneg _)
      (fun _ hj => ideal_term K hn hj)

abbrev Index := Unit ⊕ (ℕ ⊕ ℕ)
def power (n : ℕ) (i : Index) := (squaredRoot i)^(-x n)
def left (n j : ℕ) := power n (.inr (.inl j))
def right (n j : ℕ) := power n (.inr (.inr j))

def roots (n : ℕ) :=
  power n (.inl ()) + ((∑ j ∈ Finset.range (width n), left n j) +
    ∑ j ∈ Finset.range (width n), right n j) - Reference.entireCorrection 1 (x n)

def weight (j : ℕ) := ‖RootBounds.u (levelHeight j)^2‖^(-(5/8:ℝ))

theorem weights : Summable weight :=
  RootBounds.norm_series (fun n => (levelHeight_spec n).2) (by norm_num : (1:ℝ)/2 < 5/8)

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := Real.rpow_nonneg (norm_nonneg _) _

theorem root_term {n j : ℕ} (hn : 8 ≤ n) (hj : width n ≤ j) :
    ‖left n j‖ ≤ rate n * weight j ∧ ‖right n j‖ ≤ rate n * weight j := by
  let u := RootBounds.u (levelHeight j)
  have hx : (j.succ : ℝ) ≤ u.re :=
    RootBounds.x_lower (Nat.succ_pos j) (by simpa using (levelHeight_spec j).2)
  have hw : (width n : ℝ) ≤ ‖u‖ :=
    le_trans (by exact_mod_cast hj.trans (Nat.le_succ _)) (hx.trans (Complex.re_le_norm _))
  have h : ‖u^2‖ ^ (-point n) ≤ rate n * weight j := by
    change ‖u^2‖ ^ (-point n) ≤ rate n * (‖u^2‖ ^ (-(5/8:ℝ)))
    rw [norm_pow,← Real.rpow_two,← Real.rpow_mul (norm_nonneg u),
      ← Real.rpow_mul (norm_nonneg u),mul_neg,mul_neg]
    apply discount hw
    have hp : 7/8 ≤ point n := (strip hn).1
    linarith
  change ‖(u^2)^(-x n)‖ ≤ _ ∧ ‖(conj (u^2))^(-x n)‖ ≤ _
  rw [x,← Complex.ofReal_neg,Complex.norm_cpow_real,Complex.norm_cpow_real,Complex.norm_conj]
  exact ⟨h,h⟩

theorem root_sum {n : ℕ} (hn : 8 ≤ n) :
    Summable (left n) ∧ Summable (right n) ∧
    Series.raw (x n) =
      power n (.inl ()) + ((∑' j, left n j) + ∑' j, right n j) -
      Reference.entireCorrection 1 (x n) := by
  have hs : Summable (power n) :=
    (root_hasSum (by linarith [(strip hn).1] : 1/2 < (x n).re) (strip hn).2).summable
  have hp := hs.comp_injective (@Sum.inr_injective Unit (ℕ ⊕ ℕ))
  have hl : Summable (left n) := hp.comp_injective (@Sum.inl_injective ℕ ℕ)
  have hr : Summable (right n) := hp.comp_injective (@Sum.inr_injective ℕ ℕ)
  refine ⟨hl,hr,?_⟩
  change (∑' i, power n i) - _ = _
  rw [Summable.tsum_sum (f := power n) (hasSum_fintype _).summable hp,tsum_fintype,Fintype.sum_unique]
  rw [Summable.tsum_sum (f := fun u : ℕ ⊕ ℕ => power n (.inr u)) hl hr]
  rfl

theorem root_bound {n : ℕ} (hn : 8 ≤ n) :
    ‖roots n - Series.raw (x n)‖ ≤ (2 * ∑' j, weight j) * rate n := by
  obtain ⟨hl,hr,hs⟩ := root_sum hn
  have L := tail hl weights weight_nonneg (fun _ hj => (root_term hn hj).1)
  have R := tail hr weights weight_nonneg (fun _ hj => (root_term hn hj).2)
  rw [roots,hs,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

theorem root_approx : Approx roots (fun n => Series.raw (x n))
    (continuation 1 - Reference.entireCorrection 1 1) := by
  constructor
  · have hc := (continuation_analytic (by norm_num : (2:ℂ)*1 ≠ 1)).continuousAt
    have he := (Reference.entireCorrection_differentiable (by norm_num : (0:ℝ) ≤ 1) (1:ℂ)).continuousAt
    apply ((hc.sub he).tendsto.comp x_one).congr'
    filter_upwards [eventually_ge_atTop 8] with n hn
    exact congrArg (fun v => v - Reference.entireCorrection 1 (x n))
      (root_hasSum (by linarith [(strip hn).1] : 1/2 < (x n).re) (strip hn).2).tsum_eq.symm
  · apply IsBigO.of_bound (2 * ∑' j, weight j)
    filter_upwards [eventually_ge_atTop 8] with n hn
    rw [Real.norm_of_nonneg (rate_pos n).le]
    exact root_bound hn

end FieldTarget.Prefix
end

#print axioms FieldTarget.Prefix.ideal_sum
#print axioms FieldTarget.Prefix.doubled
#print axioms FieldTarget.Prefix.ideal_term
#print axioms FieldTarget.Prefix.ideal_approx
#print axioms FieldTarget.Prefix.weights
#print axioms FieldTarget.Prefix.weight_nonneg
#print axioms FieldTarget.Prefix.root_term
#print axioms FieldTarget.Prefix.root_sum
#print axioms FieldTarget.Prefix.root_bound
#print axioms FieldTarget.Prefix.root_approx
