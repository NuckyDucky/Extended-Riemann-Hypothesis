import OddPairEstimate

/-!
# The paired integer-reference series across the imaginary axis

A single locally summable bound justifies both analytic continuation
and term-by-term differentiation, including at zero.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum OddScale Filter Topology Set
open scoped ComplexConjugate
noncomputable section

def integerSeries (s : ℂ) : ℂ := realTerm s + ∑' n, integerResidual n s

def gridConstant (a B : ℝ) :=
  B * ((1 / (2:ℝ)^(-2*a-1/2)) * Real.exp (Real.pi*B)) * (6400*(B+1)+14) * (21^a/a)^2

private theorem exponents {x : ℝ} (hx : 0 < x) (a B : ℝ) :
    firstBound (x^2/2) a B * (6400*(B+1)+14) * ((21^a/a) * x^a)^2 =
      gridConstant a B * x^(-2*a-1) := by
  have he : (x^2:ℝ)^(-2*a-1/2) * (x^a)^2 = x^(-2*a-1) := by
    rw [← Real.rpow_natCast_mul hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  unfold firstBound gridConstant
  rw [Real.div_rpow (by positivity) (by norm_num)]
  conv_rhs => rw [← he]
  ring

theorem integer_majorant {s : ℂ} {n : ℕ} (hn : 3 ≤ n)
    {a B : ℝ} (ha : 0 < a) (hl : 2*a-1/2 ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖integerResidual n s‖ ≤ gridConstant a B * ((n:ℝ)+1)^(-2*a-1) := by
  apply (grid_bound hn ha hl hb).trans
  rw [← exponents (by positivity)]
  have hB := (norm_nonneg _).trans hb
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (levelHeight_spec n).1.le
    (height_power n ha) 2)
  unfold firstBound
  positivity

theorem grid_diff (n : ℕ) : Differentiable ℂ (integerResidual n) := by
  have hp : grid n ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold endpoint; positivity)
  have h₁ : node n ≠ 0 := root_ne_zero (.inr (.inl n))
  have h₂ : conj (node n) ≠ 0 := (map_ne_zero _).mpr h₁
  exact ((differentiable_id.neg.const_cpow (.inl h₁)).add
    (differentiable_id.neg.const_cpow (.inl h₂))).sub
    ((differentiable_id.neg.const_cpow (.inl hp)).const_mul 2)

theorem grid_local {s : ℂ} (hs : -(1/2) < s.re) :
    ∃ U : Set ℂ, IsOpen U ∧ s ∈ U ∧ ∃ M : ℕ → ℝ, Summable M ∧
      ∀ n z, z ∈ U → ‖integerResidual n z‖ ≤ M n := by
  let a := (s.re+1/2)/4
  have ha : 0 < a := by unfold a; linarith
  let B := ‖s‖+1
  let U := {z : ℂ | 2*a-1/2 < z.re ∧ ‖z‖ < B}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hmem : s ∈ U := ⟨by unfold a; linarith, lt_add_one _⟩
  choose C hC using fun n => (isCompact_closedBall (0:ℂ) B).exists_bound_of_continuousOn
    (grid_diff n).continuous.continuousOn
  let M (n : ℕ) := if n < 3 then C n else gridConstant a B * ((n:ℝ)+1)^(-2*a-1)
  refine ⟨U,hU,hmem,M,?_,?_⟩
  · have h : Summable (fun n : ℕ => (n:ℝ)^(-2*a-1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h' : Summable (fun n : ℕ => gridConstant a B * ((n:ℝ)+1)^(-2*a-1)) := by
      simpa only [Function.comp_def,Nat.cast_succ] using
        (h.comp_injective Nat.succ_injective).mul_left (gridConstant a B)
    apply (summable_nat_add_iff 3).mp
    have hf (n : ℕ) : ¬ n + 3 < 3 := by omega
    simpa only [M,hf,ite_false] using
      (summable_nat_add_iff 3).mpr h'
  · intro n z hz
    dsimp only [M]
    split
    · exact hC n z (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.2.le))
    · exact integer_majorant (by omega) ha hz.1.le hz.2.le

theorem grid_summable {s : ℂ} (hs : -(1/2) < s.re) :
    Summable (fun n => integerResidual n s) := by
  obtain ⟨_,_,hm,_,hM,hle⟩ := grid_local hs
  exact .of_norm_bounded hM fun n => hle n _ hm

theorem sum_grid_diff {s : ℂ} (hs : -(1/2) < s.re) :
    AnalyticAt ℂ (fun z => ∑' n, integerResidual n z) s ∧
    HasSum (fun n => deriv (integerResidual n) s)
      (deriv (fun z => ∑' n, integerResidual n z) s) := by
  obtain ⟨U,hU,hm,M,hM,hle⟩ := grid_local hs
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hM
    (fun i => (grid_diff i).differentiableOn) hU hle).analyticOnNhd hU s hm,
    Complex.hasSum_deriv_of_summable_norm hM (fun i => (grid_diff i).differentiableOn) hU hle hm⟩

theorem integer_analytic {s : ℂ} (hs : -(1/2) < s.re) :
    AnalyticAt ℂ integerSeries s := by
  have hr : Differentiable ℂ realTerm :=
    differentiable_id.neg.const_cpow (.inl (root_ne_zero (.inl ())))
  exact (hr.analyticAt s).add (sum_grid_diff hs).1

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.integer_majorant
#print axioms SuperZeta.RelativeSeries.grid_diff
#print axioms SuperZeta.RelativeSeries.grid_local
#print axioms SuperZeta.RelativeSeries.grid_summable
#print axioms SuperZeta.RelativeSeries.sum_grid_diff
#print axioms SuperZeta.RelativeSeries.integer_analytic
