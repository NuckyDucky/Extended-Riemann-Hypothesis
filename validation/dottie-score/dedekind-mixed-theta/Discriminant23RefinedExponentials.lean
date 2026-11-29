import Discriminant23ClassMellinRefinedTaylor
import Discriminant23GaussHeat

namespace FieldTarget

open Complex Finset Set

noncomputable section

set_option exponentiation.threshold 1024

def refinedExpScale : ℕ := 2 ^ 256

def refinedPanelNodeNumerator (p : ℕ) (i : Fin 24) : ℤ :=
  5 * ((2 * (p : ℤ) + 1) * gauss24RefinedDenominator + (gauss24RefinedPair i).1)

def refinedPanelNodeDenominator : ℕ := 256 * 10 ^ 80

def refinedPanelNode (p : ℕ) (i : Fin 24) : ℝ :=
  rationalFoldedNode gauss24RefinedNode 5 128 (p, i)

theorem refinedPanelNode_rational (p : ℕ) (i : Fin 24) :
    refinedPanelNode p i = (refinedPanelNodeNumerator p i : ℝ) / refinedPanelNodeDenominator := by
  unfold refinedPanelNode refinedPanelNodeNumerator refinedPanelNodeDenominator
    rationalFoldedNode gauss24RefinedNode rationalPanelIntegerNode gauss24RefinedDenominator
  push_cast
  ring

theorem refinedPanelNode_mem {p : ℕ} (hp : p < 128) (i : Fin 24) :
    refinedPanelNode p i ∈ Icc (0 : ℝ) 5 :=
  rationalFoldedNode_mem (by decide : 0 < 128) (by norm_num) gauss24RefinedNode
    gauss24Refined_node_abs_le (p, i) (by simp [rationalFoldedNodeIndices, hp])

private def refinedPhaseOffset (m : ℤ) : ℝ :=
  5 * ((gauss24RefinedDenominator : ℝ) + (m : ℝ)) / (refinedPanelNodeDenominator : ℝ)

private def refinedPhaseInput (a b m : ℤ) : GaussianInt :=
  let u := 5 * (gauss24RefinedDenominator + m)
  ⟨a * u, b * u⟩

private def refinedPhaseDenominator : ℕ := 4 * refinedPanelNodeDenominator

def refinedPhaseSeed (a b m : ℤ) : GaussianInt :=
  gaussianFixedPointExpFast (refinedPhaseInput a b m) refinedPhaseDenominator refinedExpScale 3 64

def refinedPhaseStep (a b : ℤ) : GaussianInt :=
  refinedPhaseSeed a b gauss24RefinedDenominator

def refinedPhaseStart (a b : ℤ) (i : Fin 24) : GaussianInt :=
  refinedPhaseSeed a b (gauss24RefinedPair i).1

def refinedPhase (a b : ℤ) (p : ℕ) (i : Fin 24) : GaussianInt :=
  gaussianFixedPointProducts (refinedPhaseStep a b) (refinedPhaseStart a b i) refinedExpScale p

private theorem gaussExpMultiplier_real (a b : ℤ) : (gaussExpMultiplier a b).re = (a : ℝ) / 4 := by
  norm_num [gaussExpMultiplier, Complex.div_re, Complex.mul_re]

private theorem refinedPhaseInput_eq (a b m : ℤ) :
    gaussianScaled (refinedPhaseInput a b m) refinedPhaseDenominator =
      gaussExpMultiplier a b * (refinedPhaseOffset m : ℂ) := by
  simp only [gaussianScaled, refinedPhaseInput, refinedPhaseDenominator, GaussianInt.toComplex_def',
    gaussExpMultiplier, refinedPhaseOffset]
  push_cast
  ring

private theorem refinedPhaseSeed_error {a b m : ℤ} (ha : -4 ≤ a) (ha' : a ≤ -1)
    (hb : |b| ≤ 232) (hm : |m| ≤ gauss24RefinedDenominator) :
    ‖Complex.exp (gaussExpMultiplier a b * (refinedPhaseOffset m : ℂ)) -
      gaussianScaled (refinedPhaseSeed a b m) refinedExpScale‖ ≤ 1 / 10 ^ 73 := by
  let z := gaussianScaled (refinedPhaseInput a b m) refinedPhaseDenominator
  have hz : z = gaussExpMultiplier a b * (refinedPhaseOffset m : ℂ) := refinedPhaseInput_eq a b m
  have hM : |(m : ℝ)| ≤ (gauss24RefinedDenominator : ℝ) := by exact_mod_cast hm
  have hU₀ : 0 ≤ refinedPhaseOffset m := by
    unfold refinedPhaseOffset
    exact div_nonneg (by linarith only [(abs_le.mp hM).1]) (by norm_num [refinedPanelNodeDenominator])
  have hU₁ : refinedPhaseOffset m ≤ 5 / 128 := by
    unfold refinedPhaseOffset
    apply (div_le_iff₀ (by norm_num [refinedPanelNodeDenominator])).2
    norm_num [gauss24RefinedDenominator, refinedPanelNodeDenominator] at hM ⊢
    linarith only [(abs_le.mp hM).2]
  have hA₀ : (-4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hA₁ : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
  have hB : |(b : ℝ)| ≤ 232 := by exact_mod_cast hb
  have hRe : z.re ≤ 0 := by
    rw [hz, mul_comm, Complex.re_ofReal_mul, gaussExpMultiplier_real]
    exact mul_nonpos_of_nonneg_of_nonpos hU₀ (by linarith only [hA₁])
  have hNorm : ‖gaussExpMultiplier a b‖ ≤ 59 := by
    have hA : |(a : ℝ)| ≤ 4 := abs_le.mpr ⟨hA₀, by linarith only [hA₁]⟩
    have h := norm_add_le (a : ℂ) ((b : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one] at h
    simp only [Complex.norm_intCast] at h
    rw [gaussExpMultiplier, norm_div]
    norm_num
    linarith only [h, hA, hB]
  have hShift : gaussianScaled (refinedPhaseInput a b m) (refinedPhaseDenominator * 2 ^ 3) =
      z / (2 : ℂ) ^ 3 := by
    simp only [z, gaussianScaled, div_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hSmall : ‖gaussianScaled (refinedPhaseInput a b m) (refinedPhaseDenominator * 2 ^ 3)‖ ≤ 1 / 2 := by
    rw [hShift, hz, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hU₀]
    have h := mul_le_mul hNorm hU₁ hU₀ (by norm_num)
    norm_num [norm_pow] at h ⊢
    linarith only [h]
  have h := norm_exp_sub_gaussianFixedPointExp (refinedPhaseInput a b m) (s := refinedExpScale)
    (by norm_num [refinedPhaseDenominator, refinedPanelNodeDenominator]) (by norm_num [refinedExpScale])
    3 64 hRe hSmall (by norm_num [Nat.factorial, refinedExpScale])
  rw [← gaussianFixedPointExpFast_eq] at h
  rw [← hz]
  exact h.trans (by norm_num [refinedExpScale, Nat.factorial])

private theorem refinedPhaseOffset_eq (i : Fin 24) :
    refinedPhaseOffset (gauss24RefinedPair i).1 = refinedPanelNode 0 i := by
  rw [refinedPanelNode_rational]
  simp only [refinedPhaseOffset, refinedPanelNodeNumerator, Nat.cast_zero, mul_zero, zero_add, one_mul]
  push_cast
  ring

private theorem refinedPhaseOffset_step : refinedPhaseOffset gauss24RefinedDenominator = 5 / 128 := by
  norm_num [refinedPhaseOffset, gauss24RefinedDenominator, refinedPanelNodeDenominator]

private theorem refinedNodeNumerator_abs_le (i : Fin 24) : |(gauss24RefinedPair i).1| ≤ gauss24RefinedDenominator := by
  have h := gauss24Refined_node_abs_le i
  unfold gauss24RefinedNode rationalPanelIntegerNode at h
  push_cast at h
  have hD : 0 < (gauss24RefinedDenominator : ℝ) := by norm_num [gauss24RefinedDenominator]
  rw [abs_div, abs_of_pos hD] at h
  exact_mod_cast (div_le_one hD).mp h

theorem refinedPhase_error {a b : ℤ} (ha : -4 ≤ a) (ha' : a ≤ -1) (hb : |b| ≤ 232)
    {p : ℕ} (hp : p < 128) (i : Fin 24) :
    ‖Complex.exp (gaussExpMultiplier a b * (refinedPanelNode p i : ℂ)) -
      gaussianScaled (refinedPhase a b p i) refinedExpScale‖ ≤ 1 / 10 ^ 70 := by
  let v := gaussExpMultiplier a b
  let step := Complex.exp (v * ((5 / 128 : ℝ) : ℂ))
  let start := Complex.exp (v * (refinedPanelNode 0 i : ℂ))
  have hA : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
  have hRe : v.re = (a : ℝ) / 4 := gaussExpMultiplier_real a b
  have hStartNorm : ‖start‖ ≤ 1 := by
    dsimp only [start]
    rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, hRe]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (refinedPanelNode_mem (by decide : 0 < 128) i).1
        (by linarith only [hA]))
  have hStepTight : ‖step‖ ≤ (512 / 517 : ℝ) := by
    dsimp only [step]
    rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, hRe]
    calc
      _ ≤ Real.exp (-(5 / 512 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hA])
      _ ≤ _ := by
        rw [Real.exp_neg, ← one_div, show (512 / 517 : ℝ) = 1 / (517 / 512) by norm_num]
        exact one_div_le_one_div_of_le (by norm_num)
          (by linarith only [Real.add_one_le_exp (5 / 512)])
  have hStart := refinedPhaseSeed_error ha ha' hb (refinedNodeNumerator_abs_le i)
  rw [refinedPhaseOffset_eq] at hStart
  have hStep := refinedPhaseSeed_error ha ha' hb (m := gauss24RefinedDenominator)
    (by norm_num [gauss24RefinedDenominator])
  rw [refinedPhaseOffset_step] at hStep
  have hStepNorm : ‖gaussianScaled (refinedPhaseStep a b) refinedExpScale‖ ≤ 1 := by
    have h := norm_le_norm_sub_add (gaussianScaled (refinedPhaseStep a b) refinedExpScale) step
    rw [norm_sub_rev] at h
    exact h.trans ((add_le_add hStep hStepTight).trans (by norm_num))
  have hInput : Complex.exp (v * (refinedPanelNode p i : ℂ)) = step ^ p * start := by
    have h : v * (refinedPanelNode p i : ℂ) =
        (p : ℂ) * (v * ((5 / 128 : ℝ) : ℂ)) + v * (refinedPanelNode 0 i : ℂ) := by
      simp only [refinedPanelNode, rationalFoldedNode]
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_nat_mul]
  change ‖Complex.exp (v * (refinedPanelNode p i : ℂ)) -
      gaussianScaled (refinedPhase a b p i) refinedExpScale‖ ≤ _
  rw [hInput]
  have h := norm_gaussianFixedPointProducts_error (s := refinedExpScale)
    (by norm_num [refinedExpScale]) (hStepTight.trans (by norm_num)) hStartNorm hStepNorm
    hStart hStep p
  have hP : (p : ℝ) ≤ 127 := by exact_mod_cast (show p ≤ 127 by omega)
  have hBudget := mul_le_mul_of_nonneg_right hP
    (show (0 : ℝ) ≤ 1 / 10 ^ 73 + 2 / (refinedExpScale : ℝ) by positivity)
  refine h.trans ?_
  norm_num [refinedExpScale] at hBudget ⊢
  linarith only [hBudget]

#print axioms refinedPanelNode_rational
#print axioms refinedPanelNode_mem
#print axioms refinedPhase_error

end
end FieldTarget
