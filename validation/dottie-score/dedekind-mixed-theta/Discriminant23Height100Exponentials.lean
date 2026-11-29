import Chebyshev96ExactPanel
import RationalFoldedSplitCoefficients
import Discriminant23GaussHeat

namespace FieldTarget

open Complex Set

noncomputable section

set_option exponentiation.threshold 1024

def height100ExpScale : ℕ := 2 ^ 320

def discriminant23Height100Center : ℂ := ⟨3 / 4, 100⟩

def height100NodeNumerator (p : ℕ) (i : Fin 96) : ℤ :=
  rationalFoldedIntegerNodeNumerator chebyshev96NodeDenominator 5 p (chebyshev96Row i).1

def height100NodeDenominator : ℕ := 131072

def height100Node (p : ℕ) (i : Fin 96) : ℝ :=
  rationalFoldedNode chebyshev96Node 5 64 (p, i)

theorem height100Node_rational (p : ℕ) (i : Fin 96) :
    height100Node p i = (height100NodeNumerator p i : ℝ) / height100NodeDenominator := by
  exact rationalFoldedNode_eq_integerFraction (by decide : 0 < chebyshev96NodeDenominator)
    (by decide : 0 < 64) (5 : ℚ) chebyshev96Row (p, i)

theorem height100Node_mem {p : ℕ} (hp : p < 64) (i : Fin 96) :
    height100Node p i ∈ Icc (0 : ℝ) 5 :=
  rationalFoldedNode_mem (by decide : 0 < 64) (by norm_num) chebyshev96Node
    chebyshev96_node_abs_le (p, i) (by simp [rationalFoldedNodeIndices, hp])

theorem height100_node_numerator_abs_le (i : Fin 96) :
    |(chebyshev96Row i).1| ≤ (chebyshev96NodeDenominator : ℤ) := by
  have h := chebyshev96_node_abs_le i
  have hD : 0 < (chebyshev96NodeDenominator : ℝ) := by norm_num [chebyshev96NodeDenominator]
  simp only [chebyshev96Node, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_of_pos hD] at h
  exact_mod_cast (div_le_one hD).1 h

private def phaseOffset (x : ℤ) : ℝ :=
  5 * ((chebyshev96NodeDenominator : ℝ) + (x : ℝ)) / (height100NodeDenominator : ℝ)

private def phaseInput (a b x : ℤ) : GaussianInt :=
  let n := 5 * ((chebyshev96NodeDenominator : ℤ) + x)
  ⟨a * n, b * n⟩

private def phaseDenominator : ℕ := 4 * height100NodeDenominator

def height100PhaseSeed (a b x : ℤ) : GaussianInt :=
  gaussianFixedPointExpFast (phaseInput a b x) phaseDenominator height100ExpScale 4 80

def height100PhaseStep (a b : ℤ) : GaussianInt :=
  height100PhaseSeed a b (chebyshev96NodeDenominator : ℤ)

def height100PhaseStart (a b : ℤ) (i : Fin 96) : GaussianInt :=
  height100PhaseSeed a b (chebyshev96Row i).1

def height100Phase (a b : ℤ) (p : ℕ) (i : Fin 96) : GaussianInt :=
  gaussianFixedPointProducts (height100PhaseStep a b) (height100PhaseStart a b i) height100ExpScale p

private theorem multiplier_real (a b : ℤ) : (gaussExpMultiplier a b).re = (a : ℝ) / 4 := by
  norm_num [gaussExpMultiplier, Complex.div_re, Complex.mul_re]

private theorem phaseInput_eq (a b x : ℤ) :
    gaussianScaled (phaseInput a b x) phaseDenominator =
      gaussExpMultiplier a b * (phaseOffset x : ℂ) := by
  simp only [gaussianScaled, phaseInput, phaseDenominator, GaussianInt.toComplex_def',
    gaussExpMultiplier, phaseOffset]
  push_cast
  ring

private theorem phaseSeed_error {a b x : ℤ} (ha₀ : -4 ≤ a) (ha₁ : a ≤ -1)
    (hb : |b| ≤ 400) (hx : |x| ≤ (chebyshev96NodeDenominator : ℤ)) :
    ‖Complex.exp (gaussExpMultiplier a b * (phaseOffset x : ℂ)) -
      gaussianScaled (height100PhaseSeed a b x) height100ExpScale‖ ≤ 1 / 10 ^ 91 := by
  let z := gaussianScaled (phaseInput a b x) phaseDenominator
  have hz : z = gaussExpMultiplier a b * (phaseOffset x : ℂ) := phaseInput_eq a b x
  have hX : |(x : ℝ)| ≤ (chebyshev96NodeDenominator : ℝ) := by exact_mod_cast hx
  have hU₀ : 0 ≤ phaseOffset x := by
    unfold phaseOffset
    exact div_nonneg (by linarith only [(abs_le.mp hX).1]) (by norm_num [height100NodeDenominator])
  have hU₁ : phaseOffset x ≤ 5 / 64 := by
    unfold phaseOffset
    apply (div_le_iff₀ (by norm_num [height100NodeDenominator])).2
    norm_num [chebyshev96NodeDenominator, height100NodeDenominator] at hX ⊢
    linarith only [(abs_le.mp hX).2]
  have hA₀ : (-4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha₀
  have hA₁ : (a : ℝ) ≤ -1 := by exact_mod_cast ha₁
  have hB : |(b : ℝ)| ≤ 400 := by exact_mod_cast hb
  have hRe : z.re ≤ 0 := by
    rw [hz, mul_comm, Complex.re_ofReal_mul, multiplier_real]
    exact mul_nonpos_of_nonneg_of_nonpos hU₀ (by linarith only [hA₁])
  have hNorm : ‖gaussExpMultiplier a b‖ ≤ 101 := by
    have hA : |(a : ℝ)| ≤ 4 := abs_le.mpr ⟨hA₀, by linarith only [hA₁]⟩
    have h := norm_add_le (a : ℂ) ((b : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one] at h
    simp only [Complex.norm_intCast] at h
    rw [gaussExpMultiplier, norm_div]
    norm_num
    linarith only [h, hA, hB]
  have hShift : gaussianScaled (phaseInput a b x) (phaseDenominator * 2 ^ 4) =
      z / (2 : ℂ) ^ 4 := by
    simp only [z, gaussianScaled, div_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hSmall : ‖gaussianScaled (phaseInput a b x) (phaseDenominator * 2 ^ 4)‖ ≤ 1 / 2 := by
    rw [hShift, hz, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hU₀]
    have h := mul_le_mul hNorm hU₁ hU₀ (by norm_num)
    norm_num [norm_pow] at h ⊢
    linarith only [h]
  have h := norm_exp_sub_gaussianFixedPointExp (phaseInput a b x) (s := height100ExpScale)
    (by norm_num [phaseDenominator, height100NodeDenominator]) (by norm_num [height100ExpScale])
    4 80 hRe hSmall (by norm_num [Nat.factorial, height100ExpScale])
  rw [← gaussianFixedPointExpFast_eq] at h
  rw [← hz]
  exact h.trans (by norm_num [height100ExpScale, Nat.factorial])

private theorem phaseOffset_node (i : Fin 96) : phaseOffset (chebyshev96Row i).1 = height100Node 0 i := by
  rw [height100Node_rational]
  simp only [phaseOffset, height100NodeNumerator, rationalFoldedIntegerNodeNumerator,
    Rat.num_ofNat, Nat.cast_zero, mul_zero, zero_add, one_mul]
  push_cast
  ring

private theorem phaseOffset_step : phaseOffset (chebyshev96NodeDenominator : ℤ) = 5 / 64 := by
  norm_num [phaseOffset, chebyshev96NodeDenominator, height100NodeDenominator]

theorem height100Phase_error {a b : ℤ} (ha₀ : -4 ≤ a) (ha₁ : a ≤ -1) (hb : |b| ≤ 400)
    {p : ℕ} (hp : p < 64) (i : Fin 96) :
    ‖Complex.exp (gaussExpMultiplier a b * (height100Node p i : ℂ)) -
      gaussianScaled (height100Phase a b p i) height100ExpScale‖ ≤ 1 / 10 ^ 89 := by
  let v := gaussExpMultiplier a b
  let step := Complex.exp (v * ((5 / 64 : ℝ) : ℂ))
  let start := Complex.exp (v * (height100Node 0 i : ℂ))
  have hA : (a : ℝ) ≤ -1 := by exact_mod_cast ha₁
  have hRe : v.re = (a : ℝ) / 4 := multiplier_real a b
  have hStartNorm : ‖start‖ ≤ 1 := by
    dsimp only [start]
    rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, hRe]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (height100Node_mem (by decide : 0 < 64) i).1
        (by linarith only [hA]))
  have hStepTight : ‖step‖ ≤ (256 / 261 : ℝ) := by
    dsimp only [step]
    rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul, hRe]
    calc
      _ ≤ Real.exp (-(5 / 256 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hA])
      _ ≤ _ := by
        rw [Real.exp_neg, ← one_div, show (256 / 261 : ℝ) = 1 / (261 / 256) by norm_num]
        exact one_div_le_one_div_of_le (by norm_num)
          (by linarith only [Real.add_one_le_exp (5 / 256)])
  have hStart := phaseSeed_error ha₀ ha₁ hb (height100_node_numerator_abs_le i)
  rw [phaseOffset_node] at hStart
  have hStep := phaseSeed_error ha₀ ha₁ hb (x := (chebyshev96NodeDenominator : ℤ))
    (by norm_num [chebyshev96NodeDenominator])
  rw [phaseOffset_step] at hStep
  have hStepNorm : ‖gaussianScaled (height100PhaseStep a b) height100ExpScale‖ ≤ 1 := by
    have h := norm_le_norm_sub_add (gaussianScaled (height100PhaseStep a b) height100ExpScale) step
    rw [norm_sub_rev] at h
    exact h.trans ((add_le_add hStep hStepTight).trans (by norm_num))
  have hInput : Complex.exp (v * (height100Node p i : ℂ)) = step ^ p * start := by
    have h : v * (height100Node p i : ℂ) =
        (p : ℂ) * (v * ((5 / 64 : ℝ) : ℂ)) + v * (height100Node 0 i : ℂ) := by
      simp only [height100Node, rationalFoldedNode]
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_nat_mul]
  change ‖Complex.exp (v * (height100Node p i : ℂ)) -
      gaussianScaled (height100Phase a b p i) height100ExpScale‖ ≤ _
  rw [hInput]
  have h := norm_gaussianFixedPointProducts_error (s := height100ExpScale)
    (by norm_num [height100ExpScale]) (hStepTight.trans (by norm_num)) hStartNorm hStepNorm
    hStart hStep p
  have hP : (p : ℝ) ≤ 63 := by exact_mod_cast (show p ≤ 63 by omega)
  have hBudget := mul_le_mul_of_nonneg_right hP
    (show (0 : ℝ) ≤ 1 / 10 ^ 91 + 2 / (height100ExpScale : ℝ) by positivity)
  refine h.trans ?_
  norm_num [height100ExpScale] at hBudget ⊢
  linarith only [hBudget]

theorem height100_plus_phase_error {p : ℕ} (hp : p < 64) (i : Fin 96) :
    ‖Complex.exp ((discriminant23Height100Center - 1) * (height100Node p i : ℂ)) -
      gaussianScaled (height100Phase (-1) 400 p i) height100ExpScale‖ ≤ 1 / 10 ^ 89 := by
  have h : gaussExpMultiplier (-1) 400 = discriminant23Height100Center - 1 := by
    apply Complex.ext <;>
      norm_num [gaussExpMultiplier, discriminant23Height100Center, Complex.div_re,
        Complex.div_im, Complex.mul_re, Complex.mul_im]
  rw [← h]
  exact height100Phase_error (by norm_num) (by norm_num) (by norm_num) hp i

theorem height100_minus_phase_error {p : ℕ} (hp : p < 64) (i : Fin 96) :
    ‖Complex.exp (-discriminant23Height100Center * (height100Node p i : ℂ)) -
      gaussianScaled (height100Phase (-3) (-400) p i) height100ExpScale‖ ≤ 1 / 10 ^ 89 := by
  have h : gaussExpMultiplier (-3) (-400) = -discriminant23Height100Center := by
    apply Complex.ext <;>
      norm_num [gaussExpMultiplier, discriminant23Height100Center, Complex.div_re,
        Complex.div_im, Complex.mul_re, Complex.mul_im]
  rw [← h]
  exact height100Phase_error (by norm_num) (by norm_num) (by norm_num) hp i

#print axioms height100Node_rational
#print axioms height100Phase_error
#print axioms height100_plus_phase_error
#print axioms height100_minus_phase_error

end
end FieldTarget
