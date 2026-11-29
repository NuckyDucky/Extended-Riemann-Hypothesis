import RationalFoldedMellinTaylor
import RationalPanelIntegerWitness
import GaussianFixedPointExponential

namespace FieldTarget

open Complex Finset Set

noncomputable section

def rationalFoldedIntegerNodeNumerator (D : ℕ) (L : ℚ) (p : ℕ) (x : ℤ) : ℤ :=
  L.num * ((2 * (p : ℤ) + 1) * (D : ℤ) + x)

def rationalFoldedIntegerNodeDenominator (D : ℕ) (L : ℚ) (P : ℕ) : ℕ :=
  2 * P * D * L.den

theorem rationalFoldedNode_eq_integerFraction {m D P : ℕ} (hD : 0 < D) (hP : 0 < P)
    (L : ℚ) (row : Fin m → ℤ × ℤ) (p : ℕ × Fin m) :
    rationalFoldedNode (rationalPanelIntegerNode (D : ℤ) row) (L : ℝ) P p =
      (rationalFoldedIntegerNodeNumerator D L p.1 (row p.2).1 : ℝ) /
        rationalFoldedIntegerNodeDenominator D L P := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hL' : (L.den : ℝ) ≠ 0 := by exact_mod_cast L.den_nz
  have hL : (L : ℝ) = (L.num : ℝ) / (L.den : ℝ) := Rat.cast_def L
  simp only [rationalFoldedNode, rationalPanelIntegerNode, rationalFoldedIntegerNodeNumerator,
    rationalFoldedIntegerNodeDenominator, hL, Rat.cast_div, Rat.cast_intCast, Int.cast_natCast,
    Int.cast_mul, Int.cast_add, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  push_cast
  field_simp

structure FoldedIntegerSample where
  density : GaussianInt
  plusPhase : GaussianInt
  minusPhase : GaussianInt
  deriving Inhabited

def rationalFoldedIntegerCoefficientDenominator (D : ℕ) (L : ℚ) (P A S k : ℕ) : ℕ :=
  let d := rationalFoldedIntegerNodeDenominator D L P
  (2 * d) * (d ^ k * k.factorial) * A * S

def rationalFoldedIntegerTerm {m : ℕ} (D : ℕ) (L : ℚ) (row : Fin m → ℤ × ℤ)
    (p : ℕ × Fin m) (k : ℕ) (sample : FoldedIntegerSample) : GaussianInt :=
  let n := rationalFoldedIntegerNodeNumerator D L p.1 (row p.2).1
  let weightMoment := L.num * (row p.2).2 * n ^ k
  (weightMoment : GaussianInt) * sample.density *
    (sample.plusPhase + (((-1 : ℤ) ^ k : ℤ) : GaussianInt) * sample.minusPhase)

def rationalFoldedIntegerCoefficientNumerator {m : ℕ} (D : ℕ) (L : ℚ) (P : ℕ)
    (row : Fin m → ℤ × ℤ) (samples : ℕ × Fin m → FoldedIntegerSample) (k : ℕ) : GaussianInt :=
  ∑ p ∈ rationalFoldedNodeIndices m P, rationalFoldedIntegerTerm D L row p k (samples p)

private theorem rationalFoldedIntegerTerm_scaled {m D P A S : ℕ}
    (hD : 0 < D) (hP : 0 < P) (hA : 0 < A) (hS : 0 < S)
    (L : ℚ) (row : Fin m → ℤ × ℤ) (p : ℕ × Fin m) (k : ℕ)
    (q : FoldedIntegerSample) :
    let u := rationalFoldedNode (rationalPanelIntegerNode (D : ℤ) row) (L : ℝ) P p
    gaussianScaled (rationalFoldedIntegerTerm D L row p k q)
        (rationalFoldedIntegerCoefficientDenominator D L P A S k) =
      (((rationalPanelIntegerWeight (D : ℤ) row p.2 : ℝ) * ((L : ℝ) / (4 * (P : ℝ)))) : ℝ) *
        gaussianScaled q.density A * ((u : ℂ) ^ k / (k.factorial : ℂ)) *
        (gaussianScaled q.plusPhase S + (-1 : ℂ) ^ k * gaussianScaled q.minusPhase S) := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hL' : (L.den : ℂ) ≠ 0 := by exact_mod_cast L.den_nz
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hL : (L : ℝ) = (L.num : ℝ) / (L.den : ℝ) := Rat.cast_def L
  dsimp only
  rw [rationalFoldedNode_eq_integerFraction hD hP, hL]
  simp only [gaussianScaled, rationalFoldedIntegerTerm, rationalFoldedIntegerCoefficientDenominator,
    rationalFoldedIntegerNodeDenominator, rationalPanelIntegerWeight, GaussianInt.toComplex_mul,
    GaussianInt.toComplex_add, map_intCast, map_pow, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_intCast, Complex.ofReal_natCast, Complex.ofReal_ofNat, Int.cast_mul,
    Int.cast_pow, Rat.cast_div, Rat.cast_intCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, div_pow]
  push_cast
  field_simp
  ring

private theorem rationalFolded_moment_le_exp {u L : ℝ} (hu : 0 ≤ u) (hL : u ≤ L) (k : ℕ) :
    ‖(u : ℂ) ^ k / (k.factorial : ℂ)‖ ≤ Real.exp L := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, Complex.norm_natCast]
  calc
    _ ≤ ∑ j ∈ range (k + 1), u ^ j / (j.factorial : ℝ) := by
      apply Finset.single_le_sum _ (mem_range.mpr (Nat.lt_succ_self k))
      intro j _
      positivity
    _ ≤ Real.exp u := Real.sum_le_exp_of_nonneg hu (k + 1)
    _ ≤ Real.exp L := Real.exp_le_exp.mpr hL

private theorem norm_foldedProduct_sub_le {f f' z z' : ℂ} {M ε δ : ℝ}
    (hf : ‖f‖ ≤ M) (hz : ‖z‖ ≤ 2) (hfE : ‖f - f'‖ ≤ ε) (hzE : ‖z - z'‖ ≤ δ) :
    ‖f * z - f' * z'‖ ≤ 2 * ε + (M + ε) * δ := by
  have hf' : ‖f'‖ ≤ M + ε := by
    have h := norm_le_norm_sub_add f' f
    rw [norm_sub_rev] at h
    linarith only [h, hfE, hf]
  rw [show f * z - f' * z' = (f - f') * z + f' * (z - z') by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul hfE hz (norm_nonneg _) ((norm_nonneg _).trans hfE)
  · rw [norm_mul]
    exact mul_le_mul hf' hzE (norm_nonneg _) ((norm_nonneg _).trans hf')

/-- With exact rational moments, only the density and the two phase samples
contribute to the integer coefficient error. -/
theorem rationalFoldedMellinTaylorCoeff_integer_error {m D P A S : ℕ}
    (hD : 0 < D) (hP : 0 < P) (hA : 0 < A) (hS : 0 < S)
    (L : ℚ) (hL : 0 ≤ (L : ℝ)) (row : Fin m → ℤ × ℤ)
    (hNodes : ∀ i, |(row i).1| ≤ (D : ℤ))
    {W : ℝ} (hWeights : (∑ i, |(rationalPanelIntegerWeight (D : ℤ) row i : ℝ)|) ≤ W)
    (density : ℝ → ℂ) {M : ℝ} (hDensity : ∀ u ∈ Icc (0 : ℝ) (L : ℝ), ‖density u‖ ≤ M)
    {c : ℂ} (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1)
    (samples : ℕ × Fin m → FoldedIntegerSample)
    {ε εPlus εMinus : ℝ} (hε : 0 ≤ ε) (hPlus : 0 ≤ εPlus) (hMinus : 0 ≤ εMinus)
    (hSamples : ∀ p ∈ rationalFoldedNodeIndices m P,
      let u := rationalFoldedNode (rationalPanelIntegerNode (D : ℤ) row) (L : ℝ) P p
      ‖density u - gaussianScaled (samples p).density A‖ ≤ ε ∧
      ‖Complex.exp ((c - 1) * (u : ℂ)) - gaussianScaled (samples p).plusPhase S‖ ≤ εPlus ∧
      ‖Complex.exp (-c * (u : ℂ)) - gaussianScaled (samples p).minusPhase S‖ ≤ εMinus)
    (k : ℕ) :
    ‖rationalFoldedMellinTaylorCoeff (rationalPanelIntegerNode (D : ℤ) row)
        (rationalPanelIntegerWeight (D : ℤ) row) density (L : ℝ) P c k -
      gaussianScaled (rationalFoldedIntegerCoefficientNumerator D L P row samples k)
        (rationalFoldedIntegerCoefficientDenominator D L P A S k)‖ ≤
      ((L : ℝ) * W / 4) * Real.exp (L : ℝ) * (2 * ε + (M + ε) * (εPlus + εMinus)) := by
  let nodes := rationalPanelIntegerNode (D : ℤ) row
  let weights := rationalPanelIntegerWeight (D : ℤ) row
  let indices := rationalFoldedNodeIndices m P
  let d := rationalFoldedIntegerCoefficientDenominator D L P A S k
  let term (p : ℕ × Fin m) := rationalFoldedIntegerTerm D L row p k (samples p)
  let weight (p : ℕ × Fin m) : ℝ := (weights p.2 : ℝ) * ((L : ℝ) / (4 * (P : ℝ)))
  let budget := Real.exp (L : ℝ) * (2 * ε + (M + ε) * (εPlus + εMinus))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hDensity 0 ⟨le_rfl, hL⟩)
  have hBudget : 0 ≤ budget := by dsimp only [budget]; positivity
  have hD' : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have hNode' (i : Fin m) : |(nodes i : ℝ)| ≤ 1 :=
    rationalPanel_integer_node_bound hD' (hNodes i)
  have hGrid : gaussianScaled (rationalFoldedIntegerCoefficientNumerator D L P row samples k) d =
      ∑ p ∈ indices, gaussianScaled (term p) d := by
    simp only [gaussianScaled, rationalFoldedIntegerCoefficientNumerator, map_sum, sum_div,
      indices, term]
  rw [rationalFoldedMellinTaylorCoeff_eq_sum, hGrid, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ p ∈ indices, |weight p| * budget) (Finset.sum_le_sum ?_) ?_)
  · intro p hp
    let u := rationalFoldedNode nodes (L : ℝ) P p
    let t := (u : ℂ) ^ k / (k.factorial : ℂ)
    let zPlus := Complex.exp ((c - 1) * (u : ℂ))
    let zMinus := Complex.exp (-c * (u : ℂ))
    let zPlus' := gaussianScaled (samples p).plusPhase S
    let zMinus' := gaussianScaled (samples p).minusPhase S
    let z := zPlus + (-1 : ℂ) ^ k * zMinus
    let z' := zPlus' + (-1 : ℂ) ^ k * zMinus'
    let a := gaussianScaled (samples p).density A
    obtain ⟨hu, hu'⟩ := rationalFoldedNode_mem hP hL nodes hNode' p hp
    obtain ⟨hA₀, hP₀, hM₀⟩ := hSamples p hp
    have hNorm (v : ℂ) (hv : v.re ≤ 0) : ‖Complex.exp (v * (u : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu hv)
    have hPos : ‖zPlus‖ ≤ 1 := by
      apply hNorm (c - 1)
      simp only [Complex.sub_re, Complex.one_re]
      linarith only [hhi]
    have hNeg : ‖zMinus‖ ≤ 1 := hNorm (-c) (by simpa only [Complex.neg_re, neg_nonpos] using hlo)
    have hSign : ‖(-1 : ℂ) ^ k‖ = 1 := by simp
    have hz : ‖z‖ ≤ 2 := by
      dsimp only [z]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hSign, one_mul]
      linarith only [hPos, hNeg]
    have hzE : ‖z - z'‖ ≤ εPlus + εMinus := by
      rw [show z - z' = (zPlus - zPlus') + (-1 : ℂ) ^ k * (zMinus - zMinus') by
        dsimp only [z, z']; ring]
      refine (norm_add_le _ _).trans (add_le_add hP₀ ?_)
      simpa only [norm_mul, hSign, one_mul] using hM₀
    have hError := norm_foldedProduct_sub_le (hDensity u ⟨hu, hu'⟩) hz hA₀ hzE
    have ht := rationalFolded_moment_le_exp hu hu' k
    rw [show gaussianScaled (term p) d = (weight p : ℂ) * a * t * z' from
      rationalFoldedIntegerTerm_scaled hD hP hA hS L row p k (samples p)]
    change ‖(weight p : ℂ) * density u * t * z - (weight p : ℂ) * a * t * z'‖ ≤ _
    rw [show (weight p : ℂ) * density u * t * z - (weight p : ℂ) * a * t * z' =
      (weight p : ℂ) * (t * (density u * z - a * z')) by ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ht hError (norm_nonneg _) (Real.exp_nonneg _))
      (abs_nonneg _)
  · rw [← Finset.sum_mul]
    have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
    have hw : 0 ≤ (L : ℝ) / (4 * (P : ℝ)) := div_nonneg hL (by positivity)
    have hScale : (P : ℝ) * ((L : ℝ) / (4 * (P : ℝ))) = (L : ℝ) / 4 := by
      field_simp
    have hMass : (∑ p ∈ indices, |weight p|) ≤ (L : ℝ) * W / 4 := by
      simp only [indices, rationalFoldedNodeIndices, Finset.sum_product, weight, abs_mul,
        abs_of_nonneg hw, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        _ = (∑ i, |(weights i : ℝ)|) * ((L : ℝ) / 4) := by rw [← hScale]; ring
        _ ≤ W * ((L : ℝ) / 4) := mul_le_mul_of_nonneg_right hWeights (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ((L : ℝ) * W / 4) * budget := mul_le_mul_of_nonneg_right hMass hBudget
      _ = _ := by dsimp only [budget]; ring

theorem norm_sum_gaussianFloorDiv_error {ι : Type*} [Fintype ι] {d S : ℕ} (hd : 0 < d)
    (hS : 0 < S) (a : ι → GaussianInt) :
    ‖gaussianScaled (∑ i, a i) d -
      gaussianScaled (∑ i, gaussianFloorDiv ((S : GaussianInt) * a i) d) S‖ ≤
      (Fintype.card ι : ℝ) * (2 / (S : ℝ)) := by
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [gaussianScaled, map_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ _i : ι, 2 / (S : ℝ)) (Finset.sum_le_sum ?_) ?_)
  · intro i _
    have h := norm_gaussianFloorDiv_error ((S : GaussianInt) * a i) hd hS
    simpa only [gaussianScaled, GaussianInt.toComplex_mul, map_natCast, Nat.cast_mul,
      mul_div_mul_left _ _ hS'] using h
  · simp

#print axioms rationalFoldedNode_eq_integerFraction
#print axioms rationalFoldedMellinTaylorCoeff_integer_error
#print axioms norm_sum_gaussianFloorDiv_error

end
end FieldTarget
