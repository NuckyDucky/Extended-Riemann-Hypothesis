import RationalFoldedIntegerCoefficients

namespace FieldTarget

open Finset Set

noncomputable section

def rationalFoldedSplitCoefficientDenominator (D B : ℕ) (L : ℚ) (P A S k : ℕ) : ℕ :=
  let d := rationalFoldedIntegerNodeDenominator D L P
  (4 * P * B * L.den) * (d ^ k * k.factorial) * A * S

private def liftedRow {m : ℕ} (D B : ℕ) (row : Fin m → ℤ × ℤ) (i : Fin m) : ℤ × ℤ :=
  ((B : ℤ) * (row i).1, (D : ℤ) * (row i).2)

theorem rationalFoldedSplitCoefficientDenominator_pos {D B P A S : ℕ}
    (hD : 0 < D) (hB : 0 < B) (hP : 0 < P) (hA : 0 < A) (hS : 0 < S)
    (L : ℚ) (k : ℕ) : 0 < rationalFoldedSplitCoefficientDenominator D B L P A S k := by
  have hL := L.den_pos
  unfold rationalFoldedSplitCoefficientDenominator rationalFoldedIntegerNodeDenominator
  positivity

private theorem lifted_node {m D B : ℕ} (hD : 0 < D) (hB : 0 < B) (row : Fin m → ℤ × ℤ) :
    rationalPanelIntegerNode ((D * B : ℕ) : ℤ) (liftedRow D B row) =
      rationalPanelIntegerNode (D : ℤ) row := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  funext i
  simp only [rationalPanelIntegerNode, liftedRow, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

private theorem lifted_weight {m D B : ℕ} (hD : 0 < D) (hB : 0 < B) (row : Fin m → ℤ × ℤ) :
    rationalPanelIntegerWeight ((D * B : ℕ) : ℤ) (liftedRow D B row) =
      rationalPanelIntegerWeight (B : ℤ) row := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  funext i
  simp only [rationalPanelIntegerWeight, liftedRow, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

private theorem lifted_numerator {m : ℕ} (D B P : ℕ) (L : ℚ) (row : Fin m → ℤ × ℤ)
    (samples : ℕ × Fin m → FoldedIntegerSample) (k : ℕ) :
    ((rationalFoldedIntegerCoefficientNumerator (D * B) L P (liftedRow D B row) samples k :
      GaussianInt) : ℂ) =
      ((D * B ^ k : ℕ) : ℂ) * (rationalFoldedIntegerCoefficientNumerator D L P row samples k : ℂ) := by
  simp only [rationalFoldedIntegerCoefficientNumerator, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hNode : rationalFoldedIntegerNodeNumerator (D * B) L p.1 (liftedRow D B row p.2).1 =
      (B : ℤ) * rationalFoldedIntegerNodeNumerator D L p.1 (row p.2).1 := by
    simp only [rationalFoldedIntegerNodeNumerator, liftedRow, Nat.cast_mul]
    ring
  simp only [rationalFoldedIntegerTerm]
  rw [hNode]
  simp only [liftedRow, mul_pow, GaussianInt.toComplex_mul, map_intCast, map_natCast, map_pow,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem lifted_denominator (D B P A S k : ℕ) (L : ℚ) :
    rationalFoldedIntegerCoefficientDenominator (D * B) L P A S k =
      (D * B ^ k) * rationalFoldedSplitCoefficientDenominator D B L P A S k := by
  simp only [rationalFoldedIntegerCoefficientDenominator, rationalFoldedSplitCoefficientDenominator,
    rationalFoldedIntegerNodeDenominator, mul_pow]
  ring

theorem rationalFoldedSplitCoefficient_scaled_eq {m D B : ℕ} (hD : 0 < D) (hB : 0 < B)
    (L : ℚ) (P A S k : ℕ) (row : Fin m → ℤ × ℤ) (samples : ℕ × Fin m → FoldedIntegerSample) :
    gaussianScaled (rationalFoldedIntegerCoefficientNumerator (D * B) L P (liftedRow D B row) samples k)
        (rationalFoldedIntegerCoefficientDenominator (D * B) L P A S k) =
      gaussianScaled (rationalFoldedIntegerCoefficientNumerator D L P row samples k)
        (rationalFoldedSplitCoefficientDenominator D B L P A S k) := by
  have hFactor : 0 < D * B ^ k := by positivity
  have hFactor' : ((D * B ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hFactor.ne'
  rw [gaussianScaled, gaussianScaled, lifted_numerator, lifted_denominator]
  simp only [Nat.cast_mul] at hFactor' ⊢
  exact mul_div_mul_left _ _ hFactor'

/-- A separate weight denominator leaves the Taylor powers on the node grid. -/
theorem rationalFoldedMellinTaylorCoeff_split_integer_error {m D B P A S : ℕ}
    (hD : 0 < D) (hB : 0 < B) (hP : 0 < P) (hA : 0 < A) (hS : 0 < S)
    (L : ℚ) (hL : 0 ≤ (L : ℝ)) (row : Fin m → ℤ × ℤ)
    (hNodes : ∀ i, |(row i).1| ≤ (D : ℤ))
    {W : ℝ} (hWeights : (∑ i, |(rationalPanelIntegerWeight (B : ℤ) row i : ℝ)|) ≤ W)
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
        (rationalPanelIntegerWeight (B : ℤ) row) density (L : ℝ) P c k -
      gaussianScaled (rationalFoldedIntegerCoefficientNumerator D L P row samples k)
        (rationalFoldedSplitCoefficientDenominator D B L P A S k)‖ ≤
      ((L : ℝ) * W / 4) * Real.exp (L : ℝ) * (2 * ε + (M + ε) * (εPlus + εMinus)) := by
  have hB' : 0 ≤ (B : ℤ) := Nat.cast_nonneg B
  have hLiftNodes (i : Fin m) : |(liftedRow D B row i).1| ≤ ((D * B : ℕ) : ℤ) := by
    simp only [liftedRow, abs_mul, abs_of_nonneg hB', Nat.cast_mul]
    simpa only [mul_comm (B : ℤ) (D : ℤ)] using mul_le_mul_of_nonneg_left (hNodes i) hB'
  have hNode := lifted_node hD hB row
  have hWeight := lifted_weight hD hB row
  have h := rationalFoldedMellinTaylorCoeff_integer_error (Nat.mul_pos hD hB) hP hA hS
    L hL (liftedRow D B row) hLiftNodes (W := W) (by simpa only [hWeight] using hWeights)
    density hDensity hlo hhi samples
    hε hPlus hMinus (by rwa [hNode]) k
  rwa [hNode, hWeight, rationalFoldedSplitCoefficient_scaled_eq hD hB] at h

#print axioms rationalFoldedSplitCoefficientDenominator_pos
#print axioms rationalFoldedMellinTaylorCoeff_split_integer_error

end
end FieldTarget
