import Discriminant23OrderedResidue
import Discriminant23ModulusWindowBalance
import DedekindRelativePaintedDottie

/-! Keep the mark at a prime while recovering its actual Euler coefficients,
and transfer a lower bound for complete splitting to the relative spectral
reading at the original complex input. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture FieldTarget Finset IsDedekindDomain NumberField RampPrimeWindow Set
open scoped NumberField

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
local notation "G23" => (L23 ≃ₐ[ℚ] L23)
local notation "O23" => (𝓞 L23)

private theorem marked_readout_injective :
    Function.Injective (fun g : G23 ↦ readPaint (s3MarkedPaint (discriminant23GaloisPermutation g))) := by
  intro g h he
  apply discriminant23GaloisPermutation.injective
  apply s3_markedPaint_injective
  simp only [s3_readMarkedPaint] at he
  exact congrArg (fun uv : ℂ × ℂ ↦ packPaint uv.1 uv.2) he

theorem cutoff_193_ordered_paint_ne (P : HeightOneSpectrum O23)
    (hP : P.asIdeal.LiesOver (cutoffRationalPrime
      same_mod23_distinct_cubic_root_counts.2.1).asIdeal)
    (c : G23) (hc : discriminant23PermutationSign c ≠ 1) :
    let g := discriminant23RationalFrobenius P
    readPaint (s3MarkedPaint (discriminant23GaloisPermutation (g * c))) ≠
      readPaint (s3MarkedPaint (discriminant23GaloisPermutation (c * g))) := by
  dsimp only
  intro he
  have hg := marked_readout_injective he
  obtain ⟨a, _, ha⟩ := cutoff_193_has_distinct_ordered_coefficients P hP c 1 hc
  simp only [mul_one, hg, ne_self_iff_false] at ha

/-- The right-hand mark can be removed from the recovered label. The
resulting matrix gives the Euler coefficients at all powers of the prime. -/
theorem actual_euler_coefficients_of_ordered_paint
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 F23)) (P : HeightOneSpectrum O23)
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (g c m : G23) (hg : IsArithFrobAt (𝓞 ℚ) g P.asIdeal)
    (hm : readPaint (s3MarkedPaint (discriminant23GaloisPermutation m)) =
      readPaint (s3MarkedPaint (discriminant23GaloisPermutation (g * c)))) :
    m * c⁻¹ = g ∧
    ∀ n : ℕ, discriminant23RationalEulerLogCoeff p n =
      (((s3MarkedRepresentation (discriminant23GaloisPermutation (m * c⁻¹)))^n).trace : ℂ) := by
  have h : m * c⁻¹ = g := by
    rw [marked_readout_injective hm, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨h, fun n ↦ ?_⟩
  rw [h]
  exact discriminant23_eulerCoeff_eq_markedTrace p hp q P hq hP g hg n

/-- The two-cutoff log mass of primes splitting in the quadratic base. -/
def classBasePrimeMass (x : ℝ) : ℝ :=
  twoCutoffPrimeMass (relativeGoodSplitPrimes F23 L23 ⌊2*x⌋₊) x

open scoped Classical in
/-- The part of the same mass that splits completely in the sextic. -/
def classCompleteSplitMass (x : ℝ) : ℝ :=
  twoCutoffPrimeMass ((relativeGoodSplitPrimes F23 L23 ⌊2*x⌋₊).filter
    (fun p ↦ rationalPrimeSplitsCompletely L23 p)) x

theorem classContour_eq_complete_split_deficit {c : ℝ} (hc : 1 < c) (u : ℝ) :
    2 * classPrimeContourReading c u =
      6 * (classBasePrimeMass (Real.exp u) / 3 - classCompleteSplitMass (Real.exp u)) := by
  classical
  let x := Real.exp u
  let s := relativeGoodSplitPrimes F23 L23 ⌊2*x⌋₊
  let t := relativeGoodNonsplitPrimes F23 L23 ⌊2*x⌋₊
  have hParts : classCompleteSplitMass x + twoCutoffPrimeMass t x = classBasePrimeMass x := by
    unfold classCompleteSplitMass classBasePrimeMass twoCutoffPrimeMass t relativeGoodNonsplitPrimes
    exact sum_filter_add_sum_filter_not s (fun p ↦ rationalPrimeSplitsCompletely L23 p)
      (fun p ↦ twoCutoffWeight (x / p) * Real.log p)
  have h := discriminant23_class_contour_eq_quadratic_balance hc u
  change 2 * classPrimeContourReading c u =
    6 * (twoCutoffPrimeMass t x - (2 / 3) * classBasePrimeMass x) at h
  change 2 * classPrimeContourReading c u =
    6 * (classBasePrimeMass x / 3 - classCompleteSplitMass x)
  linarith only [h, hParts]

def CofinalCompleteSplitMassLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
      classBasePrimeMass (Real.exp u) / 3 - C * Real.exp ((1 / 2 + ε) * u) ≤
        classCompleteSplitMass (Real.exp u)

theorem cofinalClassContourBound_iff_completeSplitMassLower {c : ℝ} (hc : 1 < c) :
    CofinalClassContourBound c ↔ CofinalCompleteSplitMassLower := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, C, hC, hW⟩ := h ε hε
    refine ⟨δ, hδ, C/6, by positivity, fun U₀ ↦ ?_⟩
    obtain ⟨U, hU, hu⟩ := hW U₀
    refine ⟨U, hU, fun u huI ↦ ?_⟩
    have hScore := hu u huI
    rw [classContour_eq_complete_split_deficit hc] at hScore
    linarith only [hScore]
  · intro h ε hε
    obtain ⟨δ, hδ, C, hC, hW⟩ := h ε hε
    refine ⟨δ, hδ, 6*C, by positivity, fun U₀ ↦ ?_⟩
    obtain ⟨U, hU, hu⟩ := hW U₀
    refine ⟨U, hU, fun u huI ↦ ?_⟩
    rw [classContour_eq_complete_split_deficit hc]
    linarith only [hu u huI]

theorem discriminant23RH_of_mod23_and_completeSplitMassLower
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hMass : CofinalCompleteSplitMassLower) : DedekindZetaRH L23 :=
  discriminant23RH_of_mod23_and_class_contour_bound (c := 2) (by norm_num) hD
    ((cofinalClassContourBound_iff_completeSplitMassLower (by norm_num)).mpr hMass)

variable {D : Set ℂ} {Address : Type*}

/-- The two readings recovered at a reversible spectral address give
the square of the completed class character at that very input. -/
theorem paintedSextic_quotient_eq_class_square
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (chart : D ≃ Address) (w : D) (hlo : 1 / 2 < w.val.re) (hhi : w.val.re < 1) :
    paintedCompletedQuotient F23 L23 chart (chart w) = discriminant23CharacterFold w.val ^ 2 := by
  rw [paintedCompletedQuotient_eq_ratio]
  have h0 : 0 < w.val.re := (by norm_num : (0 : ℝ) < 1 / 2).trans hlo
  have hB : mixedThetaCompletedReading F23 w.val ≠ 0 := by
    intro hzero
    have hBase := dedekindZetaRH_of_cyclotomic_embedding 23 F23
      discriminant23_cyclotomicEmbedding hD
    exact hlo.ne' (hBase _ (mixedThetaContinuation_isDedekind F23) w.val h0 hhi
      ((mixedThetaCompletedReading_zero_iff F23 w.val h0 hhi).mp hzero))
  have hFactor : mixedThetaSignedReading L23 w.val =
      mixedThetaSignedReading F23 w.val * discriminant23CharacterFold w.val ^ 2 := by
    rw [mixedThetaSignedReading_eq_mellin_sub L23 w.val h0 hhi,
      discriminant23_continued_completed_class_product,
      mixedThetaSignedReading_eq_mellin_sub F23 w.val h0 hhi, discriminant23_continued_completed_base]
  apply (div_eq_iff hB).mpr
  simp only [mixedThetaCompletedReading, hFactor, div_eq_mul_inv]
  ring

theorem paintedSextic_ne_zero_of_cofinal_completeSplitMassLower
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hMass : CofinalCompleteSplitMassLower)
    (chart : D ≃ Address) (w : D) (hlo : 1 / 2 < w.val.re) (hhi : w.val.re < 1) :
    paintedCompletedQuotient F23 L23 chart (chart w) ≠ 0 := by
  rw [paintedSextic_quotient_eq_class_square hD chart w hlo hhi]
  apply pow_ne_zero
  intro hZero
  have hRH := discriminant23RH_of_mod23_and_completeSplitMassLower hD hMass
  exact hlo.ne' ((discriminant23_dedekindRH_iff_character_of_dirichlet_mod23 hD).mp hRH w.val
    ((by norm_num : (0 : ℝ) < 1 / 2).trans hlo) hhi hZero)

#print axioms cutoff_193_ordered_paint_ne
#print axioms actual_euler_coefficients_of_ordered_paint
#print axioms classContour_eq_complete_split_deficit
#print axioms cofinalClassContourBound_iff_completeSplitMassLower
#print axioms discriminant23RH_of_mod23_and_completeSplitMassLower
#print axioms paintedSextic_quotient_eq_class_square
#print axioms paintedSextic_ne_zero_of_cofinal_completeSplitMassLower

end

end SuperZetaResearch.Discriminant23SplitMass
