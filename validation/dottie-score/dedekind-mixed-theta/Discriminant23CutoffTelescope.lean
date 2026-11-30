import Discriminant23ContourWindow
import LiuCutoffTelescope

/-! The exact cubic gcd reading and the discriminant-23 contour, summed
over successive doubling cutoffs with an explicit total rounding allowance. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture Complex FieldTarget Finset RampPrimeWindow Set
open private classPrimeWeight classPrimeWeight_hasSum from Discriminant23ContourWindow

noncomputable section

/-- The prime-only counterpart of the full logarithmic-derivative potential.
Its additive constant cancels in each cutoff comparison. -/
def classPrimeCutoffPotential (x : ℝ) : ℝ :=
  -2 * normalizedCenteredRamp (fun n ↦ -classPrimeWeight n) 0 x

theorem classPrimeContourReading_div_eq_drop {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    2 * classPrimeContourReading c (Real.log x) / x =
      classPrimeCutoffPotential x - classPrimeCutoffPotential (2 * x) := by
  have h := congrArg Complex.re (twoCutoffRamp_eq_contour hc classPrimeWeight_hasSum (Real.log x))
  change twoCutoffRamp (fun n ↦ -classPrimeWeight n) (Real.exp (Real.log x)) =
    classPrimeContourReading c (Real.log x) at h
  rw [Real.exp_log hx] at h
  rw [← h, mul_div_assoc, twoCutoffRamp_div_eq_sub _ 0 hx, classPrimeCutoffPotential,
    classPrimeCutoffPotential]
  ring

theorem classPrimeContourReading_dyadic_sum {c x : ℝ} (hc : 1 < c) (hx : 0 < x) (N : ℕ) :
    (∑ j ∈ range N, 2 * classPrimeContourReading c (Real.log ((2 : ℝ)^j * x)) /
      ((2 : ℝ)^j * x)) =
      classPrimeCutoffPotential x - classPrimeCutoffPotential ((2 : ℝ)^N * x) := by
  calc
    _ = ∑ j ∈ range N, (classPrimeCutoffPotential ((2 : ℝ)^j * x) -
        classPrimeCutoffPotential ((2 : ℝ)^(j + 1) * x)) := by
      apply sum_congr rfl
      intro j _
      rw [classPrimeContourReading_div_eq_drop hc (by positivity), pow_succ', mul_assoc]
    _ = _ := by
      simpa using sum_range_sub'
        (fun j ↦ classPrimeCutoffPotential ((2 : ℝ)^j * x)) N

/-- Logarithm of the archived exact integer ratio divided by its local scale. -/
def classGcdWindowReading (x : ℝ) : ℝ :=
  (Real.log (cubicCutoffModulus x) - Real.log (cubicCutoffGcdIndex x)) / (⌊x / 2⌋₊ : ℝ)

theorem classGcdWindow_dyadic_enclosure {c x : ℝ} (hc : 1 < c) (hx : 2 ≤ x) (N : ℕ) :
    let y (j : ℕ) := (2 : ℝ)^j * x
    let envelope := 2 * Real.log (4 * x) / x - 2 * Real.log (4 * y N) / y N
    let err := (∑ j ∈ range N, classGcdWindowReading (y j) / y j) -
      (classPrimeCutoffPotential x - classPrimeCutoffPotential (y N))
    (-30) * envelope ≤ err ∧ err ≤ 20 * envelope := by
  dsimp only
  have hxpos : 0 < x := by linarith
  let y (j : ℕ) := (2 : ℝ)^j * x
  have hypos (j : ℕ) : 0 < y j := by dsimp [y]; positivity
  have hy (j : ℕ) : 2 ≤ y j := by
    dsimp [y]
    exact hx.trans (le_mul_of_one_le_left hxpos.le (one_le_pow₀ (by norm_num)))
  have hlocal (j : ℕ) :
      (-30) * Real.log (2 * y j) ≤ classGcdWindowReading (y j) -
        2 * classPrimeContourReading c (Real.log (y j)) ∧
      classGcdWindowReading (y j) - 2 * classPrimeContourReading c (Real.log (y j)) ≤
        20 * Real.log (2 * y j) := by
    have he := ratio_contour_error (u := Real.log (y j)) hc
      (by simpa only [Real.exp_log (hypos j)] using hy j)
    dsimp only at he
    simpa only [classGcdWindowReading, Real.exp_log (hypos j)] using he
  have herr :
      (∑ j ∈ range N, classGcdWindowReading (y j) / y j) -
        (classPrimeCutoffPotential x - classPrimeCutoffPotential (y N)) =
      ∑ j ∈ range N, (classGcdWindowReading (y j) -
        2 * classPrimeContourReading c (Real.log (y j))) / y j := by
    rw [← classPrimeContourReading_dyadic_sum hc hxpos N, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    exact (sub_div _ _ _).symm
  change (-30) * _ ≤
      (∑ j ∈ range N, classGcdWindowReading (y j) / y j) -
        (classPrimeCutoffPotential x - classPrimeCutoffPotential (y N)) ∧
    (∑ j ∈ range N, classGcdWindowReading (y j) / y j) -
      (classPrimeCutoffPotential x - classPrimeCutoffPotential (y N)) ≤ 20 * _
  rw [herr, ← sum_dyadic_log_div x hxpos N, mul_sum, mul_sum]
  constructor
  · exact sum_le_sum fun j _ ↦ by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hlocal j).1 (hypos j).le
  · exact sum_le_sum fun j _ ↦ by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hlocal j).2 (hypos j).le

/-- The accumulated rounding allowance is bounded independently of the
number of doubling steps. -/
theorem classGcdWindow_dyadic_enclosure_uniform {c x : ℝ} (hc : 1 < c) (hx : 2 ≤ x) (N : ℕ) :
    let y (j : ℕ) := (2 : ℝ)^j * x
    let err := (∑ j ∈ range N, classGcdWindowReading (y j) / y j) -
      (classPrimeCutoffPotential x - classPrimeCutoffPotential (y N))
    (-60) * Real.log (4 * x) / x ≤ err ∧ err ≤ 40 * Real.log (4 * x) / x := by
  dsimp only
  have h := classGcdWindow_dyadic_enclosure hc hx N
  dsimp only at h
  let y := (2 : ℝ)^N * x
  have hxpos : 0 < x := by linarith
  have hy : 2 ≤ y := hx.trans (le_mul_of_one_le_left hxpos.le (one_le_pow₀ (by norm_num)))
  have htail : 0 ≤ 2 * Real.log (4 * y) / y :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
  change 0 ≤ 2 * Real.log (4 * ((2 : ℝ)^N * x)) / ((2 : ℝ)^N * x) at htail
  simp only [mul_div_assoc] at htail h ⊢
  constructor <;> linarith only [h.1, h.2, htail]

/-- The needed signed endpoint estimate on arbitrarily late logarithmic windows. -/
def CofinalClassCutoffDropBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
      classPrimeCutoffPotential (Real.exp u) - classPrimeCutoffPotential (2 * Real.exp u) ≤
        C * Real.exp ((ε - 1 / 2) * u)

theorem cofinalClassContourBound_iff_cutoffDrop {c : ℝ} (hc : 1 < c) :
    CofinalClassContourBound c ↔ CofinalClassCutoffDropBound := by
  have hlocal (ε C u : ℝ) :
      (2 * classPrimeContourReading c u ≤ C * Real.exp ((1 / 2 + ε) * u)) ↔
      (classPrimeCutoffPotential (Real.exp u) - classPrimeCutoffPotential (2 * Real.exp u) ≤
        C * Real.exp ((ε - 1 / 2) * u)) := by
    rw [← classPrimeContourReading_div_eq_drop hc (Real.exp_pos u), Real.log_exp,
      div_le_iff₀ (Real.exp_pos u), mul_assoc, ← Real.exp_add,
      show (ε - 1 / 2) * u + u = (1 / 2 + ε) * u by ring]
  simp only [CofinalClassContourBound, CofinalClassCutoffDropBound, hlocal]

theorem discriminant23RH_of_mod23_and_cutoff_drop
    (hDirichlet : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hDrop : CofinalClassCutoffDropBound) :
    DedekindZetaRH Discriminant23GaloisField :=
  discriminant23RH_of_mod23_and_class_contour_bound (c := 2) (by norm_num) hDirichlet
    ((cofinalClassContourBound_iff_cutoffDrop (by norm_num)).2 hDrop)

#print axioms classPrimeContourReading_div_eq_drop
#print axioms classPrimeContourReading_dyadic_sum
#print axioms classGcdWindow_dyadic_enclosure
#print axioms classGcdWindow_dyadic_enclosure_uniform
#print axioms cofinalClassContourBound_iff_cutoffDrop
#print axioms discriminant23RH_of_mod23_and_cutoff_drop

end

end SuperZetaResearch.Discriminant23SplitMass
