import Discriminant23EulerFrobenius
import Mathlib.Algebra.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
The standard S3 action with the root labels retained, and the local Euler
denominator obtained by taking its determinant. The two quaternion slots
use the convention of `SuperZeta.QuarticOrderedTurns`.
-/

namespace FieldTarget

open scoped ComplexConjugate NumberField Quaternion
open IsDedekindDomain

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- Matrix on the sum-zero subspace in the basis `e₀-e₂, e₁-e₂`. -/
private def standardMatrix (g : S3) : M2 :=
  fun i j => (if g j.castSucc = i.castSucc then 1 else 0) -
    (if g 2 = i.castSucc then 1 else 0)

set_option maxRecDepth 4096 in
private theorem standardMatrix_mul : ∀ g h : S3,
    standardMatrix (g * h) = standardMatrix g * standardMatrix h := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem standardMatrix_faithful : Function.Injective standardMatrix := by
  change ∀ g h : S3, standardMatrix g = standardMatrix h → g = h
  decide +kernel

def s3MarkedRepresentation : S3 →* M2 where
  toFun := standardMatrix
  map_one' := by decide +kernel
  map_mul' := standardMatrix_mul

set_option maxRecDepth 4096 in
theorem s3_markedRepresentation_trace : ∀ g : S3,
    (s3MarkedRepresentation g).trace = s3StandardTrace g := by
  decide +kernel

private theorem standardMatrix_det_formula : ∀ g : S3,
    standardMatrix g 0 0 * standardMatrix g 1 1 -
      standardMatrix g 0 1 * standardMatrix g 1 0 = ((Equiv.Perm.sign g : ℤˣ) : ℤ) := by
  decide +kernel

theorem s3_markedRepresentation_det (g : S3) :
    (s3MarkedRepresentation g).det = ((Equiv.Perm.sign g : ℤˣ) : ℤ) := by
  rw [Matrix.det_fin_two]
  exact standardMatrix_det_formula g

/-- Reduce the four integer paint coordinates modulo three. -/
def s3ResiduePaint (g : S3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  (s3MarkedRepresentation g).map (fun a : ℤ => (a : ZMod 3))

set_option maxRecDepth 4096 in
theorem s3_residuePaint_injective : Function.Injective s3ResiduePaint := by
  change ∀ g h : S3, s3ResiduePaint g = s3ResiduePaint h → g = h
  decide +kernel

noncomputable section

def packPaint (a b : ℂ) : Quaternion ℝ := ⟨a.re, a.im, b.re, b.im⟩
private def J : Quaternion ℝ := ⟨0, 0, 1, 0⟩
private def K : Quaternion ℝ := ⟨0, 0, 0, 1⟩

private def orderDifference (q : Quaternion ℝ) := J * q * K - K * q * J

private theorem orderDifference_pack (a b : ℂ) :
    orderDifference (packPaint a b) = packPaint (2 * Complex.I * conj a) 0 := by
  apply Quaternion.ext <;> unfold orderDifference
  all_goals
    first | rw [Quaternion.re_sub] | rw [Quaternion.imI_sub] |
      rw [Quaternion.imJ_sub] | rw [Quaternion.imK_sub]
    repeat' first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [J, K, packPaint, Complex.mul_re, Complex.mul_im] <;> ring

private theorem pack_mul_J (a b : ℂ) :
    packPaint a b * J = packPaint (-b) a := by
  apply Quaternion.ext
  all_goals
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [J, packPaint]

private def readOrder (q : Quaternion ℝ) : ℂ :=
  let v := orderDifference q
  conj (⟨v.re, v.imI⟩ / (2 * Complex.I) : ℂ)

private theorem readOrder_pack (a b : ℂ) : readOrder (packPaint a b) = a := by
  unfold readOrder
  rw [orderDifference_pack]
  change conj ((2 * Complex.I * conj a) / (2 * Complex.I)) = a
  have h : (2 * Complex.I * conj a) / (2 * Complex.I) = conj a := by
    apply (div_eq_iff (by simp : (2 * Complex.I) ≠ 0)).mpr
    ring
  simp [h]

/-- The original ordered test reads the first slot. Right multiplication by
`j` exposes the second slot to the same test. -/
def readPaint (q : Quaternion ℝ) : ℂ × ℂ :=
  (readOrder q, -readOrder (q * J))

theorem readPaint_pack (a b : ℂ) : readPaint (packPaint a b) = (a, b) := by
  simp only [readPaint, pack_mul_J, readOrder_pack, neg_neg]

/-- A reversible chart preserves both values for arbitrary complex readings
on its input domain. Specialize the equivalence to the Super Zeta chart. -/
theorem readPaint_at_reversible_chart {X Y : Type*} (chart : X ≃ Y)
    (A B : X → ℂ) (x : X) :
    readPaint (packPaint (A (chart.symm (chart x))) (B (chart.symm (chart x)))) = (A x, B x) := by
  rw [chart.symm_apply_apply, readPaint_pack]

/-- Every test on the recovered pair, including a zero or sign test, selects
the exact image of its original region in the reversible chart. -/
theorem readPaint_region_at_reversible_chart {X Y : Type*} (chart : X ≃ Y)
    (A B : X → ℂ) (region : Set X) (test : ℂ × ℂ → Prop) :
    {y | chart.symm y ∈ region ∧
      test (readPaint (packPaint (A (chart.symm y)) (B (chart.symm y))))} =
      chart '' {x | x ∈ region ∧ test (A x, B x)} := by
  ext y
  simp only [Set.mem_ofPred_eq, readPaint_pack, Set.mem_image]
  constructor
  · intro h
    exact ⟨chart.symm y, h, chart.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa only [chart.symm_apply_apply] using hx

def s3MarkedColumn (g : S3) (j : Fin 2) : ℂ :=
  ⟨(s3MarkedRepresentation g 0 j : ℤ), (s3MarkedRepresentation g 1 j : ℤ)⟩

def s3MarkedPaint (g : S3) : Quaternion ℝ := packPaint (s3MarkedColumn g 0) (s3MarkedColumn g 1)

theorem s3_readMarkedPaint (g : S3) :
    readPaint (s3MarkedPaint g) = (s3MarkedColumn g 0, s3MarkedColumn g 1) :=
  readPaint_pack _ _

theorem s3_markedPaint_injective : Function.Injective s3MarkedPaint := by
  intro g h heq
  apply standardMatrix_faithful
  have hRead := congrArg readPaint heq
  rw [s3_readMarkedPaint, s3_readMarkedPaint] at hRead
  have hCol (j : Fin 2) : s3MarkedColumn g j = s3MarkedColumn h j := by
    fin_cases j
    · exact congrArg Prod.fst hRead
    · exact congrArg Prod.snd hRead
  ext i j
  fin_cases i
  · have hEntry : (standardMatrix g 0 j : ℝ) = (standardMatrix h 0 j : ℝ) :=
      congrArg Complex.re (hCol j)
    exact_mod_cast hEntry
  · have hEntry : (standardMatrix g 1 j : ℝ) = (standardMatrix h 1 j : ℝ) :=
      congrArg Complex.im (hCol j)
    exact_mod_cast hEntry

def s3EulerDenominator (g : S3) (x : ℂ) : ℂ :=
  (1 - x • (s3MarkedRepresentation g).map (fun a : ℤ => (a : ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ).det

theorem s3_eulerDenominator_eq (g : S3) (x : ℂ) :
    s3EulerDenominator g x = 1 - (s3StandardTrace g : ℂ) * x +
      (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℂ) * x ^ 2 := by
  rw [← s3_markedRepresentation_trace, ← s3_markedRepresentation_det,
    s3EulerDenominator, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]
  ring

private theorem swap_trace_sign : ∀ a b : Fin 3, a ≠ b →
    s3StandardTrace (Equiv.swap a b) = 0 ∧ Equiv.Perm.sign (Equiv.swap a b) = -1 := by
  decide +kernel

theorem s3_eulerDenominator_swap (a b : Fin 3) (hab : a ≠ b) (x : ℂ) :
    s3EulerDenominator (Equiv.swap a b) x = 1 - x ^ 2 := by
  rw [s3_eulerDenominator_eq, (swap_trace_sign a b hab).1, (swap_trace_sign a b hab).2]
  push_cast
  ring

/-- A transposition contributes zero at the odd exponents and two at
the even exponents of its local Euler logarithm. -/
theorem s3_standardTrace_swap_pow (a b : Fin 3) (hab : a ≠ b) (n : ℕ) :
    s3StandardTrace ((Equiv.swap a b) ^ n) = if n % 2 = 0 then 2 else 0 := by
  have hsquare : (Equiv.swap a b) ^ 2 = 1 := by simp [pow_two]
  have hp : (Equiv.swap a b) ^ n = (Equiv.swap a b) ^ (n % 2) := by
    calc
      _ = (Equiv.swap a b) ^ (2 * (n / 2) + n % 2) := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add, pow_mul, hsquare, one_pow, one_mul]
  rw [hp]
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h, h, pow_zero]
    decide +kernel
  · have h1 : n % 2 = 1 := by omega
    rw [ite_eq_right h, h1, pow_one]
    exact (swap_trace_sign a b hab).1

theorem s3_transpositions_equal_denominators_distinct_paint (x : ℂ) :
    s3EulerDenominator (Equiv.swap (0 : Fin 3) 1) x =
      s3EulerDenominator (Equiv.swap (1 : Fin 3) 2) x ∧
    s3MarkedPaint (Equiv.swap (0 : Fin 3) 1) ≠ s3MarkedPaint (Equiv.swap (1 : Fin 3) 2) := by
  refine ⟨?_, fun h => (by decide +kernel :
    Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap (1 : Fin 3) 2) (s3_markedPaint_injective h)⟩
  rw [s3_eulerDenominator_swap _ _ (by decide), s3_eulerDenominator_swap _ _ (by decide)]

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Powers of the labeled matrix recover the actual rational Euler-log
coefficient at each unramified rational prime. -/
theorem discriminant23_eulerCoeff_eq_markedTrace
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 F23)) (P : HeightOneSpectrum (𝓞 L23))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(L23/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (n : ℕ) :
    discriminant23RationalEulerLogCoeff p n =
      (((s3MarkedRepresentation (discriminant23GaloisPermutation σ)) ^ n).trace : ℂ) := by
  rw [discriminant23_rationalEulerLogCoeff_eq_trace p hp q P hq hP σ hσ,
    ← map_pow, s3_markedRepresentation_trace, ← map_pow]
  rfl

#print axioms s3_markedRepresentation_trace
#print axioms s3_markedRepresentation_det
#print axioms s3_residuePaint_injective
#print axioms readPaint_pack
#print axioms readPaint_at_reversible_chart
#print axioms readPaint_region_at_reversible_chart
#print axioms s3_markedPaint_injective
#print axioms s3_eulerDenominator_eq
#print axioms s3_eulerDenominator_swap
#print axioms s3_standardTrace_swap_pow
#print axioms s3_transpositions_equal_denominators_distinct_paint
#print axioms discriminant23_eulerCoeff_eq_markedTrace

end
end FieldTarget
