import Mathlib.Algebra.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The coefficient order of the polarized sextic lattice at the places
above three. The three evaluations keep one common value and a first
difference, which also determines the corresponding matrix reductions. -/
namespace SuperZetaResearch.LiuComparison

open Matrix

theorem discriminant23_cubic_no_root_mod_three :
    ∀ a : ZMod 3, a ^ 3 - a - 1 ≠ 0 := by
  decide +kernel

theorem three_order_mod_seven :
    (3 : ZMod 7) ^ 6 = 1 ∧ ∀ j : Fin 5, (3 : ZMod 7) ^ (j.val + 1) ≠ 1 := by
  decide +kernel

section Evaluations

variable {R : Type*} [CommRing R]

theorem cubic_phase_difference_sq {w : R} (hw : w ^ 2 + w + 1 = 0) :
    (w - 1) ^ 2 = -3 * w := by
  linear_combination hw

/-- Evaluation of `1, X - 1, (X - 1)^2` at `1, w, w^2`. -/
def cubicOrderEvaluation (w : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 1, w - 1, (w - 1) ^ 2;
     1, (w - 1) * (w + 1), (w - 1) ^ 2 * (w + 1) ^ 2]

/-- Explicit changes of determinant `-1` and `1` diagonalize the
evaluation matrix, even at the places of residue characteristic three. -/
theorem cubic_order_diagonal {w : R} (hw : w ^ 2 + w + 1 = 0) :
    let U : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; -1, 1, 0; -w, w + 1, -1]
    let V : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 1, -(w - 1); 0, 0, 1]
    U.det = -1 ∧ V.det = 1 ∧
      U * cubicOrderEvaluation w * V = diagonal ![1, w - 1, (w - 1) ^ 2] := by
  dsimp only
  refine ⟨by norm_num [Matrix.det_fin_three], by norm_num [Matrix.det_fin_three], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cubicOrderEvaluation, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
  all_goals first | (ring <;> done) | linear_combination -(w - 1) ^ 2 * hw

/-- Two divisibility tests characterize all triples in the split order. -/
theorem cubic_order_triple_iff {w : R} (hw : w ^ 2 + w + 1 = 0) (x₀ x₁ x₂ : R) :
    (∃ b d : R, x₁ = x₀ + (w - 1) * b + (w - 1) ^ 2 * d ∧
      x₂ = x₀ + (w - 1) * (w + 1) * b + (w - 1) ^ 2 * (w + 1) ^ 2 * d) ↔
    (w - 1) ∣ x₁ - x₀ ∧
      (w - 1) ^ 2 ∣ x₂ - x₀ - (w + 1) * (x₁ - x₀) := by
  constructor
  · rintro ⟨b, d, rfl, rfl⟩
    refine ⟨⟨b + (w - 1) * d, by ring⟩, ⟨-d, ?_⟩⟩
    linear_combination (w - 1) ^ 2 * d * hw
  · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
    refine ⟨b + (w - 1) * d, -d, ?_, ?_⟩
    · linear_combination hb
    · linear_combination hd + (w + 1) * hb + (w - 1) ^ 2 * d * hw

/-- Modulo three the quadratic column vanishes. The two remaining
differences are opposite, with the common factor `w - 1`. -/
theorem cubic_order_residue_eval {w : R} (hw : w ^ 2 + w + 1 = 0) (h3 : (3 : R) = 0)
    (a b d : R) :
    (cubicOrderEvaluation w).mulVec ![a, b, d] =
      ![a, a + (w - 1) * b, a - (w - 1) * b] := by
  have hs : (w - 1) ^ 2 = 0 := by rw [cubic_phase_difference_sq hw, h3, neg_zero, zero_mul]
  have hlin : (w - 1) * (w + 1) = -(w - 1) := by
    linear_combination hw - h3
  funext i
  fin_cases i <;> simp [cubicOrderEvaluation, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    hs, hlin]
  ring

end Evaluations

section FirstDifference

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {δ : R}

/-- Multiplication on one marked component of the split order modulo three. -/
theorem cubic_order_residue_mul (hδ : δ * δ = 0) (A B C D : Matrix n n R) :
    (A + δ • B) * (C + δ • D) = A * C + δ • (A * D + B * C) := by
  simp [Matrix.add_mul, Matrix.mul_add, smul_smul, hδ, smul_add, add_left_comm, add_comm]

/-- First differences of inverses are recovered from the common inverse. -/
theorem cubic_order_residue_inverse (hδ : δ * δ = 0) (A Ainv B : Matrix n n R)
    (hL : Ainv * A = 1) (hR : A * Ainv = 1) :
    (A + δ • B) * (Ainv - δ • (Ainv * B * Ainv)) = 1 ∧
      (Ainv - δ • (Ainv * B * Ainv)) * (A + δ • B) = 1 := by
  rw [sub_eq_add_neg, ← smul_neg, cubic_order_residue_mul hδ, cubic_order_residue_mul hδ]
  constructor
  · simp [hR, ← Matrix.mul_assoc]
  · simp [hL, Matrix.mul_assoc]

end FirstDifference

section MatrixAction

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- An ambient coefficient matrix preserves the order lattice exactly when
each of its entries belongs to the coefficient order. -/
theorem matrix_preserves_coefficient_order_iff (A : Subring R) (M : Matrix n n R) :
    (∀ v : n → R, (∀ i, v i ∈ A) → ∀ i, (M.mulVec v) i ∈ A) ↔
      ∀ i j, M i j ∈ A := by
  constructor
  · intro h i j
    let v : n → R := Pi.single j 1
    have hv (k : n) : v k ∈ A := by
      by_cases hk : k = j
      · simp [v, hk]
      · rw [show v k = 0 from Pi.single_eq_of_ne hk 1]
        exact A.zero_mem
    simpa [v, Matrix.mulVec_single] using h v hv i
  · intro h v hv i
    exact A.sum_mem fun j _ ↦ A.mul_mem (h i j) (hv j)

end MatrixAction

section PolarizedSwap

variable {R : Type*} [CommRing R]

/-- Evaluation of `1, X, X⁻¹` at the three roots of unity. This is the
Fourier matrix of the complex theta readout. -/
def cubicPhaseEvaluation (w : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 1, 1; 1, w, w ^ 2; 1, w ^ 2, w]

private theorem cubic_phase_evaluation_sq {w : R} (hw : w ^ 2 + w + 1 = 0) :
    cubicPhaseEvaluation w * cubicPhaseEvaluation w =
      (3 : R) • (!![1, 0, 0; 0, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) R) := by
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have h4 : w ^ 4 = w := by linear_combination w * h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cubicPhaseEvaluation, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]
  all_goals first | linear_combination hw | linear_combination hw + h4 | linear_combination 2 * h3

/-- On values of an integral combination of `1, X, X⁻¹`, each raw
Fourier reading has a factor three, with the two phase slots exchanged. -/
theorem cubic_phase_readout_scaled {w : R} (hw : w ^ 2 + w + 1 = 0) (a b c : R) :
    (cubicPhaseEvaluation w).mulVec ((cubicPhaseEvaluation w).mulVec ![a, b, c]) =
      ![3 * a, 3 * c, 3 * b] := by
  rw [mulVec_mulVec, cubic_phase_evaluation_sq hw, Matrix.smul_mulVec]
  funext i
  fin_cases i <;> simp

/-- A shared addition goes entirely into the constant reading. -/
theorem cubic_phase_readout_common_shift {w : R} (hw : w ^ 2 + w + 1 = 0)
    (x : Fin 3 → R) (h : R) :
    (cubicPhaseEvaluation w).mulVec (x + fun _ ↦ h) =
      (cubicPhaseEvaluation w).mulVec x + ![3 * h, 0, 0] := by
  rw [Matrix.mulVec_add]
  congr 1
  funext i
  fin_cases i <;>
    norm_num [cubicPhaseEvaluation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  all_goals first | (ring <;> done) | linear_combination h * hw

/-- The signed weights of the identity and the two three-cycles are a
pure phase reading, with normalized values `-1` and `-1`. -/
theorem cubic_class_contrast_phases {w : R} (hw : w ^ 2 + w + 1 = 0) :
    (cubicPhaseEvaluation w).mulVec ![(-2 : R), 1, 1] = ![0, -3, -3] := by
  funext i
  fin_cases i <;>
    norm_num [cubicPhaseEvaluation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  all_goals linear_combination hw

/-- In integral order coordinates the weighted phase swap has an inverse
over the same ring, including after reduction at three. -/
theorem cubic_swap_involution_on_coefficients {a b : R} (hab : a * b = 1) :
    let P : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 0, a; 0, b, 0]
    P * P = 1 := by
  have hba : b * a = 1 := by rw [mul_comm, hab]
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, hab, hba]

/-- When the numerator is a unit, cancelling the factor three in an
ambient coordinate consumes exactly one rational power of three. -/
theorem three_power_divisibility_cancel [IsDomain R] (h3 : (3 : R) ≠ 0) (r : ℕ) (z : R) :
    (3 : R) ^ (r + 1) ∣ (3 : R) ^ r * z ↔ 3 ∣ z := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero r h3)]

/-- The numerator matrix of the phase swap in the split coordinates. -/
def cubicSwapNumerators (w a b : R) : Matrix (Fin 3) (Fin 3) R :=
  let v₀ := 1 + a + b
  let v₁ := 1 + w * a + w ^ 2 * b
  let v₂ := 1 + w ^ 2 * a + w * b
  !![v₀, v₁, v₂; v₁, v₂, v₀; v₂, v₀, v₁]

/-- In the split coordinates, three times the swap is the numerator matrix. -/
theorem cubic_swap_numerators_action {w : R} (hw : w ^ 2 + w + 1 = 0) (a b : R) :
    cubicSwapNumerators w a b * cubicPhaseEvaluation w =
      (3 : R) • (cubicPhaseEvaluation w * !![1, 0, 0; 0, 0, a; 0, b, 0]) := by
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have h4 : w ^ 4 = w := by linear_combination w * h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cubicSwapNumerators, cubicPhaseEvaluation, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.smul_apply]
  · linear_combination (a + b) * hw
  · linear_combination (1 + a) * hw + a * h4 + 2 * b * h3
  · linear_combination (1 + b) * hw + b * h4 + 2 * a * h3
  · linear_combination (a + b) * hw
  · linear_combination (1 + a) * hw + a * h3
  · linear_combination (1 + b) * hw + a * h4 + b * h3
  · linear_combination (a + b) * hw
  · linear_combination (1 + a) * hw + b * h4 + a * h3
  · linear_combination (1 + b) * hw + b * h3

/-- The product of the three different numerators is the absolute
discriminant of the sextic's defining cubic. -/
theorem cubic_swap_numerators_product {w s t η : R} (hw : w ^ 2 + w + 1 = 0)
    (hst : s * t = 1) (hsum : s ^ 3 + t ^ 3 = -3 * η) (hη : η ^ 2 = 3) :
    (1 + s ^ 2 + t ^ 2) * (1 + w * s ^ 2 + w ^ 2 * t ^ 2) *
      (1 + w ^ 2 * s ^ 2 + w * t ^ 2) = 23 := by
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have h4 : w ^ 4 = w := by linear_combination w * h3
  have hprod (a b : R) :
      (1 + w * a + w ^ 2 * b) * (1 + w ^ 2 * a + w * b) =
        1 - a - b + a ^ 2 + b ^ 2 - a * b := by
    linear_combination (a + b + a * b) * hw + (a ^ 2 + b ^ 2) * h3 + a * b * h4
  have hfact (a b : R) :
      (1 + a + b) * (1 + w * a + w ^ 2 * b) * (1 + w ^ 2 * a + w * b) =
        1 + a ^ 3 + b ^ 3 - 3 * a * b := by
    rw [mul_assoc, hprod]
    ring
  have htwo : s ^ 2 * t ^ 2 = 1 := by rw [← mul_pow, hst, one_pow]
  have hthree : s ^ 3 * t ^ 3 = 1 := by rw [← mul_pow, hst, one_pow]
  have hsquare := congrArg (fun x : R ↦ x ^ 2) hsum
  rw [hfact]
  linear_combination hsquare - 2 * hthree + 9 * hη - 3 * htwo

/-- When 23 is a unit, a diagonal intertwiner of the two orders
must give the same scalar on all three labels. -/
theorem cubic_swap_diagonal_eq {w s t η : R} (hw : w ^ 2 + w + 1 = 0)
    (hst : s * t = 1) (hsum : s ^ 3 + t ^ 3 = -3 * η) (hη : η ^ 2 = 3)
    (h23 : IsUnit (23 : R)) (x y : Fin 3 → R)
    (h : cubicSwapNumerators w (s ^ 2) (t ^ 2) * diagonal x =
      diagonal y * cubicSwapNumerators w (s ^ 2) (t ^ 2)) :
    ∀ i j, x j = y i := by
  have hu : IsUnit ((1 + s ^ 2 + t ^ 2) * (1 + w * s ^ 2 + w ^ 2 * t ^ 2) *
      (1 + w ^ 2 * s ^ 2 + w * t ^ 2)) := by rwa [cubic_swap_numerators_product hw hst hsum hη]
  obtain ⟨h₀₁, h₂⟩ := IsUnit.mul_iff.mp hu
  obtain ⟨h₀, h₁⟩ := IsUnit.mul_iff.mp h₀₁
  intro i j
  have hunit : IsUnit (cubicSwapNumerators w (s ^ 2) (t ^ 2) i j) := by
    fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M i j) h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (y i)] at he
  exact hunit.mul_left_cancel he

end PolarizedSwap

/-- Right marks with a common part and opposite unit phases separate
the ordered quaternion values when two is invertible. -/
theorem recover_theta_order_from_signed_marks {S : Type*} [Ring S] {i h : S}
    (hi : i * i = -1) (h₂ : (2 : S) * h = 1) (center forward reverse : S) :
    let total := forward + reverse
    let marked := forward * (center + i) + reverse * (center - i)
    let first := (marked - total * (center - i)) * (-(i * h))
    (first, total - first) = (forward, reverse) := by
  have hGap : (i + i) * (-(i * h)) = 1 := by
    simpa only [mul_neg, add_mul, ← mul_assoc, hi, neg_mul, one_mul,
      neg_add_rev, neg_neg, two_mul] using h₂
  have hMarked : forward * (center + i) + reverse * (center - i) -
      (forward + reverse) * (center - i) = forward * (i + i) := by
    simp only [add_mul, mul_add, mul_sub]
    abel
  dsimp only
  rw [hMarked, mul_assoc forward, hGap, mul_one, add_sub_cancel_left]

/-- The norm-two and norm-five swaps have the same scalar part in both
orders and opposite `j` readings. -/
theorem quaternion_norm_two_five_orders (R : Type*) [CommRing R] :
    (⟨0, 1, 0, 1⟩ : Quaternion R) * ⟨0, 1, 0, 2⟩ = ⟨-3, 0, -1, 0⟩ ∧
    (⟨0, 1, 0, 2⟩ : Quaternion R) * ⟨0, 1, 0, 1⟩ = ⟨-3, 0, 1, 0⟩ := by
  constructor <;> apply Quaternion.ext <;> norm_num

section ReductionCount

variable {R S : Type*} [CommRing R] [CommRing S]
variable {n : Type*} [DecidableEq n] [Fintype n]

private theorem matrix_isUnit_of_reduction (φ : R →+* S)
    (hunit : ∀ a, IsUnit (φ a) → IsUnit a) {A : Matrix n n R} (hA : IsUnit (A.map φ)) :
    IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  apply hunit
  rw [RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hA

private theorem gl_map_surjective (φ : R →+* S) (hφ : Function.Surjective φ)
    (hunit : ∀ a, IsUnit (φ a) → IsUnit a) :
    Function.Surjective (GeneralLinearGroup.map (n := n) φ) := by
  intro C
  choose entry hentry using fun i j : n ↦ hφ (C.val i j)
  let A : Matrix n n R := of entry
  have hA : A.map φ = C.val := by ext i j; exact hentry i j
  obtain ⟨U, hU⟩ := matrix_isUnit_of_reduction φ hunit (hA ▸ C.isUnit)
  refine ⟨U, Units.ext ?_⟩
  change U.val.map φ = C.val
  rw [hU, hA]

/-- If reduction lifts units, the general linear group has one free
choice from the scalar kernel per matrix entry over each reduced unit. -/
theorem card_gl_of_unit_reflecting_reduction (φ : R →+* S) (hφ : Function.Surjective φ)
    (hunit : ∀ a, IsUnit (φ a) → IsUnit a) :
    Nat.card (GL n R) = Nat.card {r : R // φ r = 0} ^ (Nat.card n ^ 2) *
      Nat.card (GL n S) := by
  let mapGL := GeneralLinearGroup.map (n := n) φ
  let diff : mapGL.ker → (n → n → {r : R // φ r = 0}) := fun U i j ↦
    ⟨U.val.val i j - (1 : Matrix n n R) i j, by
      have hU : mapGL U.val = 1 := U.property
      have hentry : φ (U.val.val i j) = (1 : Matrix n n S) i j :=
        congrArg (fun C : GL n S ↦ C.val i j) hU
      rw [map_sub, hentry]
      simp [Matrix.one_apply]⟩
  have hinjective : Function.Injective diff := by
    intro U V h
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact sub_left_inj.mp (congrArg (fun f ↦ (f i j).val) h)
  have hsurjective : Function.Surjective diff := by
    intro entries
    let A : Matrix n n R := 1 + of (fun i j ↦ (entries i j).val)
    have hA : A.map φ = 1 := by
      ext i j
      change φ ((1 : Matrix n n R) i j + (entries i j).val) = (1 : Matrix n n S) i j
      rw [map_add, (entries i j).property, add_zero]
      simp [Matrix.one_apply]
    obtain ⟨U, hU⟩ := matrix_isUnit_of_reduction φ hunit (hA ▸ isUnit_one)
    have hker : U ∈ mapGL.ker := by
      apply Units.ext
      change U.val.map φ = 1
      rw [hU, hA]
    refine ⟨⟨U, hker⟩, ?_⟩
    funext i j
    apply Subtype.ext
    change U.val i j - (1 : Matrix n n R) i j = (entries i j).val
    rw [hU]
    simp [A, add_comm]
  have hcard := Nat.card_congr (Equiv.ofBijective diff ⟨hinjective, hsurjective⟩)
  rw [Nat.card_fun, Nat.card_fun, ← pow_mul, ← pow_two] at hcard
  rw [← hcard]
  exact (Subgroup.card_ker_mul_card_of_surjective (gl_map_surjective φ hφ hunit)).symm

end ReductionCount

#print axioms discriminant23_cubic_no_root_mod_three
#print axioms three_order_mod_seven
#print axioms cubic_phase_difference_sq
#print axioms cubic_order_diagonal
#print axioms cubic_order_triple_iff
#print axioms cubic_order_residue_eval
#print axioms cubic_order_residue_mul
#print axioms cubic_order_residue_inverse
#print axioms matrix_preserves_coefficient_order_iff
#print axioms cubic_phase_readout_scaled
#print axioms cubic_phase_readout_common_shift
#print axioms cubic_class_contrast_phases
#print axioms cubic_swap_involution_on_coefficients
#print axioms three_power_divisibility_cancel
#print axioms cubic_swap_numerators_action
#print axioms cubic_swap_numerators_product
#print axioms cubic_swap_diagonal_eq
#print axioms recover_theta_order_from_signed_marks
#print axioms quaternion_norm_two_five_orders
#print axioms card_gl_of_unit_reflecting_reduction

end SuperZetaResearch.LiuComparison
