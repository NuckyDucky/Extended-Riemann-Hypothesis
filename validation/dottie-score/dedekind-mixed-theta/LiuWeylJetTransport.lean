import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! In a Weyl minor, keep the original direction indices when a pure
theta jet removes rows. Replacing each removed row by a coordinate row
represents the resulting signed complementary minor. -/
namespace SuperZetaResearch.LiuComparison

open Matrix Finset

section Rows

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A live row has its original weight. A row filled by a coordinate
vector has already contributed that weight to the coefficient. -/
def weightedWeylRows (s : n → R) (X : Matrix n n R)
    (fill : n → Option n) : Matrix n n R := fun i j ↦
  match fill i with
  | none => s i * X i j
  | some k => if j = k then 1 else 0

/-- Preserve each already filled row and fill the selected live rows. -/
def extendWeylFill (fill next : n → Option n) : n → Option n := fun i ↦
  (fill i).or (next i)

/-- If a new row is removed, its original scale multiplies its shift
entry. A row already removed has only its constant contribution. -/
def weylRowShiftWeight (s : n → R) (T : Matrix n n R) (fill : n → Option n)
    (i : n) (next : Option n) : R :=
  match next with
  | none => 1
  | some j => if (fill i).isNone then s i * T i j else 0

/-- Translation expands a weighted minor into columns made from the
same rows and the same original direction list. -/
theorem weighted_weyl_minor_shift (s : n → R) (X T : Matrix n n R)
    (fill : n → Option n) :
    (weightedWeylRows s (X + T) fill).det =
      ∑ next : n → Option n,
        (∏ i, weylRowShiftWeight s T fill i (next i)) *
          (weightedWeylRows s X (extendWeylFill fill next)).det := by
  classical
  let row (i : n) (k : Option n) : n → R := fun j ↦
    weylRowShiftWeight s T fill i k *
      weightedWeylRows s X (fun l ↦ (fill l).or k) i j
  have hrows : weightedWeylRows s (X + T) fill = fun i ↦ ∑ k, row i k := by
    ext i j
    rw [Finset.sum_apply, Fintype.sum_option]
    cases h : fill i with
    | none =>
      simp [row, weylRowShiftWeight, weightedWeylRows, h, Matrix.add_apply, mul_add, mul_ite]
    | some k => simp [row, weylRowShiftWeight, weightedWeylRows, h]
  rw [hrows]
  let detRow := (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap
  change detRow (fun i ↦ ∑ k, row i k) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro next _
  change detRow (fun i ↦ weylRowShiftWeight s T fill i (next i) •
    (weightedWeylRows s X (extendWeylFill fill next)) i) = _
  exact detRow.map_smul_univ (fun i ↦ weylRowShiftWeight s T fill i (next i))
    (fun i j ↦ weightedWeylRows s X (extendWeylFill fill next) i j)

/-- A surviving row contributes one to the degree in the original
direction variables. A filled row contributes zero. -/
theorem weighted_weyl_minor_degree (s : n → R) (X : Matrix n n R)
    (fill : n → Option n) (t : R) :
    (weightedWeylRows s (t • X) fill).det =
      t ^ (univ.filter fun i ↦ fill i = none).card * (weightedWeylRows s X fill).det := by
  let c (i : n) : R := if fill i = none then t else 1
  have h : weightedWeylRows s (t • X) fill =
      (fun i j ↦ c i * weightedWeylRows s X fill i j) := by
    ext i j
    cases hi : fill i <;> simp [weightedWeylRows, c, hi, mul_left_comm]
  have hc : (∏ i, c i) = t ^ (univ.filter fun i ↦ fill i = none).card := by
    simp [c, ← Finset.prod_filter]
  rw [h, ← hc]
  exact (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap.map_smul_univ c
    (fun i j ↦ weightedWeylRows s X fill i j)

end Rows

section Products

variable {B R : Type*} {n : B → Type*} [Fintype B] [DecidableEq B] [∀ b, Fintype (n b)]
  [∀ b, DecidableEq (n b)] [CommRing R]

/-- Each original column can have its own height, direction matrix and
weights. The choices in the expansion keep that full column index. -/
theorem weighted_weyl_products_shift (s : ∀ b, n b → R)
    (X T : ∀ b, Matrix (n b) (n b) R) (fill : ∀ b, n b → Option (n b)) :
    (∏ b, (weightedWeylRows (s b) (X b + T b) (fill b)).det) =
      ∑ next : ∀ b, n b → Option (n b),
        (∏ b, ∏ i, weylRowShiftWeight (s b) (T b) (fill b) i (next b i)) *
        (∏ b, (weightedWeylRows (s b) (X b) (extendWeylFill (fill b) (next b))).det) := by
  classical
  simp_rw [weighted_weyl_minor_shift, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- A coefficient functional in the shift variables acts only on the
removed rows. Thus taking an integral pure jet creates integral
coefficients on the filled Weyl products. -/
theorem weighted_weyl_products_apply_jet {A : Type*} [CommRing A] [Algebra R A]
    (s : ∀ b, n b → R) (X : ∀ b, Matrix (n b) (n b) R)
    (T : ∀ b, Matrix (n b) (n b) A) (fill : ∀ b, n b → Option (n b)) (jet : A →ₗ[R] R) :
    jet (∏ b, (weightedWeylRows (fun i ↦ algebraMap R A (s b i))
      ((X b).map (algebraMap R A) + T b) (fill b)).det) =
      ∑ next : ∀ b, n b → Option (n b),
        jet (∏ b, ∏ i, weylRowShiftWeight (fun j ↦ algebraMap R A (s b j))
          (T b) (fill b) i (next b i)) *
        (∏ b, (weightedWeylRows (s b) (X b) (extendWeylFill (fill b) (next b))).det) := by
  classical
  rw [weighted_weyl_products_shift, map_sum]
  apply Finset.sum_congr rfl
  intro next _
  have hMap (b : B) :
      weightedWeylRows (fun j ↦ algebraMap R A (s b j))
        ((X b).map (algebraMap R A)) (extendWeylFill (fill b) (next b)) =
      (weightedWeylRows (s b) (X b) (extendWeylFill (fill b) (next b))).map (algebraMap R A) := by
    ext i j
    cases h : extendWeylFill (fill b) (next b) i with
    | none => simp [weightedWeylRows, h]
    | some k => by_cases he : j = k <;> simp [weightedWeylRows, h, he]
  have hProd : (∏ b, (weightedWeylRows (fun j ↦ algebraMap R A (s b j))
        ((X b).map (algebraMap R A)) (extendWeylFill (fill b) (next b))).det) =
      algebraMap R A (∏ b, (weightedWeylRows (s b) (X b)
        (extendWeylFill (fill b) (next b))).det) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b _
    rw [hMap, RingHom.map_det]
    rfl
  rw [hProd]
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end Products

/-- Filling the first row by the first coordinate vector leaves the
second-row, second-direction entry. Its original row weight survives. -/
theorem weighted_two_box_later_direction {R : Type*} [CommRing R]
    (s : Fin 2 → R) (X : Matrix (Fin 2) (Fin 2) R) :
    (weightedWeylRows s X ![some 0, none]).det = s 1 * X 1 1 := by
  simp [weightedWeylRows, Matrix.det_fin_two]

/-- An equivariant map between different scalar weights cannot place
a lower-degree derivative in the original homogeneous space. -/
theorem scalar_weight_intertwiner_zero {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (q : K) (d e : ℕ) (hne : q ^ d ≠ q ^ e) (f : V →ₗ[K] W)
    (h : ∀ v, f (q ^ d • v) = q ^ e • f v) : f = 0 := by
  ext v
  have hzero : (q ^ d - q ^ e) • f v = 0 := by
    rw [sub_smul, ← map_smul, h, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

#print axioms weighted_weyl_minor_shift
#print axioms weighted_weyl_minor_degree
#print axioms weighted_weyl_products_shift
#print axioms weighted_weyl_products_apply_jet
#print axioms weighted_two_box_later_direction
#print axioms scalar_weight_intertwiner_zero

end SuperZetaResearch.LiuComparison
