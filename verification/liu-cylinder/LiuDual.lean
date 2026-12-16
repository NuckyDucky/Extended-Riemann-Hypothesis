import LiuReading
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
One determinant over integer dual numbers carries the ordinary determinant
and the sum of the first row. The two coefficients are read separately
before applying real logarithms.
-/
noncomputable section
namespace FieldTarget.LiuDual
open LiuParity LiuReading LiuPrime
open scoped DualNumber

abbrev Square := Matrix (Fin 2) (Fin 2) ℤ

/-- Add the square-zero multiple of the fixed row (-1,1) to the second row. -/
def paint (M : Square) : Matrix (Fin 2) (Fin 2) (DualNumber ℤ) :=
  !![(M 0 0, 0), (M 0 1, 0); (M 1 0, -1), (M 1 1, 1)]

theorem pair (M : Square) :
    (paint M).det = (M.det, M 0 0 + M 0 1) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two M]
  apply TrivSqZeroExt.ext
  · rfl
  · change M 0 0 * 1 + 0 * M 1 1 - (M 0 1 * (-1) + 0 * M 1 0) = M 0 0 + M 0 1
    ring

/-- The weighted logarithm of the two integer coordinates. -/
def cost (z : DualNumber ℤ) : ℝ :=
  (1-theta)*Real.log (z.fst:ℝ) + theta*Real.log (z.snd:ℝ)

/-- A diagonal representative works at even and odd cutoffs. -/
def factorialTable (D n : ℕ) : Square :=
  !![↑(Q n / paintQ D n), 0; 0, ↑(paintQ D n)]

theorem factorial_pair (D n : ℕ) :
    (paint (factorialTable D n)).det = ((Q n:ℤ), ((Q n / paintQ D n:ℕ):ℤ)) := by
  have h : Q n / paintQ D n * paintQ D n = Q n :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rw [pair,factorialTable,Matrix.det_fin_two_of]
  apply TrivSqZeroExt.ext
  · change ((Q n / paintQ D n : ℕ) : ℤ) * (paintQ D n:ℤ) - 0*0 = (Q n:ℤ)
    rw [zero_mul,sub_zero,← Nat.cast_mul,h]
  · change ((Q n / paintQ D n : ℕ) : ℤ) + 0 = _
    rw [add_zero]
    rfl

theorem prime_charge (D p : ℕ) (hp : p.Prime) :
    cost (paint (factorialTable D p)).det - cost (paint (factorialTable D (p-1))).det =
      charge D p := by
  rw [positive_mix D p hp, factorial_pair, factorial_pair]
  simp only [cost,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk, Int.cast_natCast, jump]
  ring

theorem window (d D : ℕ) (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes) :
    reading d D δ T i S =
      (∑ p ∈ S, amp δ T i p * (cost (paint (factorialTable D p.val)).det -
        cost (paint (factorialTable D (p.val-1))).det)) - (1 - theta / d) := by
  unfold reading
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [prime_charge _ _ p.property]

/-- Any ordinary real two-by-two matrix already pays for its determinant
in its squared Frobenius norm. -/
theorem norm_bill (a b c d : ℝ) :
    2 * |a*d - b*c| ≤ a^2 + b^2 + c^2 + d^2 := by
  rw [abs_eq_max_neg]
  rcases le_total (a*d-b*c) (-(a*d-b*c)) with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (a+d), sq_nonneg (b-c)]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (a-d), sq_nonneg (b+c)]

/-- Exchanging the two prime products leaves the ordinary determinant unchanged. -/
theorem sample :
    let M : Square := !![45,32;32,45]
    let N : Square := !![45,-32;-32,45]
    M.det = N.det ∧ (paint M).det = ((1001:ℤ), (77:ℤ)) ∧
      (paint N).det = ((1001:ℤ), (13:ℤ)) := by
  dsimp only
  rw [pair,pair]
  norm_num [Matrix.det_fin_two_of]
  exact ⟨rfl,rfl⟩

end FieldTarget.LiuDual
end

#print axioms FieldTarget.LiuDual.pair
#print axioms FieldTarget.LiuDual.window
#print axioms FieldTarget.LiuDual.norm_bill
#print axioms FieldTarget.LiuDual.sample
