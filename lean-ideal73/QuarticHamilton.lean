import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! The Hamilton definitions and algebra below come from QuarticOrderedTurns.lean
at 7053444979826a20e4393085454a38835602c48f. -/
namespace SuperZeta.QuarticOrderedTurns
noncomputable section
open scoped ComplexConjugate Quaternion

/-- Hamilton's a + b j in mathlib's real quaternion algebra. -/
def pack (a b : ℂ) : Quaternion ℝ := ⟨a.re, a.im, b.re, b.im⟩
def J : Quaternion ℝ := ⟨0, 0, 1, 0⟩
def K : Quaternion ℝ := ⟨0, 0, 0, 1⟩
def jk (q : Quaternion ℝ) := J * q * K
def kj (q : Quaternion ℝ) := K * q * J

theorem order_difference (a b : ℂ) :
    jk (pack a b) - kj (pack a b) = pack (2 * Complex.I * conj a) 0 := by
  apply Quaternion.ext <;> unfold jk kj
  all_goals
    first | rw [Quaternion.re_sub] | rw [Quaternion.imI_sub] |
      rw [Quaternion.imJ_sub] | rw [Quaternion.imK_sub]
    repeat' first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [J, K, pack, Complex.mul_re, Complex.mul_im] <;> ring

theorem pack_add_ink (a b ink : ℂ) : pack a b + pack 0 ink = pack a (b+ink) := by
  apply Quaternion.ext
  all_goals
    first | rw [Quaternion.re_add] | rw [Quaternion.imI_add] |
      rw [Quaternion.imJ_add] | rw [Quaternion.imK_add]
    simp [pack]

/-- Adding any label in the j,k plane changes neither the order difference
    nor the zero test. The ink may be chosen differently at every input. -/
theorem order_difference_after_paint (a b ink : ℂ) :
    jk (pack a b + pack 0 ink) - kj (pack a b + pack 0 ink) =
      jk (pack a b) - kj (pack a b) := by
  rw [pack_add_ink, order_difference, order_difference]

def scalar (q : Quaternion ℝ) : ℂ := ⟨q.re, q.imI⟩

/-- Recover the complex Gaussian value (including its phase) from the two orders. -/
theorem recover_from_orders (a b : ℂ) :
    conj (scalar (jk (pack a b) - kj (pack a b)) / (2 * Complex.I)) = a := by
  rw [order_difference]
  change conj ((2 * Complex.I * conj a) / (2 * Complex.I)) = a
  have h : (2 * Complex.I * conj a) / (2 * Complex.I) = conj a := by
    apply (div_eq_iff (by simp : (2 * Complex.I) ≠ 0)).mpr
    ring
  simp [h]

theorem zero_orders (b : ℂ) :
    jk (pack 0 b) = pack 0 (-Complex.I * conj b) ∧
    kj (pack 0 b) = pack 0 (-Complex.I * conj b) := by
  constructor <;> apply Quaternion.ext
  all_goals
    first | unfold jk | unfold kj
    repeat' first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [J, K, pack, Complex.mul_re, Complex.mul_im]

private theorem pack_first_zero (a : ℂ) : pack a 0 = 0 ↔ a = 0 := by
  constructor
  · intro he
    exact Complex.ext (congrArg (fun q : Quaternion ℝ => q.re) he)
      (congrArg (fun q : Quaternion ℝ => q.imI) he)
  · rintro rfl
    rfl

theorem order_eq_iff (a b : ℂ) : jk (pack a b) = kj (pack a b) ↔ a = 0 := by
  rw [← sub_eq_zero, order_difference, pack_first_zero]
  simp

end
end SuperZeta.QuarticOrderedTurns
