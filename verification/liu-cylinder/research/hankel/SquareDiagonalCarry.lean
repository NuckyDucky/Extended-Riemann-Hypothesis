import SquareDiagonalMinor
import SquareCarryRaw

/-! Reorient the square-zero carry inputs. The ordinary vector is 2Xp.
Adding the fresh vector (1−2X)p gives p. The first cap therefore reads
4Q₂ ≤ Q₀. Its validity across polynomials supplies the second cap. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.Carry
open PrimeHorn.InnerPaint.Opening ArtinPrimitiveRootsConjecture

def ordinary (p : ℕ → ℝ) := ink p (mark 2)
def freshStep (p : ℕ → ℝ) := ink p (base - mark 2)

theorem cap_inputs (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) :
    let H := coeffForm a b N 0
    let u := ordinary p
    let v := freshStep p
    form H u = 4 * Q a b N p 2 ∧
    form H (u + v) - form H v = 4 * Q a b N p 1 - 4 * Q a b N p 2 := by
  dsimp only [ordinary,freshStep]
  rw [← ink_add,add_comm (mark 2),sub_add_cancel,compress,compress,compress]
  norm_num [pencil_eq,base,mark]
  constructor <;> ring

variable (K : Type) [Field K] [NumberField K]

theorem other_cap (h : DiagonalCap (arithmetic K)) (N : ℕ) (p : ℕ → ℝ) :
    4 * Q (9/4) (arithmetic K) N p 1 - 4 * Q (9/4) (arithmetic K) N p 2 ≤
      Q (9/4) (arithmetic K) N p 0 := by
  obtain ⟨u,_,hu⟩ := linear_reading K N p (-1/2)
  have hn := cap_positive K h (1+N) u
  rw [hu] at hn
  simp only [adjustment]
  linarith only [hn]

def price : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ),
    let H := coeffForm (9/4) (arithmetic K) N 0
    let u := ordinary p
    let v := freshStep p
    ∀ a b Z : ℝ, 0 ≤ a → 0 ≤ b → b ≤ Z →
      a*(Z-a)*form H u + form H (a • u + b • v) ≤
        a*Z*Q (9/4) (arithmetic K) N p 0 + b^2*form H v

theorem diagonal_iff_price : DiagonalCap (arithmetic K) ↔ price K := by
  constructor
  · intro h N p
    dsimp only
    intro a b Z ha hb hz
    obtain ⟨h₀,h₁⟩ := cap_inputs (9/4) (arithmetic K) N p
    exact two_caps _ _ _ ha hb hz (h₀.trans_le (h N p)) (h₁.trans_le (other_cap K h N p))
  · intro h N p
    have hh := h N p 1 0 1 zero_le_one le_rfl zero_le_one
    simpa only [one_smul,zero_smul,add_zero,sub_self,mul_zero,zero_mul,zero_add,
      one_mul,zero_pow (by decide : 2 ≠ 0),(cap_inputs (9/4) (arithmetic K) N p).1] using hh

theorem field_iff_price : DedekindZetaRH K ↔ price K :=
  (field_iff_diagonal K).trans (diagonal_iff_price K)

end FieldTarget.NewtonReview.SquareTest.Carry
open FieldTarget.NewtonReview.SquareTest.Carry
#print axioms cap_inputs
#print axioms other_cap
#print axioms diagonal_iff_price
#print axioms field_iff_price
