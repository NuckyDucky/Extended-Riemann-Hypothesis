import SquarePoleLimit

/-! Compare two diagonal readings. The arithmetic pole cancels from
the comparison. Iteration on X^n p and the unconditional limit then supply
the lower estimate for every polynomial. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology Complex
open ArtinPrimitiveRootsConjecture

def DiagonalCap (b : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), 4 * Q (9/4) b N p 2 ≤ Q (9/4) b N p 0

theorem cap_steps {b : ℕ → ℂ} (h : DiagonalCap b) (N : ℕ) (p : ℕ → ℝ) (n : ℕ) :
    (2:ℝ)^(2*n) * Q (9/4) b N p (2*n) ≤ Q (9/4) b N p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : 4 * Q (9/4) b N p (2*n+2) ≤ Q (9/4) b N p (2*n) := by
      simpa only [Q,padded,zero_add,show 2+2*n=2*n+2 by omega] using h (n+N) (pad n p)
    rw [Nat.mul_succ,pow_add,mul_assoc,show (2:ℝ)^2=4 by norm_num]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans ih

variable (K : Type) [Field K] [NumberField K]

theorem cap_cancels (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    Q (9/4) (arithmetic K) N p m - 4 * Q (9/4) (arithmetic K) N p (m+2) =
    Q (9/4) (atTwo K) N p m - 4 * Q (9/4) (atTwo K) N p (m+2) := by
  rw [adjustment,adjustment,pow_add]
  ring

theorem cap_iff_entire : DiagonalCap (arithmetic K) ↔ DiagonalCap (atTwo K) := by
  unfold DiagonalCap
  refine forall_congr' fun N => forall_congr' fun p => ?_
  rw [← sub_nonneg,cap_cancels K N p 0,sub_nonneg]

theorem cap_lower (h : DiagonalCap (arithmetic K)) (N : ℕ) (p : ℕ → ℝ) :
    (read N p (1/2)).re^2 / 16 ≤ Q (9/4) (arithmetic K) N p 0 := by
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  exact le_of_tendsto ((arithmetic_limit K N p).comp he)
    (Eventually.of_forall (cap_steps h N p))

theorem cap_positive (h : DiagonalCap (arithmetic K)) (N : ℕ) (p : ℕ → ℝ) :
    0 ≤ Q (9/4) (atTwo K) N p 0 := by
  have hl := cap_lower K h N p
  rw [adjustment,pow_zero,one_mul] at hl
  linarith only [hl]

theorem cap_of_field (h : DedekindZetaRH K) : DiagonalCap (arithmetic K) := by
  rw [cap_iff_entire]
  intro N p
  refine hasSum_le (fun i => ?_) ((Q_series K N p 2).mul_left 4) (Q_series K N p 0)
  obtain ⟨v,x,hv,hx,hv₀⟩ := real_filter K h N p 0 i
  have hh : ‖q K i‖ < 1/2 := below_half K (is_root K i)
  have hu : x^2 ≤ (1/2:ℝ)^2 := by
    rw [hx,Complex.norm_real,Real.norm_eq_abs] at hh
    exact (sq_le_sq.mpr (by simpa using hh.le : |x| ≤ |(1/2:ℝ)|))
  have he : filtered K N p 2 i = filtered K N p 0 i * q K i^2 := by
    simp only [filtered]; ring
  change 4 * (filtered K N p 2 i).re ≤ (filtered K N p 0 i).re
  rw [he,hx,hv,← ofReal_pow,← ofReal_mul,ofReal_re,ofReal_re]
  linarith only [mul_le_mul_of_nonneg_left hu hv₀]

end FieldTarget.NewtonReview.SquareTest
open FieldTarget.NewtonReview.SquareTest
#print axioms cap_cancels
#print axioms cap_lower
#print axioms cap_positive
#print axioms cap_of_field
