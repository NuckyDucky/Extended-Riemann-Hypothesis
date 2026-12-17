import SquareCarry
import LiuAverageField

/-! The same carry calculation for the actual Gaussian mass.
Keeping the split term on both sides of the inequality allows an exact
cancellation. To remove it we need an independent second estimate. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.Carry
open PrimeHorn.InnerPaint.Opening LiuPrime LiuDifference
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- This equivalence holds for each individual finite set and each error. -/
theorem retained_iff (P : Finset Nat.Primes) (δ T : ℝ) (i : ℕ) (E : ℝ) :
    (LiuAverage.mass K δ T i P - 1/2) * scale K ≤ E +
        theta * (1 / Module.finrank ℚ K - splitMass K P (term δ T i)) ↔
      total P (term δ T i) ≤ 1 + E := by
  rw [LiuAverage.mass,sub_mul,normalize,discrepancy]
  constructor <;> intro h <;> linarith only [h]

def fresh (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) : ℝ :=
  (1 / Module.finrank ℚ K - splitMass K P w) / 2

/-- When painting the actual discrepancy, Liu's second input is exactly
the centered nonsplit sum. The auxiliary diagonal is free. -/
theorem gaussian_increment (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) (C : ℝ) :
    let H := pencil (total P w - 1) (fresh K P w) C
    form H (base + mark 1) - form H (mark 1) =
      nonsplit K P w - (1 - 1 / Module.finrank ℚ K) := by
  dsimp only
  rw [increment,fresh]
  linarith only [partition K P w]

theorem gaussian_price (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) (C : ℝ) :
    let H := pencil (total P w - 1) (fresh K P w) C
    form H (base + theta • mark 1) - theta^2 * form H (mark 1) =
      discrepancy K P w := by
  dsimp only
  have h := carry_price (pencil (total P w - 1) (fresh K P w) C) base (mark 1) 1 theta 1
  rw [one_smul,(painted _ _ _ _).1,(painted _ _ _ _).2,fresh] at h
  rw [discrepancy,fresh]
  linarith only [h]

theorem gaussian_two_caps (P : Finset Nat.Primes) (w : Nat.Primes → ℝ) (C E : ℝ)
    (ht : total P w - 1 ≤ E)
    (hn : nonsplit K P w - (1 - 1 / Module.finrank ℚ K) ≤ E) :
    discrepancy K P w ≤ E := by
  let H := pencil (total P w - 1) (fresh K P w) C
  have h₀ : form H base ≤ E := by unfold H; rw [base_eq]; exact ht
  have h₁ : form H (base + mark 1) - form H (mark 1) ≤ E :=
    (gaussian_increment K P w C).trans_le hn
  have h := two_caps H base (mark 1) (a:=1) (b:=theta) (Z:=1)
    zero_le_one theta_range.1.le (by linarith only [theta_range.2]) h₀ h₁
  rw [one_smul] at h
  have h' := gaussian_price K P w C
  change form H (base + theta • mark 1) - theta^2 * form H (mark 1) =
    discrepancy K P w at h'
  linarith only [h,h']

/-- Algebraic example with total 1, split 1, degree 2, and auxiliary
diagonal 0. The two upper bounds alone do not enforce a minor sign.
This is a statement about real scalars, with no field realization claimed. -/
theorem distinct_caps :
    let H := pencil 0 (-1/4) 0
    form H base ≤ 0 ∧ form H (base + mark 1) - form H (mark 1) ≤ 0 ∧
      form H base * form H (mark 1) - ((jet H base (mark 1)).snd / 2)^2 < 0 := by
  dsimp only
  rw [base_eq,increment,(painted _ _ _ _).2]
  norm_num

end FieldTarget.NewtonReview.SquareTest.Carry
open FieldTarget.NewtonReview.SquareTest.Carry
#print axioms retained_iff
#print axioms gaussian_two_caps
#print axioms distinct_caps
