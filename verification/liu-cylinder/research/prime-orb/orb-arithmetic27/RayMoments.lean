import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! ## Finite sign tests by flipping one coordinate -/
noncomputable section
namespace OrbArithmetic.Sharp
open Finset
open scoped Classical
set_option maxHeartbeats 750000
variable {ι : Type}

def sgn (σ : ι → Bool) (i : ι) : ℝ := if σ i then 1 else -1

def flipAt (i : ι) (σ : ι → Bool) (j : ι) : Bool :=
  if j = i then !(σ j) else σ j

def revAt (i : ι) : (ι → Bool) ≃ (ι → Bool) :=
  (show Function.Involutive (flipAt i) from fun σ => by
    funext j
    by_cases e : j = i <;> simp [flipAt,e]).toPerm

lemma sgn_rev (σ : ι → Bool) (i : ι) : sgn (revAt i σ) i = -sgn σ i := by
  change sgn (flipAt i σ) i = _
  cases e : σ i <;> simp [sgn,flipAt,e]

lemma sgn_abs (σ : ι → Bool) (i : ι) : |sgn σ i| = 1 := by
  unfold sgn
  split <;> simp

variable [Fintype ι] (a : ι → ℝ)
def test (σ : ι → Bool) : ℝ := ∑ i, sgn σ i * a i
def energy : ℝ := ∑ i, (a i)^2

lemma test_rev (σ : ι → Bool) (i : ι) :
    test a (revAt i σ) = test a σ - 2 * sgn σ i * a i := by
  suffices test a σ - test a (revAt i σ) = 2 * sgn σ i * a i by linarith only [this]
  rw [test,test,← sum_sub_distrib,
    sum_eq_single i]
  · rw [sgn_rev]; ring
  · intro j _ hne
    change sgn σ j * a j - sgn (flipAt i σ) j * a j = 0
    simp [sgn,flipAt,hne]
  · simp

lemma moment_one (i : ι) :
    ∑ σ, sgn σ i * test a σ = (Fintype.card (ι → Bool):ℝ) * a i := by
  have eq := Equiv.sum_comp (revAt i) (fun σ => sgn σ i * test a σ)
  have h : ∑ σ, (sgn (revAt i σ) i * test a (revAt i σ) + sgn σ i * test a σ) =
      ∑ _σ : ι → Bool, 2 * a i := by
    refine sum_congr rfl fun σ _ => ?_
    rw [sgn_rev,test_rev]
    unfold sgn
    split <;> ring
  rw [sum_add_distrib,eq,sum_const,card_univ,nsmul_eq_mul] at h
  linarith only [h]

theorem moment_two :
    ∑ σ, (test a σ)^2 = (Fintype.card (ι → Bool):ℝ)*energy a := by
  calc
    _ = ∑ σ, ∑ i, a i * (sgn σ i * test a σ) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sq]
      conv_lhs => lhs; unfold test
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_comm,energy,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,moment_one]
      ring

lemma moment_three (i : ι) :
    ∑ σ, sgn σ i * test a σ ^ 3 =
    3*a i*((Fintype.card (ι → Bool):ℝ)*energy a) -
      2*(Fintype.card (ι → Bool):ℝ)*(a i)^3 := by
  have eq := Equiv.sum_comp (revAt i) (fun σ => sgn σ i * test a σ ^ 3)
  have h : ∑ σ, (sgn (revAt i σ) i * test a (revAt i σ)^3 + sgn σ i * test a σ^3) =
      ∑ σ, (6*a i*(test a σ)^2 - 12*(a i)^2*(sgn σ i*test a σ) + 8*(a i)^3) := by
    refine sum_congr rfl fun σ _ => ?_
    rw [sgn_rev,test_rev]
    unfold sgn
    split <;> ring
  rw [sum_add_distrib,eq,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    moment_two,moment_one,sum_const,card_univ,nsmul_eq_mul] at h
  linarith only [h]

theorem moment_four :
    ∑ σ, test a σ ^ 4 ≤ 3*(Fintype.card (ι → Bool):ℝ)*energy a ^ 2 := by
  calc
    _ = ∑ σ, ∑ i, a i * (sgn σ i * test a σ^3) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [show test a σ ^ 4 = (∑ i, sgn σ i * a i) * test a σ^3 from (by
        change test a σ ^ 4 = test a σ * test a σ^3
        ring),sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, (3*(Fintype.card (ι → Bool):ℝ)*energy a)*(a i)^2 := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum,moment_three]
      have h : 0 ≤ (Fintype.card (ι → Bool):ℝ)*(a i)^4 := by positivity
      linarith only [h]
    _ = _ := by rw [← mul_sum]; change _ * energy a = _; ring

theorem many_signs {L : ℝ} (big : 2*L^2 < energy a) :
    (Fintype.card (ι → Bool) : ℝ) ≤
      12*(∑ σ, if L < |test a σ| then (1:ℝ) else 0) := by
  have pos : 0 < energy a := lt_of_le_of_lt (by positivity) big
  have each (σ : ι → Bool) :
      12*energy a * test a σ^2 ≤ test a σ^4 + 6*energy a^2 +
        36*energy a^2*(if L < |test a σ| then (1:ℝ) else 0) := by
    split
    · linarith only [sq_nonneg ((test a σ)^2 - 6*energy a),sq_nonneg (energy a)]
    next le =>
      have sq : test a σ^2 ≤ L^2 := by
        rw [← sq_abs (test a σ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt le) _
      have hle : 2*test a σ^2 ≤ energy a := by linarith only [sq,big]
      linarith only [mul_le_mul_of_nonneg_left hle pos.le,show 0 ≤ test a σ^4 by positivity]
  have h := sum_le_sum (s := univ) (fun σ _ => each σ)
  rw [← mul_sum,moment_two,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show 0 < 3*energy a^2 by positivity)
  linarith only [h,moment_four a]

#print axioms moment_two
#print axioms moment_four
#print axioms many_signs
end OrbArithmetic.Sharp
