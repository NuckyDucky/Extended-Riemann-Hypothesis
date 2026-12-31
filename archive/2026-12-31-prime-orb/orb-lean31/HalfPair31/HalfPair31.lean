import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace PrimeOrb.HalfPair31
open Polynomial Finset

def P {ι : Type*} (s : Finset ι) (z : ι → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (X - C (z i))

variable {ι : Type*} [DecidableEq ι]

private lemma erase_factor {s : Finset ι} (z : ι → ℂ) {i : ι} (hi : i ∈ s) :
    (X - C (z i)) * P (s.erase i) z = P s z :=
  Finset.mul_prod_erase s (fun j => X - C (z j)) hi

private lemma dx (s : Finset ι) (z : ι → ℂ) :
    derivative (P s z) = ∑ j ∈ s, P (s.erase j) z := by
  unfold P
  rw [derivative_prod_finset]
  simp

private lemma euler (Q : ℂ[X]) (d : ℕ) :
    (X * derivative Q).coeff d = (d:ℂ) * Q.coeff d := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- The unbalanced formula, with an arbitrary offset a. -/
theorem weighted (s : Finset ι) (z : ι → ℂ) (a : ℂ) (d : ℕ) :
    (∑ j ∈ s, (a+z j) * (P (s.erase j) z).coeff d) =
      a * ((P s z).coeff (d+1) * (d+1)) +
      (d:ℂ) * (P s z).coeff d - s.card * (P s z).coeff d := by
  have h : (∑ j ∈ s, C (a+z j) * P (s.erase j) z) =
      (C a + X) * derivative (P s z) - ∑ _j ∈ s, P s z := by
    rw [dx,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← erase_factor z hj,map_add]
    ring
  have hc := congrArg (fun Q : ℂ[X] => Q.coeff d) h
  simp only [finsetSum_coeff,coeff_C_mul,coeff_sub,add_mul,coeff_add,euler,
    coeff_derivative] at hc
  simpa only [Finset.sum_const,nsmul_eq_mul,add_mul] using hc

theorem half_pair {s : Finset ι} (z : ι → ℂ) {d : ℕ} {i : ι}
    (hs : s.card = 2*(d+1)) (hi : i ∈ s) :
    ((d:ℂ)+1) * (P s z).coeff (d+1) =
      - ∑ j ∈ s.erase i, (z i+z j) * (P ((s.erase i).erase j) z).coeff d := by
  have hc : (s.erase i).card = 2*d+1 := by
    rw [Finset.card_erase_of_mem hi,hs]
    omega
  rw [weighted,hc,← erase_factor z hi,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]
  push_cast
  ring

#print axioms weighted
#print axioms half_pair
end PrimeOrb.HalfPair31
end

