import OddNewtonConvolution

/-!
# An integer recurrence for the rational moments

The index n represents moment n+1. Multiplying by (2n+2)!
turns each interior convolution coefficient into a binomial coefficient.
-/
namespace SuperZeta.Moments
open Spectrum Finset
noncomputable section

def scaled (n : ℕ) : ℚ := ((2*(n+1)).factorial:ℚ) * traceCoeff 1 n

def coefficient (n : ℕ) : ℤ :=
  (-1:ℤ)^(n+1)*2^(2*n+1) - if n = 0 then 2 else 0

theorem coefficient_eq (n : ℕ) :
    (coefficient n:ℚ) = ((2*(n+1)).factorial:ℚ) * determinantCoeff 1 (n+1) := by
  have hf : ((2*(n+1)).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  by_cases hn : n = 0
  · subst n
    norm_num [coefficient,determinantCoeff,Nat.factorial]
  simp only [determinantCoeff,coefficient, Nat.succ_ne_zero,
    show n+1 ≠ 1 by omega,hn,ite_false,zero_add,sub_zero]
  push_cast
  rw [show 2*(n+1) = (2*n+1)+1 by omega] at *
  rw [pow_succ (2:ℚ) (2*n+1)]
  field_simp

def mult (n i : ℕ) : ℕ := (2*(n+1)).choose (2*(i+1))

theorem cross_term {n i : ℕ} (hi : i < n) :
    (mult n i:ℚ) * (coefficient i:ℚ) * scaled (n-(i+1)) =
    ((2*(n+1)).factorial:ℚ) * (determinantCoeff 1 (i+1)*traceCoeff 1 (n-(i+1))) := by
  have hb := Nat.choose_mul_factorial_mul_factorial
    (show 2*(i+1) ≤ 2*(n+1) by omega)
  rw [show 2*(n+1)-2*(i+1) = 2*(n-(i+1)+1) by omega] at hb
  have he : (mult n i:ℚ) * ((2*(i+1)).factorial:ℚ) * ((2*(n-(i+1)+1)).factorial:ℚ) =
      ((2*(n+1)).factorial:ℚ) := by unfold mult; exact_mod_cast hb
  rw [coefficient_eq,scaled,← he]
  ring

theorem scaled_convolution (n : ℕ) :
    scaled n + ∑ i ∈ range n, (mult n i:ℚ) * (coefficient i:ℚ) * scaled (n-(i+1)) =
    -((n:ℚ)+1)*(coefficient n:ℚ) := by
  have h := newton_convolution 1 n
  rw [sum_range_succ',show determinantCoeff 1 0 = 1 by norm_num [determinantCoeff,Nat.factorial],
    one_mul,Nat.sub_zero] at h
  have hi : ∑ i ∈ range n, (mult n i:ℚ) * (coefficient i:ℚ) * scaled (n-(i+1)) =
      ((2*(n+1)).factorial:ℚ) *
      ∑ i ∈ range n, determinantCoeff 1 (i+1)*traceCoeff 1 (n-(i+1)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ hi => cross_term (mem_range.mp hi))
  rw [hi,scaled,← mul_add,add_comm (traceCoeff 1 n),h,coefficient_eq]
  ring

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.coefficient_eq
#print axioms SuperZeta.Moments.cross_term
#print axioms SuperZeta.Moments.scaled_convolution
