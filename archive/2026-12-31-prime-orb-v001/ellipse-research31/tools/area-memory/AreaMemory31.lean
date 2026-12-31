import TiltRead31

noncomputable section
namespace E31.PairedArea
open Finset S3Windows
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open Scott.EllipseLog (weighted)

def rowTwo (b : Bool) (n : ℕ) : ℝ :=
  ∑ z ∈ n.divisorsAntidiagonal, invCoeff b z.1 * coeff b z.2 * (Real.log z.2)^2

theorem splitTwo (θ : ℝ) (n : ℕ) :
    M θ n 2 = rowTwo false n - θ * rowTwo true n := by
  simp only [M,c,rowTwo,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

theorem rowTwo_power (b : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    rowTwo b (p^j) =
      ∑ i ∈ Finset.range (j+1), localInv b p i * coeff b (p^(j-i)) *
        (((j-i : ℕ) : ℝ) * Real.log p)^2 := by
  rw [rowTwo, Nat.sum_divisorsAntidiagonal
      (fun d k => invCoeff b d * coeff b k * (Real.log k)^2), Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hd : p^j / p^i = p^(j-i) := by
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hij,pow_add]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos i)
  rw [hd, inv_power b hp, Nat.cast_pow, Real.log_pow]

theorem rowTwo_back (b : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    rowTwo b (p^(j+2)) =
      (2*(j:ℝ)+1) * Λ b (p^(j+2)) * Real.log p +
      2 * coeff b (p^(j+2)) * (Real.log p)^2 := by
  rw [rowTwo_power b hp, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ', Λ, EllipseInverse30.two_back b hp]
  simp only [localInv, zero_mul, Finset.sum_const_zero, Nat.add_sub_cancel,
    show j+2-1 = j+1 by omega, Nat.sub_zero]
  rw [recurrence b hp j]
  push_cast
  ring

theorem rowTwo_23 (b : Bool) (k : ℕ) :
    rowTwo b (23^(k+1)) = (2*(k:ℝ)+1)*(Real.log 23)^2 := by
  have hp : Nat.Prime 23 := by decide
  cases k with
  | zero =>
    rw [rowTwo_power b hp]
    simp [Finset.sum_range_succ, localInv, show coeff b 23 = 1 by simpa using at_ramified b 1]
  | succ k =>
    rw [rowTwo_back b hp k, Λ, EllipseInverse30.at_23, at_ramified]
    push_cast
    ring

theorem second_23 (θ : ℝ) (k : ℕ) :
    M θ (23^(k+1)) 2 = (1-θ)*(2*(k:ℝ)+1)*(Real.log 23)^2 := by
  rw [splitTwo,rowTwo_23,rowTwo_23]
  ring

theorem prime_lam (b : Bool) {p : ℕ} (hp : p.Prime) :
    Λ b p = coeff b p * Real.log p := by
  simpa [Λ] using EllipseInverse30.weighted_first b hp

theorem sixth_rows {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    (∀ b, Λ b (p^6) = 2*Real.log p) ∧
    coeff false (p^6) = 1 + 3*coeff false p ∧
    coeff true (p^6) = 1 + coeff false p + 2*coeff true p := by
  obtain ⟨g,hg⟩ := regular hp h
  refine ⟨?_,?_⟩
  · intro b
    have h6 : baseAt g 6 = e := by
      rcases joint_values g with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩ <;>
        norm_num [baseAt,he,mirrorAt,turnAt]
    cases b
    · rw [Λ, EllipseInverse30.mass_log hp hg 5]
      norm_num [h6,parity,e]
    · rw [Λ, EllipseInverse30.regular_log hp hg 5]
      norm_num [h6,paint,e]
  · rw [(at_regular hp hg 6).1,(at_regular hp hg 6).2,
      (first_regular hp hg).1,(first_regular hp hg).2]
    rcases joint_values g with ⟨he,hm⟩|⟨he,hm⟩|⟨he,hm⟩ <;>
      norm_num [heightAt,traceAt,wheel,alternate,he,hm]

theorem sixth_first (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M θ (p^6) 1 = 2*(1-θ)*Real.log p := by
  rw [first, delta, (sixth_rows hp h).1, (sixth_rows hp h).1]
  ring

theorem sixth_det (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    det θ (p^6) = -(2*(1-θ)*Real.log p)^2 := by
  rw [det, zeroth, ArithmeticFunction.one_apply_ne (one_lt_pow₀ hp.one_lt
    (by decide : (6:ℕ) ≠ 0)).ne', sixth_first θ hp h]
  ring

theorem sixth_second (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M θ (p^6) 2 = 20*(1-θ)*(Real.log p)^2 +
      12 * Real.log p * ((1-θ)*I p + 2*T p) := by
  obtain ⟨hl,hm,hs⟩ := sixth_rows hp h
  rw [splitTwo, rowTwo_back false hp 4, rowTwo_back true hp 4]
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
  rw [hl,hl,hm,hs,I,T,prime_lam false hp,prime_lam true hp]
  ring

theorem sixth_memory {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M (-1) (p^6) 2 = 40*(Real.log p)^2 +
      8*Real.log p * Real.sqrt (negArea (-1/2) p) := by
  rw [sixth_second (-1) hp h, tilt_read (-1/2) (by norm_num) (by norm_num), I, T]
  ring

end E31.PairedArea

#print axioms E31.PairedArea.splitTwo
#print axioms E31.PairedArea.rowTwo_power
#print axioms E31.PairedArea.rowTwo_back
#print axioms E31.PairedArea.rowTwo_23
#print axioms E31.PairedArea.second_23
#print axioms E31.PairedArea.prime_lam
#print axioms E31.PairedArea.sixth_rows
#print axioms E31.PairedArea.sixth_first
#print axioms E31.PairedArea.sixth_det
#print axioms E31.PairedArea.sixth_second
#print axioms E31.PairedArea.sixth_memory
