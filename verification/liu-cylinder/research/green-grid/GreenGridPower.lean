import GreenGridTail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A power saving on just the sampled cells telescopes, without a
factor of log n, even at the boundary exponent. -/
noncomputable section
namespace GreenGrid
open Real Finset FieldTarget GreenWordWeight
open scoped Classical

theorem power_step {x y ε : ℝ} (hx : 0 < x) (hyx : y ≤ x)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ε * y * (x^ε / x) ≤ x^ε - (x-y)^ε := by
  have hs : -1 ≤ -y / x := by rw [le_div_iff₀ hx]; linarith
  have h := rpow_one_add_le_one_add_mul_self hs he he'
  have heq : x-y = x * (1 + -y / x) := by field_simp; ring
  rw [heq, Real.mul_rpow hx.le (by linarith : 0 ≤ 1 + -y/x)]
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le ε)
  rw [show x^ε * (1 + ε * (-y / x)) = x^ε - ε*y*(x^ε/x) by ring] at H
  exact le_sub_comm.mpr H

theorem cell_step {n i : ℕ} {C ε f : ℝ} (hn : 0 < n) (hi : n ≤ i)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : f ≤ C * (i:ℝ)^(1/2+ε)) :
    ε * n * (width i * max f 0) ≤ C * ((i:ℝ)^ε - ((i-n:ℕ):ℝ)^ε) := by
  have hi' := hn.trans_le hi
  have hp : 0 < (i:ℝ) := Nat.cast_pos.mpr hi'
  have hw := cap_nonneg hi' i
  rw [cap,max_self] at hw
  have hr := root_pos hi'
  have hf' := mul_le_mul_of_nonneg_left (max_le hf (by positivity)) hw
  rw [Real.rpow_add hp, ← Real.sqrt_eq_rpow] at hf'
  have step : width i * max f 0 ≤ C * ((i:ℝ)^ε / i) := by
    refine hf'.trans ?_
    change width i * (C * (root i * (i:ℝ)^ε)) ≤ _
    rw [← mul_div_assoc, le_div_iff₀ hp]
    have h := mul_le_mul_of_nonneg_right (GreenWordWeight.first hi')
      (by positivity : 0 ≤ C * root i * (i:ℝ)^ε)
    rw [show 1 / root i * (C * root i * (i:ℝ)^ε) = C * (i:ℝ)^ε by field_simp] at h
    linarith only [h]
  rw [Nat.cast_sub hi]
  refine (mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ ε * (n:ℝ))).trans ?_
  rw [show ε * n * (C * ((i:ℝ)^ε / i)) = C * (ε*n*((i:ℝ)^ε / i)) by ring]
  exact mul_le_mul_of_nonneg_left
    (power_step hp (Nat.cast_le.mpr hi) he.le he') hC

/-- Only the scores in S must satisfy the one-sided bound. -/
theorem power_sum {n q : ℕ} {C ε : ℝ} (hn : 0 < n)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε ≤ 1)
    (S : Finset ℕ) (hs : ∀ i ∈ S, n ≤ i ∧ i ≤ n*q ∧ n ∣ i)
    (f : ℕ → ℝ) (hf : ∀ i ∈ S, f i ≤ C * (i:ℝ)^(1/2+ε)) :
    ε * n * (∑ i ∈ S, width i * max (f i) 0) ≤ C * ((n*q:ℕ):ℝ)^ε := by
  let φ (i : ℕ) := (i:ℝ)^ε
  let A := (range q).image (fun k => n*(k+1))
  have sub : S ⊆ A := by
    intro i hi
    obtain ⟨hl,hu,k,hk⟩ := hs i hi
    subst i
    have hk := le_of_mul_le_mul_left hu hn
    cases k with
    | zero => simp at hl; omega
    | succ k => exact mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
  have inj : Set.InjOn (fun k => n*(k+1)) ↑(range q) := by
    intro a _ b _ hab
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hn hab)
  rw [mul_sum]
  refine (sum_le_sum (s := S) fun i hi =>
    cell_step hn (hs i hi).1 hC he he' (hf i hi)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  have nn (i : ℕ) : 0 ≤ φ i - φ (i-n) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.sub_le i n)) he.le)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)).trans ?_
  change (∑ i ∈ A, (φ i - φ (i-n))) ≤ φ (n*q)
  unfold A
  rw [sum_image inj]
  simp_rw [show ∀ k : ℕ, n*(k+1)-n = n*k from fun k => by rw [Nat.mul_succ,Nat.add_sub_cancel]]
  rw [sum_range_sub (fun k => φ (n*k))]
  exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem tail_power (F : Type) [Field F] [NumberField F] {n r : ℕ} {C ε : ℝ}
    (hn : 0 < n) (hr : 1 ≤ r) (hC : 0 ≤ C) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : ∀ i ∈ (Ico (n^2) (n^r)).filter (fun i => i%n = 0),
      centeredSplitPrimeCellScore F i ≤ C * (i:ℝ)^(1/2+ε)) :
    tail F n r ≤ C/ε * (n:ℝ)^((r:ℝ)*ε-1) := by
  have hpow : n * n^(r-1) = n^r := by
    rw [← pow_succ',Nat.sub_add_cancel hr]
  have h := power_sum (q := n^(r-1)) hn hC he he' _ (by
    intro i hi
    obtain ⟨h,hdiv⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    rw [hpow]
    exact ⟨(show n ≤ n^2 by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 2)).trans h₁,
      h₂.le, Nat.dvd_of_mod_eq_zero hdiv⟩) _ hf
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [hpow,Nat.cast_pow,← Real.rpow_natCast_mul hp.le] at h
  rw [Real.rpow_sub_one hp.ne']
  unfold tail
  field_simp
  rw [mul_comm ε (r:ℝ)]
  linarith only [h]

#print axioms power_step
#print axioms cell_step
#print axioms power_sum
#print axioms tail_power
end GreenGrid
