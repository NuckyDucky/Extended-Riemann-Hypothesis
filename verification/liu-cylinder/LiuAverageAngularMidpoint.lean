import LiuAverageAngularGate

noncomputable section
namespace FieldTarget.LiuAverage.Angular
open Finset Real

def code (B : ℕ) (z : Point) := min (2^B - 1) (2^B * U z / (N z)^2)

theorem code_lt (B : ℕ) (z : Point) : code B z < 2^B :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by positivity) (by decide))

def cosine (z : Point) : ℝ := 2 * (U z : ℝ) / (N z : ℝ)^2 - 1

def midpoint (B : ℕ) (z : Point) : ℝ := (2 * (code B z : ℝ) + 1) / 2^B - 1

theorem cosine_re {z : Point} (ha : z.2 ≤ z.1) (hn : 0 < N z) :
    cosine z = ((((z.1:ℂ) + (z.2:ℂ)*Complex.I)^4) / ((N z:ℂ)^2)).re := by
  have h : (0:ℝ) < N z := by exact_mod_cast hn
  have hsq : z.2^2 ≤ z.1^2 := Nat.pow_le_pow_left ha _
  rw [cosine,U,Nat.cast_pow,Nat.cast_sub hsq,Nat.cast_pow,Nat.cast_pow,
    ← Complex.ofReal_natCast (N z),← Complex.ofReal_pow,Complex.div_ofReal_re]
  field_simp
  simp only [N,Nat.cast_add,Nat.cast_mul,show (4:ℕ) = 2+2 by decide,pow_add,
    sq,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.natCast_re,Complex.natCast_im,Complex.I_re,Complex.I_im]
  ring

theorem code_bracket (B : ℕ) {z : Point} (hn : 0 < N z) :
    code B z * N z ^ 2 ≤ 2^B * U z ∧
    2^B * U z ≤ (code B z + 1) * N z ^ 2 := by
  constructor
  · exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  · rw [code]
    rcases le_total (2^B-1) (2^B*U z/N z^2) with h|h
    · rw [min_eq_left h, Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))]
      exact Nat.mul_le_mul_left _ (U_le z)
    · rw [min_eq_right h,mul_comm (_+1)]
      exact (Nat.lt_mul_div_succ _ (by positivity)).le

theorem midpoint_error (B : ℕ) {z : Point} (hn : 0 < N z) :
    |midpoint B z - cosine z| ≤ 1/2^B := by
  have hn' : (0:ℝ) < N z := by exact_mod_cast hn
  have hl : (code B z:ℝ) * (N z:ℝ)^2 ≤ 2^B * (U z:ℝ) := by
    exact_mod_cast (code_bracket B hn).1
  have hu : 2^B * (U z:ℝ) ≤ ((code B z:ℝ)+1) * (N z:ℝ)^2 := by
    exact_mod_cast (code_bracket B hn).2
  rw [midpoint,cosine,abs_le]
  constructor <;> field_simp <;> linarith

def signed (B X M p : ℕ) : ℝ :=
  (∑ j ∈ range B, (2:ℝ)^j *
    (((gate X M (fun z => digit (code B z) j = 1)).factorization p : ℝ) -
    ((gate X M (fun z => ¬ digit (code B z) j = 1)).factorization p : ℝ))) / 2^B

theorem geometric (B : ℕ) : (∑ j ∈ range B, (2:ℝ)^j) = 2^B - 1 := by
  induction B with
  | zero => simp
  | succ b ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem signed_at {X M p : ℕ} {z : Point} (hp : p.Prime) (hz : z ∈ annulus X)
    (hn : N z = p) (B : ℕ) :
    signed B X M p = if p ∣ M then midpoint B z else 0 := by
  by_cases h : p ∣ M
  · rw [ite_eq_left h,signed]
    have he : (∑ j ∈ range B, (2:ℝ)^j *
        (((gate X M (fun w => digit (code B w) j = 1)).factorization p : ℝ) -
        ((gate X M (fun w => ¬ digit (code B w) j = 1)).factorization p : ℝ))) =
        2 * (readBits X M p B (code B) : ℝ) - ∑ j ∈ range B, (2:ℝ)^j := by
      unfold readBits
      push_cast
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      simp only [gate_factor _ _ _ hp, mask_at hp _ hz hn,h,true_and]
      by_cases hd : digit (code B z) j = 1 <;> simp [hd]
      ring
    rw [he, readBits_eq hp hz hn _ (code_lt B z),ite_eq_left h,geometric,midpoint]
    field_simp
    ring
  · simp [signed,gate_factor _ _ _ hp,h]

theorem signed_inert {X M p : ℕ} (hp : p.Prime) (hi : p%4=3) (B : ℕ) :
    signed B X M p = 0 := by
  simp [signed,gate_factor _ _ _ hp,inert hp hi]

theorem weighted_height (X M B : ℕ) :
    (∑ j ∈ range B, (2:ℝ)^j *
      (log (gate X M (fun z => digit (code B z) j = 1) : ℝ) +
       log (gate X M (fun z => ¬ digit (code B z) j = 1) : ℝ))) / 2^B ≤
      (1-1/2^B) * (X * log 4) := by
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (complementary_height X M (fun z => digit (code B z) j = 1)) (by positivity)))
    (by positivity)) ?_
  rw [← sum_mul,geometric]
  apply le_of_eq
  field_simp

end FieldTarget.LiuAverage.Angular
end
#print axioms FieldTarget.LiuAverage.Angular.cosine_re
#print axioms FieldTarget.LiuAverage.Angular.midpoint_error
#print axioms FieldTarget.LiuAverage.Angular.signed_at
#print axioms FieldTarget.LiuAverage.Angular.signed_inert
#print axioms FieldTarget.LiuAverage.Angular.weighted_height
