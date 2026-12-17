import SuperZeta.UnitSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A cosine check of the two rational endpoints

The first 48 terms of the cosine series give a lower bound and the
first 49 give an upper bound on [0,1]. I multiply each sum through by
96! times the 96th power of the denominator before comparing integers.
-/
namespace SuperZeta.UnitSpectrum
open Finset Filter Topology

private def lowerNum : ℕ :=
  739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246643969314326
private def upperNum : ℕ :=
  739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246644005011730

private def scale (b : ℕ) : ℕ := b^96 * Nat.factorial 96

private def numerator (a b : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => numerator a b n + (-1:ℤ)^n *
    ((a^(2*n) * b^(96-2*n) * (Nat.factorial 96 / Nat.factorial (2*n)) : ℕ) : ℤ)

private theorem lower_check :
    (lowerNum:ℤ) * scale (10^120) < numerator lowerNum (10^120) 48 * (10:ℤ)^120 := by
  decide +kernel

private theorem upper_check :
    numerator upperNum (10^120) 49 * (10:ℤ)^120 < (upperNum:ℤ) * scale (10^120) := by
  decide +kernel

noncomputable section
private def term (x : ℝ) (n : ℕ) := x^(2*n) / (Nat.factorial (2*n):ℝ)
private def partialCos (x : ℝ) (k : ℕ) := ∑ i ∈ range k, (-1:ℝ)^i * term x i

private theorem bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    partialCos x 48 ≤ Real.cos x ∧ Real.cos x ≤ partialCos x 49 := by
  have ha : Antitone (term x) := by
    intro i j hij
    unfold term
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hu (by omega : 2*i ≤ 2*j))
      (by exact_mod_cast Nat.factorial_pos (2*i))
      (by exact_mod_cast Nat.factorial_le (by omega : 2*i ≤ 2*j))
  have ht : Tendsto (partialCos x) atTop (𝓝 (Real.cos x)) := by
    change Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * term x i) atTop (𝓝 (Real.cos x))
    simpa only [term,mul_div_assoc] using (Real.hasSum_cos x).tendsto_sum_nat
  exact ⟨ha.alternating_series_le_tendsto ht 24,ha.tendsto_le_alternating_series ht 24⟩

private theorem numerator_spec (a b : ℕ) (hb : 0 < b) (k : ℕ) (hk : k ≤ 49) :
    (numerator a b k : ℝ) = partialCos (a / (b:ℝ)) k * scale b := by
  induction k with
  | zero => simp [numerator,partialCos]
  | succ n ih =>
    have hn : 2*n ≤ 96 := by omega
    have hnz : (Nat.factorial (2*n):ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    have hp : 0 < (b:ℝ) := by exact_mod_cast hb
    rw [numerator,Int.cast_add,ih (by omega)]
    unfold partialCos
    rw [sum_range_succ,add_mul,add_right_inj]
    unfold term scale
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_div
      (Nat.factorial_dvd_factorial hn) hnz]
    push_cast
    rw [div_pow,show (b:ℝ)^96 = (b:ℝ)^(96-2*n) * (b:ℝ)^(2*n) by
      rw [← pow_add,Nat.sub_add_cancel hn]]
    field_simp

private theorem scale_pos (b : ℕ) (hb : 0 < b) : 0 < (scale b:ℝ) := by
  exact_mod_cast Nat.mul_pos (pow_pos hb _) (Nat.factorial_pos _)

set_option maxRecDepth 4096 in
private theorem bracket (a b c : ℕ) (hb : 0 < b) (ha : a ≤ b) (hc : c ≤ b)
    (hl : (a:ℤ) * scale b < numerator a b 48 * b)
    (hu : numerator c b 49 * b < (c:ℤ) * scale b) :
    a / (b:ℝ) < dottie ∧ dottie < c / (b:ℝ) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hlo : (a:ℝ) / b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast ha)
  have hup : (c:ℝ) / b ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hc)
  have h₁ : (a:ℝ) / b < partialCos (a / (b:ℝ)) 48 := by
    have h : (a:ℝ) * scale b < (numerator a b 48:ℝ) * b := by exact_mod_cast hl
    rw [numerator_spec a b hb _ (by decide),mul_right_comm] at h
    exact (div_lt_iff₀ hp).mpr (lt_of_mul_lt_mul_right h (scale_pos b hb).le)
  have h₂ : partialCos (c / (b:ℝ)) 49 < (c:ℝ) / b := by
    have h : (numerator c b 49:ℝ) * b < (c:ℝ) * scale b := by exact_mod_cast hu
    rw [numerator_spec c b hb _ (by decide),mul_right_comm] at h
    exact (lt_div_iff₀ hp).mpr (lt_of_mul_lt_mul_right h (scale_pos b hb).le)
  obtain ⟨⟨hd,hπ⟩,he⟩ := dottie_spec
  constructor
  · by_contra! h
    have hlt := h₁.trans_le (bounds (by positivity) hlo).1
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hd.le (hlo.trans (by linarith [Real.pi_gt_three])) h
    exact hlt.not_ge (hcos.trans (he.symm.le.trans h))
  · by_contra! h
    have hlt := (bounds (by positivity) hup).2.trans_lt h₂
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ (c:ℝ) / b)
      (by linarith [Real.pi_pos] : dottie ≤ Real.pi) h
    exact hlt.not_ge (h.trans (he.le.trans hcos))

theorem dottie_interval_120 :
    (739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246643969314326:ℝ) / 10^120
      < dottie ∧ dottie <
    (739085133215160641655312087673873404013411758900757464965680635773284654883547594599376106931766531849801246644005011730:ℝ) / 10^120 := by
  have h := bracket lowerNum (10^120) upperNum (by decide) (by decide) (by decide)
    lower_check upper_check
  simpa only [lowerNum,upperNum,Nat.cast_pow,Nat.cast_ofNat] using h

end
end SuperZeta.UnitSpectrum
#print axioms SuperZeta.UnitSpectrum.dottie_interval_120
