import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Linarith

noncomputable section
namespace OrbWillans30
open scoped Real
open Nat Finset

def score (j : ℕ) : ℕ :=
  ⌊Real.cos (π * (((j-1).factorial + 1 : ℕ) / (j:ℝ))) ^ 2⌋₊

theorem detector (j : ℕ) (hj : 0 < j) :
    score j = if j = 1 ∨ j.Prime then 1 else 0 := by
  let a := (j-1).factorial + 1
  let t : ℝ := π * (a / (j:ℝ))
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hz : Real.sin t = 0 ↔ j ∣ a := by
    rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      have he : (n:ℝ) = (a:ℝ)/j := by
        apply mul_right_cancel₀ Real.pi_pos.ne'
        rw [hn]
        exact mul_comm _ _
      have hn' : 0 ≤ (n:ℝ) := by rw [he]; positivity
      refine ⟨n.toNat, ?_⟩
      have he' : (a:ℝ) = (j:ℝ) * (n.toNat:ℝ) := by
        have ht : ((n.toNat:ℕ):ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hn' : 0 ≤ n)
        rw [ht]
        nlinarith [(eq_div_iff hp.ne').mp he]
      exact_mod_cast he'
    · rintro ⟨k,hk⟩
      refine ⟨(k:ℤ),?_⟩
      unfold t
      rw [hk]
      push_cast
      field_simp
  have hw : j ∣ a ↔ j = 1 ∨ j.Prime := by
    by_cases h : j = 1
    · simp [h]
    · rw [or_iff_right h, Nat.prime_iff_fac_equiv_neg_one h, ← ZMod.natCast_eq_zero_iff]
      simp [a,eq_neg_iff_add_eq_zero]
  change ⌊Real.cos t ^ 2⌋₊ = _
  split_ifs with hs
  · have hs := (hz.trans hw).mpr hs
    have h : Real.cos t ^ 2 = 1 := by simpa [hs] using Real.sin_sq_add_cos_sq t
    simp [h]
  · have hs := mt (hz.trans hw).mp hs
    apply (Nat.floor_eq_iff (sq_nonneg _)).mpr
    rw [Nat.cast_zero,zero_add]
    exact ⟨sq_nonneg _, by linarith [sq_pos_of_ne_zero hs, Real.sin_sq_add_cos_sq t]⟩

theorem cumulative (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range m, score (j+1) = 1 + primeCounting m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sum_range_succ,detector _ (by omega)]
    rcases m with _ | m
    · simp [primeCounting,primeCounting',count_succ,Nat.not_prime_zero,Nat.not_prime_one]
    · rw [ih (by omega)]
      simp only [primeCounting,primeCounting',count_succ]
      simp [add_assoc]

theorem cutoff (n : ℕ) : nth Nat.Prime n ≤ 2^(n+1) := by
  induction n with
  | zero => simp [nth_prime_zero_eq_two]
  | succ n ih =>
    obtain ⟨q,hq,hl,hu⟩ := exists_prime_lt_and_le_two_mul _ (prime_nth_prime n).ne_zero
    apply ((nth_add_one_le_iff infinite_setOfPred_prime hq).mpr hl).trans
    rw [pow_succ _ (n+1)]
    exact hu.trans (by omega)

theorem term (n m : ℕ) :
    ⌊(((n+1 : ℕ) : ℝ) / ((1+primeCounting m : ℕ):ℝ)) ^ (((n+1 : ℕ):ℝ)⁻¹)⌋₊ =
      if m < nth Nat.Prime n then 1 else 0 := by
  let x := (((n+1:ℕ):ℝ) / ((1+primeCounting m : ℕ):ℝ))
  have hx : 0 < x := by unfold x; positivity
  have h : 1 ≤ x ↔ m < nth Nat.Prime n := by
    unfold x
    rw [one_le_div (by positivity), ← Nat.succ_le_iff, ← count_le_iff_le_nth infinite_setOfPred_prime]
    change _ ↔ primeCounting m ≤ n
    norm_cast
    omega
  have hn : 0 < ((n+1:ℕ):ℝ)⁻¹ := by positivity
  have ht : x ^ (((n+1:ℕ):ℝ)⁻¹) < 2 := by
    have hl : x < (2:ℝ)^(n+1) := by
      apply lt_of_le_of_lt (b := ((n+1:ℕ):ℝ))
      · exact div_le_self (by positivity) (by norm_cast; omega)
      · exact_mod_cast (Nat.lt_two_pow_self : n+1 < 2^(n+1))
    have hv := Real.rpow_lt_rpow hx.le hl hn
    rwa [Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ)≤2) (by omega : n+1 ≠ 0)] at hv
  apply (Nat.floor_eq_iff (Real.rpow_nonneg hx.le _)).mpr
  split_ifs with he
  · rw [Nat.cast_one,one_add_one_eq_two]
    exact ⟨Real.one_le_rpow (h.mpr he) hn.le,ht⟩
  · rw [Nat.cast_zero,zero_add]
    exact ⟨(Real.rpow_pos_of_pos hx _).le,Real.rpow_lt_one hx.le (lt_of_not_ge (mt h.mp he)) hn⟩

theorem willans (n : ℕ) :
    nth Nat.Prime n = 1 + ∑ m ∈ range (2^(n+1)),
      ⌊(((n+1 : ℕ) : ℝ) / ((1+primeCounting (m+1) : ℕ):ℝ)) ^ (((n+1 : ℕ):ℝ)⁻¹)⌋₊ := by
  simp_rw [term]
  rw [← sum_filter]
  have h : (range (2^(n+1))).filter (fun m => m+1 < nth Nat.Prime n) =
      range (nth Nat.Prime n - 1) := by
    ext m
    simp only [mem_filter,mem_range]
    have := cutoff n
    omega
  rw [h,sum_const,card_range,smul_eq_mul,mul_one]
  have := (prime_nth_prime n).pos
  omega

open Complex in
theorem phase (t : ℝ) :
    let r := exp ((t:ℂ)*I)
    ‖(r+r⁻¹)/2‖^2 = Real.cos t ^ 2 ∧
    (r/r⁻¹ = 1 ↔ Real.sin t = 0) := by
  dsimp only
  constructor
  · rw [← exp_neg,← neg_mul,← two_cos,mul_comm (2:ℂ),mul_div_cancel_right₀ _ (by norm_num),
      ← ofReal_cos,norm_real,Real.norm_eq_abs,sq_abs]
  · rw [div_eq_one_iff_eq (inv_ne_zero (exp_ne_zero _)),← exp_neg,← neg_mul,
      ← cos_add_sin_I,← cos_sub_sin_I]
    constructor
    · intro h
      have he := congrArg Complex.im h
      simp only [add_im,sub_im,mul_I_im,← ofReal_sin,ofReal_re] at he
      linarith
    · intro h
      rw [← ofReal_sin,h,ofReal_zero,zero_mul,add_zero,sub_zero]

#print axioms phase
#print axioms detector
#print axioms cumulative
#print axioms cutoff
#print axioms term
#print axioms willans
end OrbWillans30


