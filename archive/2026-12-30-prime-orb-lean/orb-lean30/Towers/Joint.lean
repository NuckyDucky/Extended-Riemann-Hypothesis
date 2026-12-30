import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Choose
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Exp

namespace OrbTowers30
open Finset

noncomputable def ell (n : ℕ) := (n+1)/2 + if n%2 = 1 then multiplicity 2 (n/2) else 0

lemma ev (n : ℕ) : ell (2*n) = n := by
  unfold ell
  rw [ite_eq_right (by omega)]
  omega

lemma od (n : ℕ) : ell (2*n+1) = n+1 + multiplicity 2 n := by
  unfold ell
  rw [ite_eq_left (by omega), show (2*n+1)/2 = n by omega]
  omega

lemma choose_gain {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    ell (n+1) ≤ multiplicity 2 (n.choose k) + ell k + ell (n-k+1) := by
  by_cases ho : n%2 = 1
  · unfold ell
    rw [ite_eq_right (by omega : ¬ (n+1)%2=1)]
    omega
  let m := n/2
  have he : n = 2*m := by unfold m; omega
  have hpos := Nat.choose_pos (Nat.le_of_lt hkn)
  rw [he,od]
  by_cases hodd : k%2 = 1
  · have hid := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at hid
    have hd : 2^multiplicity 2 m ∣ n.choose k * k :=
      dvd_trans (pow_multiplicity_dvd 2 m)
        (dvd_trans (by rw [he]; exact dvd_mul_left _ _ : m ∣ n) (by rw [← hid]; exact dvd_mul_right _ _))
    have hf : FiniteMultiplicity 2 (n.choose k * k) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide,Nat.mul_pos hpos (by omega)⟩
    have hm := hf.le_multiplicity_of_pow_dvd hd
    rw [multiplicity_mul Nat.prime_two.prime hf, multiplicity_eq_zero_of_not_dvd
      (by omega : ¬ 2 ∣ k)] at hm
    rw [← he]
    unfold ell
    omega
  · let q := (n-k)/2
    have hq : n-k = 2*q := by unfold q; omega
    have hid := Nat.choose_mul_succ_eq (n-1) k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hq] at hid
    have h' : m ∣ n.choose k * q := by
      refine ⟨(n-1).choose k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc
        _ = n.choose k * (2*q) := by ring
        _ = _ := by
          rw [← hid]
          conv_lhs => rhs; rw [he]
          ring
    have hf : FiniteMultiplicity 2 (n.choose k * q) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide,Nat.mul_pos hpos (by omega)⟩
    have hm := hf.le_multiplicity_of_pow_dvd (dvd_trans (pow_multiplicity_dvd 2 m) h')
    rw [multiplicity_mul Nat.prime_two.prime hf] at hm
    rw [← he,hq,od]
    unfold ell
    omega

lemma bounds {n : ℕ} (hn : 1 ≤ n) :
    ell (n+1) ≤ n ∧ ell (n+1) ≤ multiplicity 2 n + ell n := by
  by_cases ho : n%2 = 1
  · unfold ell
    rw [ite_eq_right (by omega : ¬(n+1)%2=1)]
    omega
  let m := n/2
  have he : n=2*m := by unfold m; omega
  have hm : 0 < m := by omega
  have hv := lt_of_lt_of_le (Nat.lt_two_pow_self : multiplicity 2 m < 2^multiplicity 2 m)
    (Nat.le_of_dvd hm (pow_multiplicity_dvd 2 m))
  have hf : FiniteMultiplicity 2 (2*m) := Nat.finiteMultiplicity_iff.mpr ⟨by decide,by omega⟩
  have h1 := multiplicity_pow_self_of_prime Nat.prime_two.prime 1
  rw [pow_one] at h1
  rw [he,od,ev,multiplicity_mul Nat.prime_two.prime hf,h1]
  omega

variable {A : Type*} [CommRing A]

lemma vcast (k : ℕ) : (2:A)^multiplicity 2 k ∣ (k:A) := by
  obtain ⟨u,hu⟩ := pow_multiplicity_dvd 2 k
  exact ⟨u, by simpa using congrArg (Nat.cast : ℕ → A) hu⟩

/-- The exponential coefficient recurrence (Quantization-tau), with the empty sum
at n=1. This divisibility result works in every commutative ring. -/
theorem fold_floor (a : A) (τ : ℕ → A) (h0 : τ 0 = 0) (h1 : τ 1 = 0)
    (h : ∀ n : ℕ, 1 ≤ n → τ (n+1) = 2^n * a^(n-1) - (n:A) * τ n -
      ∑ k ∈ Ico 2 n, (n.choose k : A) * τ k * τ (n-k+1))
    (j : ℕ) : (2:A)^ell j ∣ τ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [h0]; exact dvd_zero _
    | succ n =>
      by_cases hn : 1 ≤ n
      · rw [h n hn]
        apply dvd_sub
        · apply dvd_sub
          · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (bounds hn).1) _
          · apply dvd_trans (pow_dvd_pow _ (bounds hn).2)
            rw [pow_add]
            exact mul_dvd_mul (vcast _) (ih n (by omega))
        · apply Finset.dvd_sum
          intro k hk
          obtain ⟨ha,hb⟩ := mem_Ico.mp hk
          apply dvd_trans (pow_dvd_pow _ (choose_gain (by omega) ha hb))
          rw [pow_add,pow_add]
          exact mul_dvd_mul (mul_dvd_mul (vcast _) (ih k (by omega))) (ih (n-k+1) (by omega))
      · rw [show n=0 by omega,h1]
        exact dvd_zero _


/-- Termination step in the binary residue argument. Inputs for m<8 are precisely
the trailing zero entries in the two rows of the paper's finite table. -/
theorem residue_tail (e o : ℕ → A)
    (he : ∀ m, 4 ≤ m → m < 8 → e m = 0)
    (ho : ∀ m, 5 ≤ m → m < 8 → o m = 0)
    (er : ∀ m : ℕ, 8 ≤ m → e m = (if 2 ∣ m then o (m-1) else 0) +
      ∑ r ∈ Ico 1 m, ((m-1).choose r : A) * e r * e (m-r))
    (orr : ∀ m : ℕ, 8 ≤ m → o m = e m +
      ∑ r ∈ Ico 1 m, ((m-1).choose r : A) * e r * o (m-r))
    (m : ℕ) : (4 ≤ m → e m = 0) ∧ (5 ≤ m → o m = 0) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 8
    · exact ⟨fun hr => he m hr h, fun hr => ho m hr h⟩
    have hm : 8 ≤ m := by omega
    have hem : e m = 0 := by
      rw [er m hm, (ih (m-1) (by omega)).2 (by omega), ite_self, zero_add]
      apply sum_eq_zero
      intro r hr
      obtain ⟨ha,hb⟩ := mem_Ico.mp hr
      by_cases hk : 4 ≤ r
      · rw [(ih r hb).1 hk, mul_zero, zero_mul]
      · rw [(ih (m-r) (by omega)).1 (by omega), mul_zero]
    refine ⟨fun _ => hem, fun _ => ?_⟩
    rw [orr m hm,hem,zero_add]
    apply sum_eq_zero
    intro r hr
    obtain ⟨ha,hb⟩ := mem_Ico.mp hr
    by_cases hk : 4 ≤ r
    · rw [(ih r hb).1 hk, mul_zero, zero_mul]
    · rw [(ih (m-r) (by omega)).2 (by omega), mul_zero]

#print axioms residue_tail

#print axioms fold_floor
end OrbTowers30

namespace OrbTowers30
section Seeds
open Finset
variable {A : Type*} [CommRing A]
variable (a : A) (τ : ℕ → A) (h1 : τ 1 = 0)
    (h : ∀ n : ℕ, 1 ≤ n → τ (n+1) = 2^n * a^(n-1) - (n:A) * τ n -
      ∑ k ∈ Ico 2 n, (n.choose k : A) * τ k * τ (n-k+1))

include h1 h
set_option maxHeartbeats 2000000

lemma seed2 : τ 2 = 2 := by
  rw [h 1 (by decide), show Ico 2 1 = ∅ by decide]
  norm_num [h1] 

lemma seed3 : τ 3 = -4 + 4 * a^1 := by
  rw [h 2 (by decide), show Ico 2 2 = ∅ by decide]
  norm_num [seed2 a τ h1 h] 
  ring

lemma seed4 : τ 4 = -12 * a^1 + 8 * a^2 := by
  rw [h 3 (by decide), show Ico 2 3 = {2} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, show Nat.choose 3 2 = 3 by decide] 
  ring

lemma seed5 : τ 5 = 80 - 32 * a^1 - 32 * a^2 + 16 * a^3 := by
  rw [h 4 (by decide), show Ico 2 4 = {2, 3} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide] 
  ring

lemma seed6 : τ 6 = -560 + 840 * a^1 - 240 * a^2 - 80 * a^3 + 32 * a^4 := by
  rw [h 5 (by decide), show Ico 2 5 = {2, 3, 4} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide, show Nat.choose 5 4 = 5 by decide] 
  ring

lemma seed7 : τ 7 = -5376 * a^1 + 5584 * a^2 - 1312 * a^3 - 192 * a^4 + 64 * a^5 := by
  rw [h 6 (by decide), show Ico 2 6 = {2, 3, 4, 5} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 5 = 6 by decide] 
  ring

lemma seed8 : τ 8 = 49280 - 34496 * a^1 - 30688 * a^2 + 31136 * a^3 - 6272 * a^4 - 448 * a^5 + 128 * a^6 := by
  rw [h 7 (by decide), show Ico 2 7 = {2, 3, 4, 5, 6} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide, show Nat.choose 7 4 = 35 by decide, show Nat.choose 7 5 = 21 by decide, show Nat.choose 7 6 = 7 by decide] 
  ring

lemma seed9 : τ 9 = -582400 + 1254400 * a^1 - 648448 * a^2 - 116992 * a^3 + 158080 * a^4 - 27904 * a^5 - 1024 * a^6 + 256 * a^7 := by
  rw [h 8 (by decide), show Ico 2 8 = {2, 3, 4, 5, 6, 7} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, seed8 a τ h1 h, show Nat.choose 8 2 = 28 by decide, show Nat.choose 8 3 = 56 by decide, show Nat.choose 8 4 = 70 by decide, show Nat.choose 8 5 = 56 by decide, show Nat.choose 8 6 = 28 by decide, show Nat.choose 8 7 = 8 by decide] 
  ring

lemma seed10 : τ 10 = -11531520 * a^1 + 17432448 * a^2 - 7656000 * a^3 - 119040 * a^4 + 758400 * a^5 - 119040 * a^6 - 2304 * a^7 + 512 * a^8 := by
  rw [h 9 (by decide), show Ico 2 9 = {2, 3, 4, 5, 6, 7, 8} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, seed8 a τ h1 h, seed9 a τ h1 h, show Nat.choose 9 2 = 36 by decide, show Nat.choose 9 3 = 84 by decide, show Nat.choose 9 4 = 126 by decide, show Nat.choose 9 5 = 126 by decide, show Nat.choose 9 6 = 84 by decide, show Nat.choose 9 7 = 36 by decide, show Nat.choose 9 8 = 9 by decide] 
  ring

lemma seed11 : τ 11 = 117286400 - 117286400 * a^1 - 108760960 * a^2 + 182504960 * a^3 - 72947840 * a^4 + 3097088 * a^5 + 3507968 * a^6 - 495104 * a^7 - 5120 * a^8 + 1024 * a^9 := by
  rw [h 10 (by decide), show Ico 2 10 = {2, 3, 4, 5, 6, 7, 8, 9} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, seed8 a τ h1 h, seed9 a τ h1 h, seed10 a τ h1 h, show Nat.choose 10 2 = 45 by decide, show Nat.choose 10 3 = 120 by decide, show Nat.choose 10 4 = 210 by decide, show Nat.choose 10 5 = 252 by decide, show Nat.choose 10 6 = 210 by decide, show Nat.choose 10 7 = 120 by decide, show Nat.choose 10 8 = 45 by decide, show Nat.choose 10 9 = 10 by decide] 
  ring

lemma seed12 : τ 12 = -1947545600 + 5496691200 * a^1 - 4119498240 * a^2 - 341680768 * a^3 + 1607274240 * a^4 - 613907712 * a^5 + 40477184 * a^6 + 15831552 * a^7 - 2027520 * a^8 - 11264 * a^9 + 2048 * a^10 := by
  rw [h 11 (by decide), show Ico 2 11 = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, seed8 a τ h1 h, seed9 a τ h1 h, seed10 a τ h1 h, seed11 a τ h1 h, show Nat.choose 11 2 = 55 by decide, show Nat.choose 11 3 = 165 by decide, show Nat.choose 11 4 = 330 by decide, show Nat.choose 11 5 = 462 by decide, show Nat.choose 11 6 = 462 by decide, show Nat.choose 11 7 = 330 by decide, show Nat.choose 11 8 = 165 by decide, show Nat.choose 11 9 = 55 by decide, show Nat.choose 11 10 = 11 by decide] 
  ring

lemma seed13 : τ 13 = -65437532160 * a^1 + 130513230848 * a^2 - 84239547392 * a^3 + 8063105024 * a^4 + 12474813440 * a^5 - 4769547776 * a^6 + 359647232 * a^7 + 70230016 * a^8 - 8224768 * a^9 - 24576 * a^10 + 4096 * a^11 := by
  rw [h 12 (by decide), show Ico 2 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, seed8 a τ h1 h, seed9 a τ h1 h, seed10 a τ h1 h, seed11 a τ h1 h, seed12 a τ h1 h, show Nat.choose 12 2 = 66 by decide, show Nat.choose 12 3 = 220 by decide, show Nat.choose 12 4 = 495 by decide, show Nat.choose 12 5 = 792 by decide, show Nat.choose 12 6 = 924 by decide, show Nat.choose 12 7 = 792 by decide, show Nat.choose 12 8 = 495 by decide, show Nat.choose 12 9 = 220 by decide, show Nat.choose 12 10 = 66 by decide, show Nat.choose 12 11 = 12 by decide] 
  ring

lemma seed14 : τ 14 = 701372672000 - 911784473600 * a^1 - 904788684800 * a^2 + 2179114921984 * a^3 - 1317325374976 * a^4 + 203083532288 * a^5 + 86710414336 * a^6 - 35081912320 * a^7 + 2751909888 * a^8 + 307693568 * a^9 - 33173504 * a^10 - 53248 * a^11 + 8192 * a^12 := by
  rw [h 13 (by decide), show Ico 2 13 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, seed8 a τ h1 h, seed9 a τ h1 h, seed10 a τ h1 h, seed11 a τ h1 h, seed12 a τ h1 h, seed13 a τ h1 h, show Nat.choose 13 2 = 78 by decide, show Nat.choose 13 3 = 286 by decide, show Nat.choose 13 4 = 715 by decide, show Nat.choose 13 5 = 1287 by decide, show Nat.choose 13 6 = 1716 by decide, show Nat.choose 13 7 = 1716 by decide, show Nat.choose 13 8 = 1287 by decide, show Nat.choose 13 9 = 715 by decide, show Nat.choose 13 10 = 286 by decide, show Nat.choose 13 11 = 78 by decide, show Nat.choose 13 12 = 13 by decide] 
  ring

lemma seed15 : τ 15 = -14996101120000 + 52416037273600 * a^1 - 51495176212480 * a^2 + 229777580032 * a^3 + 28696687731712 * a^4 - 17461891449856 * a^5 + 3094232902656 * a^6 + 534337269760 * a^7 - 248169803776 * a^8 + 19435995136 * a^9 + 1335562240 * a^10 - 133341184 * a^11 - 114688 * a^12 + 16384 * a^13 := by
  rw [h 14 (by decide), show Ico 2 14 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} by decide]
  norm_num [seed2 a τ h1 h, seed3 a τ h1 h, seed4 a τ h1 h, seed5 a τ h1 h, seed6 a τ h1 h, seed7 a τ h1 h, seed8 a τ h1 h, seed9 a τ h1 h, seed10 a τ h1 h, seed11 a τ h1 h, seed12 a τ h1 h, seed13 a τ h1 h, seed14 a τ h1 h, show Nat.choose 14 2 = 91 by decide, show Nat.choose 14 3 = 364 by decide, show Nat.choose 14 4 = 1001 by decide, show Nat.choose 14 5 = 2002 by decide, show Nat.choose 14 6 = 3003 by decide, show Nat.choose 14 7 = 3432 by decide, show Nat.choose 14 8 = 3003 by decide, show Nat.choose 14 9 = 2002 by decide, show Nat.choose 14 10 = 1001 by decide, show Nat.choose 14 11 = 364 by decide, show Nat.choose 14 12 = 91 by decide, show Nat.choose 14 13 = 14 by decide] 
  ring

theorem seed_bounds (j : ℕ) (hj : 8 ≤ j) (hm : j ≤ 15) (he : j ≠ 9) :
    (2:A)^((j+1)/2 + (if j%2=1 then if j=13 then 1 else 0 else 0) + 1) ∣ τ j := by
  interval_cases j
  · rw [seed8 a τ h1 h]
    refine ⟨1540 - 1078 * a^1 - 959 * a^2 + 973 * a^3 - 196 * a^4 - 14 * a^5 + 4 * a^6, ?_⟩
    norm_num
    ring
  · contradiction
  · rw [seed10 a τ h1 h]
    refine ⟨-180180 * a^1 + 272382 * a^2 - 119625 * a^3 - 1860 * a^4 + 11850 * a^5 - 1860 * a^6 - 36 * a^7 + 8 * a^8, ?_⟩
    norm_num
    ring
  · rw [seed11 a τ h1 h]
    refine ⟨916300 - 916300 * a^1 - 849695 * a^2 + 1425820 * a^3 - 569905 * a^4 + 24196 * a^5 + 27406 * a^6 - 3868 * a^7 - 40 * a^8 + 8 * a^9, ?_⟩
    norm_num
    ring
  · rw [seed12 a τ h1 h]
    refine ⟨-15215200 + 42942900 * a^1 - 32183580 * a^2 - 2669381 * a^3 + 12556830 * a^4 - 4796154 * a^5 + 316228 * a^6 + 123684 * a^7 - 15840 * a^8 - 88 * a^9 + 16 * a^10, ?_⟩
    norm_num
    ring
  · rw [seed13 a τ h1 h]
    refine ⟨-127807680 * a^1 + 254908654 * a^2 - 164530366 * a^3 + 15748252 * a^4 + 24364870 * a^5 - 9315523 * a^6 + 702436 * a^7 + 137168 * a^8 - 16064 * a^9 - 48 * a^10 + 8 * a^11, ?_⟩
    norm_num
    ring
  · rw [seed14 a τ h1 h]
    refine ⟨2739737000 - 3561658100 * a^1 - 3534330800 * a^2 + 8512167664 * a^3 - 5145802246 * a^4 + 793295048 * a^5 + 338712556 * a^6 - 137038720 * a^7 + 10749648 * a^8 + 1201928 * a^9 - 129584 * a^10 - 208 * a^11 + 32 * a^12, ?_⟩
    norm_num
    ring
  · rw [seed15 a τ h1 h]
    refine ⟨-29289260000 + 102375072800 * a^1 - 100576516040 * a^2 + 448784336 * a^3 + 56048218226 * a^4 - 34105256738 * a^5 + 6043423638 * a^6 + 1043627480 * a^7 - 484706648 * a^8 + 37960928 * a^9 + 2608520 * a^10 - 260432 * a^11 - 224 * a^12 + 32 * a^13, ?_⟩
    norm_num
    ring

#print axioms seed_bounds
end Seeds
open Finset
variable {A : Type*} [CommRing A]

lemma strict_source {n : ℕ} (hn : 15 ≤ n) : ell (n+1)+1 ≤ n := by
  by_cases ho : n%2=1
  · unfold ell
    rw [ite_eq_right (by omega : ¬ (n+1)%2 = 1)]
    omega
  let m := n/2
  have he : n=2*m := by unfold m; omega
  rw [he,od]
  have hv : 2^multiplicity 2 m ≤ m := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 m)
  by_cases h : multiplicity 2 m < 2
  · omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have hl : ∀ j : ℕ, j+4 ≤ 2^(2+j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ]
      omega
  specialize hl k
  rw [hk] at hv ⊢
  omega

lemma seed_ell {j : ℕ} (hj : 8 ≤ j) (hm : j ≤ 15) (he : j ≠ 9) :
    ell j = (j+1)/2 + (if j%2=1 then if j=13 then 1 else 0 else 0) := by
  have h5 := multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)
  have h6 := multiplicity_eq_of_dvd_of_not_dvd (by decide : 2^1 ∣ 6) (by decide)
  have h7 := multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 7)
  interval_cases j <;> first | contradiction | norm_num [ell,h5,h6,h7]

def bonus (i : ℕ) := if 8 ≤ i ∧ i ≠ 9 then 1 else 0

lemma bonus_gain {n k : ℕ} (hn : 15 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    ell (n+1)+1 ≤ multiplicity 2 (n.choose k) + (ell k + bonus k) +
      (ell (n-k+1) + bonus (n-k+1)) := by
  have hc := choose_gain (by omega : 2 ≤ n) hk hkn
  by_cases h : bonus k + bonus (n-k+1) ≥ 1
  · omega
  unfold bonus at h
  have he : ¬ (8 ≤ k ∧ k ≠ 9) := by
    intro ht
    rw [ite_eq_left ht] at h
    omega
  have hj : ¬ (8 ≤ n-k+1 ∧ n-k+1 ≠ 9) := by
    intro ht
    rw [ite_eq_left ht] at h
    omega
  have ho : (n+1)%2 ≠ 1 := by omega
  unfold ell
  rw [ite_eq_right ho]
  omega

theorem fold_residues (a : A) (τ : ℕ → A) (h0 : τ 0 = 0) (h1 : τ 1 = 0)
    (h : ∀ n : ℕ, 1 ≤ n → τ (n+1) = 2^n * a^(n-1) - (n:A) * τ n -
      ∑ k ∈ Ico 2 n, (n.choose k : A) * τ k * τ (n-k+1))
    (j : ℕ) : (2:A)^(ell j + bonus j) ∣ τ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : 8 ≤ j ∧ j ≠ 9
    · rw [bonus,ite_eq_left hj]
      by_cases hm : j ≤ 15
      · rw [seed_ell hj.1 hm hj.2]
        exact seed_bounds a τ h1 h j hj.1 hm hj.2
      obtain _ | n := j
      · omega
      have hn : 15 ≤ n := by omega
      rw [h n (by omega)]
      apply dvd_sub
      · apply dvd_sub
        · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (strict_source hn)) _
        · have hs := (bounds (by omega : 1 ≤ n)).2
          have hb : bonus n = 1 := by unfold bonus; rw [ite_eq_left (by omega)]
          apply dvd_trans (pow_dvd_pow _ (show ell (n+1)+1 ≤
            multiplicity 2 n + (ell n + bonus n) by omega))
          rw [pow_add]
          exact mul_dvd_mul (vcast _) (ih n (by omega))
      · apply Finset.dvd_sum
        intro k hk
        obtain ⟨ha,hb⟩ := mem_Ico.mp hk
        apply dvd_trans (pow_dvd_pow _ (bonus_gain hn ha hb))
        rw [pow_add,pow_add _ (multiplicity 2 (n.choose k))]
        exact mul_dvd_mul (mul_dvd_mul (vcast _) (ih k (by omega))) (ih (n-k+1) (by omega))
    · rw [bonus,ite_eq_right hj,add_zero]
      exact fold_floor a τ h0 h1 h j

#print axioms fold_residues

lemma digit_positive {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (Nat.digits 2 m).sum := by
  have ha := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := m)
  have hb : multiplicity 2 m.factorial < m := by
    exact_mod_cast lt_of_le_of_lt multiplicity_le_emultiplicity
      (Nat.emultiplicity_two_factorial_lt (by omega : m ≠ 0))
  omega

def eta (m : ℕ) := m+2-(Nat.digits 2 m).sum

theorem weighted_tau (a : A) (τ : ℕ → A) (h0 : τ 0 = 0) (h1 : τ 1 = 0)
    (h : ∀ n : ℕ, 1 ≤ n → τ (n+1) = 2^n * a^(n-1) - (n:A) * τ n -
      ∑ k ∈ Ico 2 n, (n.choose k : A) * τ k * τ (n-k+1))
    (m : ℕ) (hm : 1 ≤ m) :
    (2:A)^eta m ∣ τ (2*m+1) ∧ (3 ≤ m → (2:A)^eta m ∣ τ (2*m)) := by
  have hd := digit_positive hm
  unfold eta
  constructor
  · apply dvd_trans _ (fold_floor a τ h0 h1 h (2*m+1))
    apply pow_dvd_pow
    rw [od]
    omega
  · intro hlo
    apply dvd_trans _ (fold_residues a τ h0 h1 h (2*m))
    apply pow_dvd_pow
    rw [ev]
    by_cases he : m=3
    · subst m
      have h3 : (Nat.digits 2 3).sum = 2 := by decide
      omega
    · rw [bonus, ite_eq_left (by omega)]
      omega

#print axioms weighted_tau


end OrbTowers30


namespace OrbTowers30.Reversion
open Finset PowerSeries
variable {A : Type*} [CommRing A]

def wt (n : ℕ) := (n+1)/2
def Weighted (D : A⟦X⟧) := ∀ i : ℕ, (2:A)^(wt i + 1) ∣ coeff i D

lemma power (D : A⟦X⟧) (h : Weighted D) (k n : ℕ) :
    (2:A)^(wt n + k) ∣ coeff n (D^k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,coeff_one]
    split
    · subst n; simp [wt]
    · exact dvd_zero _
  | succ k ih =>
    rw [pow_succ,coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    have hs := Finset.mem_antidiagonal.mp hx
    have hw : wt n + (k+1) ≤ wt x.1 + k + (wt x.2 + 1) := by unfold wt; omega
    apply dvd_trans (pow_dvd_pow _ hw)
    rw [pow_add]
    exact mul_dvd_mul (ih _) (h _)

lemma small (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : A)) {k : ℕ} (hk : 0 < k) :
    (k:A) ∣ (2:A)^(k-1) := by
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' 2 (by decide)
  have hle : e < k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd hk ⟨u,he⟩)
  apply dvd_trans _ (pow_dvd_pow _ (by omega : e ≤ k-1))
  rw [he, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨v,hv⟩ := (units u hu).exists_right_inv
  exact ⟨v, by rw [mul_assoc, hv, mul_one]⟩

lemma price {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    m ∣ (m+k-1).choose k * k := by
  have ha := Nat.add_one_mul_choose_eq (m+k-2) (k-1)
  have hb := Nat.choose_mul_succ_eq (m+k-2) (k-1)
  rw [show m+k-2+1=m+k-1 by omega, show k-1+1=k by omega] at ha
  rw [show m+k-2+1=m+k-1 by omega, show m+k-1-(k-1)=m by omega] at hb
  rw [← ha, mul_comm, hb]
  exact dvd_mul_left _ _

/-- Nonconstant part of (1+D)^(-m), truncated at degree n. -/
noncomputable def expansion (D : A⟦X⟧) (m n : ℕ) :=
  ∑ k ∈ Icc 1 n, (-1:A)^k * ((m+k-1).choose k : A) * coeff n (D^k)

lemma transfer (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : A))
    (D : A⟦X⟧) (h : Weighted D) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (m:A) * 2^(wt n+1) ∣ expansion D m n := by
  apply Finset.dvd_sum
  intro k hk
  have hpos := (mem_Icc.mp hk).1
  obtain ⟨z,hz⟩ := power D h k n
  obtain ⟨x,hx⟩ := small units hpos
  obtain ⟨u,hu⟩ := price hm hpos
  have hu' := congrArg (Nat.cast : ℕ → A) hu
  simp only [Nat.cast_mul] at hu'
  rw [hz, show wt n + k = wt n+1 + (k-1) by omega, pow_add _ (wt n+1) (k-1), hx]
  refine ⟨(-1:A)^k * u * x * z, ?_⟩
  calc
    _ = ((↑((m+k-1).choose k) : A) * k) * 2^(wt n+1) * (-1:A)^k * x * z := by ring
    _ = _ := by rw [hu']; ring

variable [IsDomain A] [CharZero A]

omit [CharZero A] in
lemma cancel {x y z : A} (hx : x ≠ 0) (h : x * y ∣ x * z) : y ∣ z := by
  obtain ⟨u,hu⟩ := h
  rw [mul_assoc] at hu
  exact ⟨u, mul_left_cancel₀ hx hu⟩

/-- The coefficient formulas from Lagrange inversion and the trace identity imply
both divisibility conclusions in Lemma 117.1. The index-one identity P₁ = -1
is kept separate from the higher coefficients. -/
theorem inverse_branches (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : A))
    (D S T P : A⟦X⟧) (hw : Weighted D)
    (hS : coeff 0 S = 0) (hP : coeff 0 P = 0)
    (ht : coeff 1 T = 2)
    (hs : ∀ m : ℕ, 1 ≤ m → (m:A) * coeff m S = expansion D m (2*m-1))
    (hr : ∀ m : ℕ, 2 ≤ m → (m:A) * coeff m T = 2 * expansion D m (2*m-2))
    (hp : ∀ m : ℕ, 2 * coeff m P = coeff m (S*S) - coeff m T) :
    (∀ m : ℕ, (2:A)^(m+1) ∣ coeff m S) ∧
    coeff 0 P = 0 ∧ coeff 1 P = -1 ∧ ∀ m : ℕ, 2 ≤ m → (2:A)^m ∣ coeff m P := by
  have h : ∀ m : ℕ, (2:A)^(m+1) ∣ coeff m S := by
    intro m
    by_cases hm : 1 ≤ m
    · apply cancel (show (m:A) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))
      rw [hs m hm]
      have ha := transfer units D hw hm (2*m-1)
      rwa [show wt (2*m-1)=m by unfold wt; omega] at ha
    · rw [show m=0 by omega,hS]
      exact dvd_zero _
  refine ⟨h,hP,?_,?_⟩
  · apply mul_left_cancel₀ (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    rw [hp,ht,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i S * coeff j S)]
    simp [sum_range_succ,hS]
  · intro m hm
    apply cancel (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    rw [hp]
    apply dvd_sub
    · rw [coeff_mul]
      apply Finset.dvd_sum
      intro x hx
      have hs' := Finset.mem_antidiagonal.mp hx
      rw [← pow_succ']
      apply dvd_trans (pow_dvd_pow _ (by omega : m+1 ≤ x.1+1+(x.2+1)))
      rw [pow_add]
      exact mul_dvd_mul (h _) (h _)
    · apply cancel (show (m:A) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))
      rw [hr m hm, mul_left_comm (m:A)]
      apply mul_dvd_mul_left
      have ha := transfer units D hw (by omega : 0 < m) (2*m-2)
      rwa [show wt (2*m-2)+1=m by unfold wt; omega] at ha

#print axioms inverse_branches
section
omit [CharZero A] [IsDomain A]

def UnitWeight (Y : A⟦X⟧) : Prop := coeff 0 Y = 1 ∧
  ∀ m : ℕ, 1 ≤ m → (2:A)^(m+1) ∣ coeff m Y

lemma trunc_mul (B Q : A⟦X⟧) (n : ℕ) :
    coeff n (B * Q) = ∑ i ∈ range (n+1), coeff i B * coeff (n-i) Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i B * coeff j Q)]

lemma unit_product {Y : A⟦X⟧} (hy : UnitWeight Y) (m : ℕ) (hm : 1 ≤ m) :
    (2:A)^(m+1) ∣ coeff m (Y * Y) := by
  rw [trunc_mul]
  apply Finset.dvd_sum
  intro i hi
  have hle : i ≤ m := by simpa using hi
  by_cases h0 : i = 0
  · subst i; simp only [Nat.sub_zero]; exact dvd_mul_of_dvd_right (hy.2 m hm) _
  by_cases he : i=m
  · subst i; exact dvd_mul_of_dvd_left (hy.2 m hm) _
  apply dvd_trans (pow_dvd_pow _ (by omega : m+1 ≤ i+1+(m-i+1)))
  rw [pow_add]
  exact mul_dvd_mul (hy.2 i (by omega)) (hy.2 _ (by omega))

/-- Y = -P/u, D = S/(2u), C = H(-4u)^(-2). -/
theorem ratio (Y D C : A⟦X⟧) (hy : UnitWeight Y)
    (hd : ∀ m : ℕ, (2:A)^(m+1) ∣ coeff m D)
    (hc : C * (Y + X * (D*D)) = Y*Y) :
    UnitWeight C := by
  let Z := Y + X * (D*D)
  have hz : UnitWeight Z := by
    constructor
    · have h := hy.1
      simp only [coeff_zero_eq_constantCoeff] at h ⊢
      simp [Z,h]
    · intro m hm
      obtain _ | n := m
      · omega
      unfold Z
      rw [map_add, ← pow_one (X : A⟦X⟧), coeff_X_pow_mul, trunc_mul]
      apply dvd_add (hy.2 _ hm)
      apply Finset.dvd_sum
      intro i hi
      have hle : i ≤ n := by simpa using hi
      rw [show n+1+1 = i+1+(n-i+1) by omega,pow_add]
      exact mul_dvd_mul (hd _) (hd _)
  change C * Z = Y*Y at hc
  constructor
  · have hh := congrArg (coeff 0) hc
    simpa [trunc_mul,hz.1,hy.1] using hh
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have he := congrArg (coeff n) hc
      rw [trunc_mul, sum_range_succ, Nat.sub_self, hz.1, mul_one] at he
      rw [show coeff n C = coeff n (Y*Y) -
            ∑ i ∈ range n, coeff i C * coeff (n-i) Z by rw [← he,add_sub_cancel_left]]
      apply dvd_sub (unit_product hy n hn)
      apply Finset.dvd_sum
      intro i hi
      have hi' := mem_range.mp hi
      by_cases h0 : i=0
      · subst i
        rw [Nat.sub_zero]
        exact dvd_mul_of_dvd_right (hz.2 n hn) _
      apply dvd_trans (pow_dvd_pow _ (by omega : n+1 ≤ i+1+(n-i+1)))
      rw [pow_add]
      exact mul_dvd_mul (ih i hi' (by omega)) (hz.2 _ (by omega))

#print axioms ratio

theorem cbound {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (f : A →+* K) (C : A⟦X⟧) (hC : UnitWeight C) (j : ℕ) (hj : 1 ≤ j)
    (c : K) (hc : f (coeff j C) = (-4)^j * c) :
    ∃ r : A, f r = 2^(j-1) * c := by
  obtain ⟨r,hr⟩ := hC.2 j hj
  refine ⟨(-1:A)^j * r, ?_⟩
  rw [hr,map_mul,map_pow,map_ofNat] at hc
  rw [map_mul,map_pow,map_neg,map_one]
  apply mul_left_cancel₀ (show (2:K)^(j+1) ≠ 0 by
    exact pow_ne_zero _ (by exact_mod_cast (by decide : (2:ℕ) ≠ 0)))
  rw [mul_left_comm, hc, ← mul_assoc, ← mul_pow]
  rw [show (-1:K) * -4 = 2^2 by ring,← pow_mul,← mul_assoc,← pow_add,
    show j+1+(j-1)=2*j by omega]

#print axioms cbound

/-- Build the normalized ratio in the original ring directly from S and P. -/
theorem normalized_ratio (S P : A⟦X⟧)
    (hs : ∀ m : ℕ, (2:A)^(m+1) ∣ coeff m S)
    (hp : coeff 1 P = -1) (hpm : ∀ m : ℕ, 2 ≤ m → (2:A)^m ∣ coeff m P) :
    ∃ Y D C : A⟦X⟧, (∀ m, coeff m Y = -coeff (m+1) P) ∧
      (∀ m, 2 * coeff m D = coeff (m+1) S) ∧
      C * (Y + X * (D*D)) = Y*Y ∧ UnitWeight C := by
  let Y := PowerSeries.mk (fun i => -coeff (i+1) P)
  have hy : UnitWeight Y := by
    constructor
    · simp [Y,hp]
    · intro m hm
      unfold Y
      rw [coeff_mk]
      exact dvd_neg.mpr (hpm (m+1) (by omega))
  choose u hu using hs
  let D := PowerSeries.mk (fun i => (2:A)^(i+1) * u (i+1))
  have hd : ∀ i : ℕ, (2:A)^(i+1) ∣ coeff i D := by
    intro i
    unfold D
    rw [coeff_mk]
    exact dvd_mul_right _ _
  have hz : IsUnit (Y + X * (D*D)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hh := hy.1
    rw [coeff_zero_eq_constantCoeff] at hh
    simp [hh]
  obtain ⟨v,hv⟩ := hz.exists_left_inv
  have he : (Y*Y*v) * (Y + X * (D*D)) = Y*Y := by rw [mul_assoc,hv,mul_one]
  refine ⟨Y,D,Y*Y*v,fun m => by simp [Y],?_,he,ratio Y D _ hy hd he⟩
  intro i
  unfold D
  rw [coeff_mk, hu (i+1), pow_succ' (2:A) (i+1), mul_assoc]

#print axioms normalized_ratio


end
end OrbTowers30.Reversion



namespace OrbTowers30
open Finset PowerSeries

variable {R A F : Type*} [CommRing R] [CommRing A] [CommRing F] [CharP F 2]

lemma evenFactor {i n : ℕ} (hi : i < n) :
    ((n+1+i : ℕ) : F) * (n.descFactorial (n-i) : F) = 0 := by
  have h : 2 ∣ (n+1+i) * n.descFactorial (n-i) := by
    rw [show n-i = n-i-1+1 by omega, Nat.descFactorial_succ,
        show n-(n-i-1) = i+1 by omega]
    by_cases h : 2 ∣ i+1
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
    by_cases hn : 2 ∣ n+1+i
    · exact dvd_mul_of_dvd_left hn _
    have : i+1 < n := by omega
    rw [show n-i-1 = n-i-2+1 by omega, Nat.descFactorial_succ,
        show n-(n-i-2) = i+2 by omega]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by omega : 2 ∣ i+2) _) _) _
  rw [← Nat.cast_mul]
  exact (CharP.cast_eq_zero_iff F 2 _).mpr h

def scaled (b : ℕ → A) (n : ℕ) := 2^n * (n.factorial : A) * b n

def Recurrence (c b : ℕ → A) : Prop :=
  b 0 = 1 ∧ ∀ n : ℕ, 2 * ((n+1 : ℕ) : A) * b (n+1) =
    -∑ i ∈ range (n+1), ((n+1+i : ℕ) : A) * c (n+1-i) * b i

lemma step (c b : ℕ → A) (h : Recurrence c b) (n : ℕ) :
    scaled b (n+1) = -∑ i ∈ range (n+1),
      ((n+1+i : ℕ) : A) * (n.descFactorial (n-i) : A) *
      (2^(n-i) * c (n-i+1)) * scaled b i := by
  unfold scaled
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  calc
    _ = 2^n * (n.factorial : A) * (2 * ((n+1 : ℕ) : A) * b (n+1)) := by ring
    _ = _ := by
      rw [h.2 n, mul_neg, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hle : i ≤ n := by simpa using hi
      have hf := Nat.factorial_mul_descFactorial (Nat.sub_le n i)
      rw [Nat.sub_sub_self hle] at hf
      rw [← hf, Nat.cast_mul, show n+1-i = n-i+1 by omega]
      conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hle, pow_add]
      ring


lemma oddCast {n : ℕ} (h : ¬ 2 ∣ n) : (n : F) = 1 := by
  have h2 : (↑(n-1) : F) = 0 := (CharP.cast_eq_zero_iff F 2 _).mpr (by omega)
  calc
    _ = (((n-1)+1 : ℕ) : F) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ = 1 := by rw [Nat.cast_add, h2, zero_add, Nat.cast_one]

theorem scaled_lift (f : R →+* A) (g : R →+* F) (q : ℕ → R)
    (c b : ℕ → A) (hc : ∀ i, f (q i) = 2^i * c (i+1)) (h : Recurrence c b)
    (m : ℕ) : ∃ t : R, f t = scaled b m ∧ g t = g (q 0) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact ⟨1, by simp [scaled, h.1], by simp⟩
    | succ n =>
      choose! t ht hg using ih
      refine ⟨-∑ i ∈ range (n+1), ((n+1+i : ℕ) : R) * (n.descFactorial (n-i) : R) *
        q (n-i) * t i, ?_, ?_⟩
      · rw [step c b h, map_neg, map_sum]
        congr 1
        apply sum_congr rfl
        intro i hi
        simp only [map_mul, map_natCast, hc, ht i (mem_range.mp hi)]
      · rw [map_neg, map_sum, sum_range_succ]
        rw [sum_eq_zero (fun i hi => by
          simp only [map_mul, map_natCast, evenFactor (mem_range.mp hi), zero_mul])]
        simp only [zero_add, map_mul, map_natCast, Nat.sub_self, Nat.descFactorial_zero,
          Nat.cast_one, mul_one, oddCast (by omega : ¬ 2 ∣ n+1+n), one_mul,
          hg n (Nat.lt_succ_self n), pow_succ']
        apply neg_eq_of_add_eq_zero_left
        rw [← two_mul, show (2 : F) = 0 by simpa using (CharP.cast_eq_zero F 2), zero_mul]

def d (m : ℕ) := 2*m-1-(Nat.digits 2 m).sum

lemma legendre (m : ℕ) (hm : 1 ≤ m) :
    d m = m-1 + multiplicity 2 m.factorial := by
  have h := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := m)
  have := Nat.digit_sum_le 2 m
  unfold d
  omega

lemma gcd_specialization (D : ℕ) (hD : D ≠ 0) (N : ℤ) (q : ℚ)
    (hq : q = N / (D : ℚ)) :
    q.den ∣ D ∧ D / q.den = D.gcd N.natAbs := by
  obtain ⟨k,hk,hd⟩ := Rat.num_den_mk (q := q) (d := (D : ℤ)) (n := N)
    (by exact_mod_cast hD) (by simpa [Rat.divInt_eq_div] using hq)
  have he := congrArg Int.natAbs hd
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at he
  rw [hk, Int.natAbs_mul, he, Nat.gcd_mul_left, q.reduced.symm.gcd_eq_one,
    mul_one, Nat.mul_div_cancel _ q.den_pos]
  exact ⟨dvd_mul_left _ _, rfl⟩


lemma euler (B : A⟦X⟧) (i : ℕ) :
    coeff i (X * derivative B) = (i : A) * coeff i B := by
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [← pow_one (X : A⟦X⟧), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma convolution (B Q : A⟦X⟧) (n : ℕ) :
    coeff n (B * Q) = ∑ i ∈ range (n+1), coeff i B * coeff (n-i) Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i B * coeff j Q)]

lemma root_recurrence (B Q : A⟦X⟧) (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1) :
    Recurrence (fun j => coeff (j-1) Q) (fun j => coeff j B) := by
  refine ⟨h0, fun n => ?_⟩
  have hd := congrArg (derivative (R := A)) hr
  simp only [Derivation.leibniz, map_add, derivative_one, derivative_X, smul_eq_mul] at hd
  have he : derivative B + derivative B =
      -(B * (Q + X * derivative Q) + (X * derivative B) * Q + (X * derivative B) * Q) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = ((1 + X * Q) * (B * B)) *
        (derivative B + derivative B +
        (B * (Q + X * derivative Q) + (X * derivative B) * Q + (X * derivative B) * Q)) :=
        by rw [hr, one_mul]
      _ = 0 := by
        have hh := congrArg (fun z => (1 + X * Q) * B * z) hd
        rw [mul_zero] at hh
        convert hh using 1
        ring
  have hh := congrArg (coeff n) he
  simp only [map_neg, map_add, convolution B, convolution (X * derivative B), coeff_derivative, euler, ← sum_add_distrib] at hh
  rw [show 2 * ((n+1 : ℕ) : A) * coeff (n+1) B =
      coeff (n+1) B * (↑n + 1) + coeff (n+1) B * (↑n + 1) by rw [Nat.cast_add, Nat.cast_one]; ring,
      hh]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n := by simpa using hi
  dsimp only
  rw [show n+1-i-1 = n-i by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]
  ring

lemma odd_factorial (m : ℕ) :
    ∃ u : ℕ, ¬ 2 ∣ u ∧ m.factorial = 2^multiplicity 2 m.factorial * u := by
  obtain ⟨u,hu⟩ := pow_multiplicity_dvd 2 m.factorial
  refine ⟨u, fun h => ?_, hu⟩
  have hf : FiniteMultiplicity 2 m.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.factorial_pos m⟩
  apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  rw [pow_succ]
  exact dvd_trans (mul_dvd_mul_left _ h) (dvd_of_eq hu.symm)

noncomputable def gamma (B : A⟦X⟧) (m : ℕ) := 2 * coeff m B

/-- Inverse square root channel. R maps into the ambient ring A and reduces to F.
Odd natural numbers are units in R. The series Q has entries c₁,c₂,... . -/
theorem channel (f : R →+* A) (g : R →+* F)
    (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : R))
    (B Q : A⟦X⟧) (h0 : coeff 0 B = 1) (hr : (1 + X * Q) * (B * B) = 1)
    (q : ℕ → R) (hq : ∀ i, f (q i) = 2^i * coeff i Q) (m : ℕ) (hm : 1 ≤ m) :
    ∃ t : R, f t = 2^d m * gamma B m ∧ g t = g (q 0)^m := by
  obtain ⟨t,ht,hred⟩ := scaled_lift f g q _ _ (fun i => by simpa using hq i)
    (root_recurrence B Q h0 hr) m
  obtain ⟨u,hu,hfac⟩ := odd_factorial m
  obtain ⟨v,hv⟩ := (units u hu).exists_right_inv
  have hgv := congrArg g hv
  rw [map_mul, map_natCast, oddCast hu, one_mul, map_one] at hgv
  have hfv := congrArg f hv
  rw [map_mul, map_natCast, map_one] at hfv
  refine ⟨t*v, ?_, by rw [map_mul,hred,hgv,mul_one]⟩
  rw [map_mul, ht, scaled, hfac, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, gamma,
      legendre m hm, pow_add]
  calc
    _ = 2^m * 2^multiplicity 2 m.factorial * coeff m B * ((u : A) * f v) := by ring
    _ = _ := by
      rw [hfv, mul_one]
      conv_lhs => lhs; lhs; rw [← Nat.sub_add_cancel hm, pow_succ]
      ring

#print axioms channel
#print axioms gcd_specialization


abbrev ZP := Polynomial ℤ
abbrev QP := Polynomial ℚ
abbrev FP := Polynomial (ZMod 2)
noncomputable def incl : ZP →+* QP := Polynomial.mapRingHom (Int.castRingHom ℚ)
noncomputable def red : ZP →+* FP := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

structure LeastDen (x : QP) (D : ℕ) (N : ZP) : Prop where
  pos : 0 < D
  clears : incl N = (D : QP) * x
  least : ∀ k : ℕ, 0 < k → ∀ P : ZP, incl P = (k : QP) * x → D ≤ k

lemma LeastDen.dvd {x : QP} {D : ℕ} {N : ZP} (h : LeastDen x D N)
    (k : ℕ) (P : ZP) (hP : incl P = (k : QP) * x) : D ∣ k := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  apply (Nat.mod_lt k h.pos).not_ge
  apply h.least _ (Nat.pos_of_ne_zero hn) (P - ((k/D : ℕ) : ZP) * N)
  rw [map_sub, map_mul, map_natCast, hP, h.clears, Nat.mod_eq_sub_mul_div,
      Nat.cast_sub (Nat.mul_div_le k D), Nat.cast_mul]
  ring

lemma mult_odd (a u : ℕ) (ha : 0 < a) (hu : ¬ 2 ∣ u) :
    multiplicity 2 (a*u) = multiplicity 2 a := by
  have hfin : FiniteMultiplicity 2 (a*u) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.mul_pos ha (by omega)⟩
  rw [multiplicity_mul Nat.prime_two.prime hfin, multiplicity_eq_zero_of_not_dvd hu,
      add_zero]

lemma denominator {x : QP} {D : ℕ} {N : ZP} (h : LeastDen x D N)
    (m e u : ℕ) (hu : ¬ 2 ∣ u) (W : ZP)
    (hw : incl W = (u : QP) * (2^e * x)) (hr : red W = Polynomial.X^m) :
    multiplicity 2 D = e ∧ red N = Polynomial.X^m := by
  have hw' : incl W = ((2^e * u : ℕ) : QP) * x := by
    rw [hw, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  obtain ⟨k,hk⟩ := h.dvd _ _ hw'
  have he : W = (k : ZP)*N := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)
    change incl W = incl _
    rw [hw', hk, map_mul, map_natCast, h.clears, Nat.cast_mul]
    ring
  rw [he, map_mul, map_natCast] at hr
  have hko : ¬ 2 ∣ k := by
    intro hd
    rw [(CharP.cast_eq_zero_iff FP 2 k).mpr hd, zero_mul] at hr
    have hh := congrArg (Polynomial.eval (1 : ZMod 2)) hr
    simp at hh
  rw [oddCast hko, one_mul] at hr
  refine ⟨?_,hr⟩
  rw [← mult_odd D k h.pos hko, ← hk, mult_odd _ _ (by positivity) hu,
      multiplicity_pow_self_of_prime Nat.prime_two.prime]


lemma eval_map_one {S : Type*} [CommRing S] (N : ZP) :
    Polynomial.eval 1 (N.map (Int.castRingHom S)) = (↑(N.eval 1 : ℤ) : S) := by
  rw [Polynomial.eval_map]
  simp

lemma specialize {x : QP} {D : ℕ} {N : ZP} (h : LeastDen x D N)
    (m : ℕ) (hr : red N = Polynomial.X^m) :
    (x.eval 1).den ∣ D ∧ D / (x.eval 1).den = D.gcd (N.eval 1).natAbs ∧
    multiplicity 2 (x.eval 1).den = multiplicity 2 D := by
  have hx := congrArg (Polynomial.evalRingHom (1 : ℚ)) h.clears
  rw [map_mul, map_natCast] at hx
  change Polynomial.eval 1 (N.map (Int.castRingHom ℚ)) = (D : ℚ) * x.eval 1 at hx
  rw [eval_map_one] at hx
  have he : x.eval 1 = (↑(N.eval 1 : ℤ) : ℚ) / (D : ℚ) :=
    (eq_div_iff (by exact_mod_cast h.pos.ne')).mpr (by rw [mul_comm, ← hx])
  obtain ⟨h1,h2⟩ := gcd_specialization D h.pos.ne' _ _ he
  refine ⟨h1,h2,?_⟩
  have ho : ¬ 2 ∣ D / (x.eval 1).den := by
    rw [h2]
    intro hb
    have hb' := dvd_trans hb (Nat.gcd_dvd_right D (N.eval 1).natAbs)
    obtain ⟨t,ht⟩ := Int.natCast_dvd.mpr hb'
    have hh := congrArg (Polynomial.eval (1 : ZMod 2)) hr
    change Polynomial.eval 1 (N.map (Int.castRingHom (ZMod 2))) = _ at hh
    rw [eval_map_one, ht, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero (ZMod 2) 2] at hh
    simp at hh
  have hm := mult_odd _ _ (x.eval 1).den_pos ho
  rw [Nat.mul_div_cancel' h1] at hm
  exact hm.symm

/-- Odd-denominator rationals with their mod-two residues, as a graph. -/
def Good (z : QP × FP) := ∃ u : ℕ, ¬ 2 ∣ u ∧ ∃ W : ZP,
  incl W = (u : QP) * z.1 ∧ red W = z.2

noncomputable def graph : Subring (QP × FP) where
  carrier := { z | Good z }
  zero_mem' := ⟨1, by decide, 0, by simp, by simp⟩
  one_mem' := ⟨1, by decide, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨u,hu,W,hw,hr⟩
    exact ⟨u,hu,-W, by simp [hw], by simp [hr]⟩
  add_mem' := by
    rintro a b ⟨u,hu,W,hw,hr⟩ ⟨v,hv,Y,hy,hs⟩
    refine ⟨u*v, fun h => (Nat.prime_two.dvd_mul.mp h).elim hu hv,
      (v : ZP)*W + (u : ZP)*Y, ?_, ?_⟩
    · simp only [map_add,map_mul,map_natCast,hw,hy,Nat.cast_mul,Prod.fst_add]
      ring
    · simp only [map_add,map_mul,map_natCast,hr,hs,oddCast hu,oddCast hv,one_mul,Prod.snd_add]
  mul_mem' := by
    rintro a b ⟨u,hu,W,hw,hr⟩ ⟨v,hv,Y,hy,hs⟩
    refine ⟨u*v, fun h => (Nat.prime_two.dvd_mul.mp h).elim hu hv, W*Y, ?_, ?_⟩
    · simp only [map_mul,hw,hy,Nat.cast_mul,Prod.fst_mul]
      ring
    · simp [hr,hs]

noncomputable def first : graph →+* QP := (RingHom.fst QP FP).comp graph.subtype
noncomputable def second : graph →+* FP := (RingHom.snd QP FP).comp graph.subtype

lemma graph_units (u : ℕ) (hu : ¬ 2 ∣ u) : IsUnit (u : graph) := by
  have hz : (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  have hv : (u : QP) * Polynomial.C (u : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (Polynomial.C : ℚ →+* QP) u, ← map_mul, mul_inv_cancel₀ hz, map_one]
  let v : graph := ⟨(Polynomial.C (u : ℚ)⁻¹,1), u, hu, 1, by rw [map_one]; exact hv.symm,
    by rw [map_one]⟩
  refine isUnit_iff_exists_inv.mpr ⟨v,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change first ((u : graph) * v) = first 1
    rw [map_mul,map_natCast,map_one]
    exact hv
  · change second ((u : graph) * v) = second 1
    rw [map_mul,map_natCast,oddCast hu,map_one,one_mul]
    rfl

def OddIntegral (x : QP) := ∃ u : ℕ, ¬ 2 ∣ u ∧ ∃ W : ZP, incl W = (u : QP) * x

theorem main_denominators (B Q : QP⟦X⟧) (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1)
    (h1 : 3 * coeff 0 Q = -(Polynomial.X + 2))
    (hb : ∀ i : ℕ, OddIntegral (2^i * coeff i Q))
    (m D : ℕ) (N : ZP) (hm : 1 ≤ m) (hD : LeastDen (gamma B m) D N) :
    let q := (gamma B m).eval 1
    q.den ∣ D ∧ D / q.den = D.gcd (N.eval 1).natAbs ∧
    multiplicity 2 D = d m ∧ multiplicity 2 q.den = d m ∧ red N = Polynomial.X^m := by
  have hl : ∀ i : ℕ, ∃ z : graph, first z = 2^i * coeff i Q ∧
      (i = 0 → second z = Polynomial.X) := by
    intro i
    by_cases hi : i = 0
    · subst i
      let W : ZP := -(Polynomial.X + 2)
      have hiw : incl W = (↑(3 : ℕ) : QP) * coeff 0 Q := by
        rw [show (↑(3 : ℕ) : QP) = 3 by simp, h1]
        change Polynomial.map (Int.castRingHom ℚ) (-(Polynomial.X + 2)) = _
        rw [Polynomial.map_neg, Polynomial.map_add, Polynomial.map_X]
        change -(Polynomial.X + incl 2) = _
        rw [map_ofNat]
      have hw : red W = Polynomial.X := by
        change Polynomial.map (Int.castRingHom (ZMod 2)) (-(Polynomial.X + 2)) = _
        rw [Polynomial.map_neg, Polynomial.map_add, Polynomial.map_X]
        change -(Polynomial.X + red 2) = _
        rw [map_ofNat, show (2 : FP) = 0 by simpa using CharP.cast_eq_zero FP 2, add_zero]
        apply neg_eq_of_add_eq_zero_left
        rw [← two_mul, show (2 : FP) = 0 by simpa using CharP.cast_eq_zero FP 2, zero_mul]
      refine ⟨⟨(coeff 0 Q, Polynomial.X), 3, by decide, W, hiw, hw⟩, ?_, fun _ => rfl⟩
      rw [pow_zero,one_mul]
      rfl
    · obtain ⟨u,hu,W,hw⟩ := hb i
      exact ⟨⟨(_, red W), u,hu,W,hw,rfl⟩, rfl, fun h => (hi h).elim⟩
  choose q hq hq0 using hl
  obtain ⟨t,ht,ht'⟩ := channel first second graph_units B Q h0 hr q hq m hm
  rw [hq0 0 rfl] at ht'
  obtain ⟨u,hu,W,hw,hw'⟩ := (show Good t.val from t.property)
  change incl W = (u : QP) * first t at hw
  change red W = second t at hw'
  rw [ht] at hw
  rw [ht'] at hw'
  obtain ⟨hd,hn⟩ := denominator hD m (d m) u hu W hw hw'
  obtain ⟨ha,hb',hc⟩ := specialize hD m hn
  exact ⟨ha,hb',hd,hc.trans hd,hn⟩

#print axioms main_denominators

/-- Specialization of the inverse square root is forced by the specialized C-series. -/
theorem root_specialization {B Q : QP⟦X⟧} (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1)
    {T U : ℚ⟦X⟧} (ht : coeff 0 T = 1) (hu : (1 + X * U) * (T * T) = 1)
    (hQ : ∀ j, (coeff j Q).eval 1 = coeff j U) (m : ℕ) :
    (gamma B m).eval 1 = gamma T m := by
  let ev := Polynomial.evalRingHom (1 : ℚ)
  have he : ∀ n, ev (coeff n B) = coeff n T := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [h0, ht, map_one]
      | succ k =>
        have hb := congrArg ev ((root_recurrence B Q h0 hr).2 k)
        have hT := (root_recurrence T U ht hu).2 k
        simp only [map_mul,map_neg,map_sum,map_natCast,map_ofNat] at hb
        apply mul_left_cancel₀ (show (2 : ℚ) * ((k+1 : ℕ) : ℚ) ≠ 0 by positivity)
        rw [hb, hT]
        congr 1
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi)]
        exact congrArg (fun z => ((k+1+i : ℕ) : ℚ) * z * coeff i T) (hQ _)
  change ev (2 * coeff m B) = 2 * coeff m T
  rw [map_mul, map_ofNat, he]

#print axioms root_specialization

theorem gamma_recurrence (B Q : A⟦X⟧) (h0 : coeff 0 B = 1)
    (hr : (1 + X * Q) * (B * B) = 1) (n : ℕ) :
    2 * ((n+1 : ℕ) : A) * gamma B (n+1) =
      -∑ i ∈ range (n+1), ((n+1+i : ℕ) : A) * coeff (n+1-i-1) Q * gamma B i := by
  have hh := (root_recurrence B Q h0 hr).2 n
  unfold gamma
  rw [mul_left_comm _ (2 : A) (coeff (n+1) B), hh, mul_neg, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

#print axioms gamma_recurrence

theorem channel_exact [IsDomain F] (f : R →+* A) (hf : Function.Injective f) (g : R →+* F)
    (units : ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u : R))
    (B Q : A⟦X⟧) (h0 : coeff 0 B = 1) (hr : (1 + X * Q) * (B * B) = 1)
    (q : ℕ → R) (hq : ∀ i, f (q i) = 2^i * coeff i Q) (hn : g (q 0) ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    (∃ t : R, f t = 2^d m * gamma B m ∧ g t = g (q 0)^m ∧ g t ≠ 0) ∧
      ¬ ∃ y : R, f (2*y) = 2^d m * gamma B m := by
  obtain ⟨t,ht,hg⟩ := channel f g units B Q h0 hr q hq m hm
  have hne : g t ≠ 0 := by rw [hg]; exact pow_ne_zero m hn
  refine ⟨⟨t,ht,hg,hne⟩, ?_⟩
  rintro ⟨y,hy⟩
  apply hne
  rw [hf (ht.trans hy.symm),map_mul,map_ofNat,show (2 : F) = 0 by
    simpa using CharP.cast_eq_zero F 2,zero_mul]

#print axioms channel_exact
end OrbTowers30



namespace OrbTowers30.Direct
open Finset PowerSeries Reversion
variable {A : Type*} [CommRing A]

def OddUnits (A : Type*) [CommRing A] := ∀ u : ℕ, ¬ 2 ∣ u → IsUnit (u:A)
def Tau (a : A) (τ : ℕ → A) := τ 0 = 0 ∧ τ 1 = 0 ∧ ∀ n : ℕ, 1 ≤ n →
  τ (n+1) = 2^n * a^(n-1) - (n:A) * τ n -
      ∑ k ∈ Ico 2 n, (n.choose k : A) * τ k * τ (n-k+1)

lemma lift_div (hu : OddUnits A) (k p : ℕ) (x : A) (hk : 0 < k)
    (h : (2:A)^(multiplicity 2 k + p) ∣ x) :
    ∃ z : A, (k:A) * z = x ∧ (2:A)^p ∣ z := by
  obtain ⟨u,he⟩ := pow_multiplicity_dvd 2 k
  have ho : ¬ 2 ∣ u := by
    intro hd
    have hf : FiniteMultiplicity 2 k := Nat.finiteMultiplicity_iff.mpr ⟨by decide,hk⟩
    apply hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left _ hd) (dvd_of_eq he.symm)
  obtain ⟨v,hv⟩ := (hu u ho).exists_right_inv
  obtain ⟨y,hy⟩ := h
  refine ⟨2^p * (v*y),?_,dvd_mul_right _ _⟩
  have hx := congrArg (Nat.cast : ℕ → A) he
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hx
  rw [hx,hy,pow_add]
  calc
    _ = (u * v : A) * (2^multiplicity 2 k * 2^p * y) := by ring
    _ = _ := by rw [hv,one_mul]

lemma fac (m : ℕ) (hm : 1 ≤ m) :
    multiplicity 2 (2*m).factorial = 2*m - (Nat.digits 2 m).sum ∧
    multiplicity 2 (2*m+1).factorial = 2*m - (Nat.digits 2 m).sum := by
  have ha := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := 2*m)
  rw [Nat.digits_base_mul (by decide) hm,List.sum_cons,zero_add] at ha
  constructor
  · omega
  · rw [Nat.factorial_succ, mul_comm, mult_odd _ _ (Nat.factorial_pos _) (by omega)]
    omega

lemma ref_exp (m : ℕ) (hm : 3 ≤ m) : multiplicity 2 m + m ≤ 2*m-2 := by
  have hv : 2^multiplicity 2 m ≤ m := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 m)
  by_cases h : multiplicity 2 m < 2
  · omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have hl : ∀ j : ℕ, j+4 ≤ 2^(2+j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [← Nat.add_assoc,pow_succ]
      omega
  specialize hl k
  rw [hk] at hv ⊢
  omega

/-- K is the difference (T(2y)−T₀(2y))/(4y²), with T₀=−log(1−az²)/a.
The odd and even clauses specify all positive-degree coefficients by clearing
denominators. -/
def Difference (a : A) (τ : ℕ → A) (K : A⟦X⟧) :=
  coeff 0 K = 0 ∧
  (∀ m : ℕ, 1 ≤ m → ((2*m+1).factorial:A) * coeff (2*m-1) K = 2^(2*m-1) * τ (2*m+1)) ∧
  (∀ m : ℕ, 1 ≤ m → (m:A) * ((2*m).factorial:A) * coeff (2*m-2) K =
     (m:A) * (2^(2*m-2) * τ (2*m)) - ((2*m).factorial:A) * (2^(2*m-2) * a^(m-1)))

lemma decompose (hu : OddUnits A) (a : A) (τ : ℕ → A) (h : Tau a τ)
    (m : ℕ) (hm : 1 ≤ m) :
    (∃ z : A, ((2*m+1).factorial:A) * z = 2^(2*m-1) * τ (2*m+1) ∧ (2:A)^(m+1) ∣ z) ∧
    (∃ z : A, (m:A) * ((2*m).factorial:A) * z =
       (m:A) * (2^(2*m-2) * τ (2*m)) - ((2*m).factorial:A) * (2^(2*m-2) * a^(m-1)) ∧
       (2:A)^m ∣ z ∧ (m=1 → z=0)) := by
  have hw := weighted_tau a τ h.1 h.2.1 h.2.2 m hm
  have hd := Nat.digit_sum_le 2 m
  unfold eta at hw
  obtain ⟨he,ho⟩ := fac m hm
  constructor
  · apply lift_div hu _ _ _ (Nat.factorial_pos _)
    rw [show multiplicity 2 (2*m+1).factorial + (m+1) =
        (2*m-1) + (m+2-(Nat.digits 2 m).sum) by omega, pow_add]
    exact mul_dvd_mul (dvd_refl _) hw.1
  · by_cases h1 : m = 1
    · subst m
      refine ⟨0,?_,dvd_zero _,fun _ => rfl⟩
      norm_num [Nat.factorial, seed2 a τ h.2.1 h.2.2]
    by_cases h2 : m = 2
    · subst m
      obtain ⟨v,hv⟩ := (hu 3 (by decide)).exists_right_inv
      norm_num at hv
      refine ⟨4 * (a^2 * v - a),?_,by rw [show (2:A)^2 = 4 by ring]; exact dvd_mul_right _ _,by simp⟩
      norm_num [Nat.factorial, seed4 a τ h.2.1 h.2.2]
      calc
        _ = 64 * a^2 * (3*v) - 192*a := by ring
        _ = _ := by rw [hv]; ring
    have hl : 3 ≤ m := by omega
    have ht : (2:A)^(multiplicity 2 (2*m).factorial + m) ∣ 2^(2*m-2) * τ (2*m) := by
      rw [show multiplicity 2 (2*m).factorial + m =
        (2*m-2) + (m+2-(Nat.digits 2 m).sum) by omega, pow_add]
      exact mul_dvd_mul (dvd_refl _) (hw.2 hl)
    obtain ⟨x,hx,hdx⟩ := lift_div hu _ _ _ (Nat.factorial_pos _) ht
    obtain ⟨y,hy,hdy⟩ := lift_div hu m m (2^(2*m-2) * a^(m-1)) hm
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (ref_exp m hl)) _)
    exact ⟨x-y,by rw [← hx,← hy]; ring, dvd_sub hdx hdy, fun hh => (h1 hh).elim⟩

theorem difference_exists (hu : OddUnits A) (a : A) (τ : ℕ → A) (h : Tau a τ) :
    ∃ K : A⟦X⟧, Difference a τ K ∧ Weighted K := by
  choose! x hx dx using fun m hm => (decompose hu a τ h m hm).1
  choose! y hy dy zy using fun m hm => (decompose hu a τ h m hm).2
  let K := PowerSeries.mk (fun i => if i%2=1 then x ((i+1)/2) else y (i/2+1))
  have he (m : ℕ) (hm : 1 ≤ m) : coeff (2*m-2) K = y m := by
    unfold K
    rw [coeff_mk,ite_eq_right (by omega),show (2*m-2)/2+1=m by omega]
  have ho (m : ℕ) (hm : 1 ≤ m) : coeff (2*m-1) K = x m := by
    unfold K
    rw [coeff_mk,ite_eq_left (by omega),show (2*m-1+1)/2=m by omega]
  refine ⟨K,⟨?_,?_,?_⟩,?_⟩
  · exact (he 1 (by decide)).trans (zy 1 (by decide) rfl)
  · intro m hm
    rw [ho m hm,hx m hm]
  · intro m hm
    rw [he m hm,hy m hm]
  · intro i
    unfold K wt
    rw [coeff_mk]
    split
    · exact dx _ (by omega)
    · rw [show (i+1)/2+1=i/2+1 by omega]
      exact dy _ (by omega)

lemma expansion_term (hu : OddUnits A) (a : A) (K : A⟦X⟧) (hw : Weighted K)
    (n j : ℕ) (hj : 2*j ≤ n) :
    ∃ z : A, ((j+1).factorial:A)*z = (-4*a)^j * coeff (n-2*j) (K^(j+1)) ∧
      (2:A)^(wt n+1) ∣ z := by
  apply lift_div hu _ _ _ (Nat.factorial_pos _)
  have hf : multiplicity 2 (j+1).factorial < j+1 := by
    exact_mod_cast lt_of_le_of_lt multiplicity_le_emultiplicity
      (Nat.emultiplicity_two_factorial_lt (by omega : j+1 ≠ 0))
  have hb : (2:A)^(2*j) ∣ (-4*a)^j := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (show (2:A)^2 ∣ -4*a from ⟨-a,by ring⟩) _
  apply dvd_trans (pow_dvd_pow _ (show multiplicity 2 (j+1).factorial + (wt n+1) ≤
    2*j + (wt (n-2*j)+(j+1)) by unfold wt; omega))
  rw [pow_add]
  exact mul_dvd_mul hb (power K hw _ _)

noncomputable def E (b : ℕ → ℕ → A) (n : ℕ) := ∑ j ∈ range (n/2+1), b n j

/-- The series V denotes φ−1. For K as above, the folded exponential identity
is V=(1−4ay²) ∑_{j≥0} (−4ay²)^j K^(j+1)/(j+1)! . -/
def DirectFold (a : A) (τ : ℕ → A) (V : A⟦X⟧) :=
  ∃ K : A⟦X⟧, Difference a τ K ∧ ∃ b : ℕ → ℕ → A,
    (∀ n j, 2*j ≤ n → ((j+1).factorial:A) * b n j =
      (-4*a)^j * coeff (n-2*j) (K^(j+1))) ∧
    (∀ n, coeff n V = E b n - if 2 ≤ n then 4*a*E b (n-2) else 0)

theorem construct_fold (hu : OddUnits A) (a : A) (τ : ℕ → A) (h : Tau a τ) :
    ∃ V : A⟦X⟧, DirectFold a τ V ∧ coeff 0 V = 0 ∧ Weighted V := by
  obtain ⟨K,hk,hw⟩ := difference_exists hu a τ h
  choose! b hb hd using expansion_term hu a K hw
  let V := PowerSeries.mk (fun n => E b n - if 2 ≤ n then 4*a*E b (n-2) else 0)
  refine ⟨V,⟨K,hk,b,hb,fun n => coeff_mk n _⟩,?_,?_⟩
  · have h0 := hb 0 0 (by decide)
    simp [hk.1] at h0
    simp [V,E,h0]
  · have he (n : ℕ) : (2:A)^(wt n+1) ∣ E b n := by
      apply Finset.dvd_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact hd n j (by omega)
    intro n
    unfold V
    rw [coeff_mk]
    apply dvd_sub (he n)
    split
    · apply dvd_trans (pow_dvd_pow _ (show wt n + 1 ≤ 2+(wt (n-2)+1) by unfold wt; omega))
      rw [pow_add]
      exact mul_dvd_mul (show (2:A)^2 ∣ 4*a from ⟨a,by ring⟩) (he _)
    · exact dvd_zero _

variable [IsDomain A] [CharZero A]

lemma difference_unique {a : A} {τ : ℕ → A} {K L : A⟦X⟧}
    (h : Difference a τ K) (g : Difference a τ L) : K=L := by
  apply PowerSeries.ext
  intro n
  by_cases ho : n%2=1
  · obtain ⟨m,hm,hn⟩ : ∃ m : ℕ, 1 ≤ m ∧ n=2*m-1 := ⟨(n+1)/2,by omega,by omega⟩
    rw [hn]
    exact mul_left_cancel₀ (show ((2*m+1).factorial:A) ≠ 0 by exact_mod_cast
      (Nat.factorial_pos _).ne') ((h.2.1 m hm).trans (g.2.1 m hm).symm)
  · obtain ⟨m,hm,hn⟩ : ∃ m : ℕ, 1 ≤ m ∧ n=2*m-2 := ⟨n/2+1,by omega,by omega⟩
    rw [hn]
    apply mul_left_cancel₀ _ ((h.2.2 m hm).trans (g.2.2 m hm).symm)
    exact mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0))
      (by exact_mod_cast (Nat.factorial_pos _).ne')

lemma direct_unique {a : A} {τ : ℕ → A} {V W : A⟦X⟧}
    (h : DirectFold a τ V) (g : DirectFold a τ W) : V=W := by
  obtain ⟨K,hk,b,hb,hv⟩ := h
  obtain ⟨L,hl,c,hc,hw⟩ := g
  have he := difference_unique hk hl
  subst L
  have hs : E b = E c := by
    funext n
    apply sum_congr rfl
    intro j hj
    have hle := mem_range.mp hj
    have ht : 2*j ≤ n := by omega
    exact mul_left_cancel₀ (show ((j+1).factorial:A) ≠ 0 by exact_mod_cast
      (Nat.factorial_pos _).ne') ((hb n j ht).trans (hc n j ht).symm)
  apply PowerSeries.ext
  intro n
  rw [hv,hw,hs]

theorem weighted_phi (hu : OddUnits A) {a : A} {τ : ℕ → A} (h : Tau a τ)
    {V : A⟦X⟧} (hv : DirectFold a τ V) :
    coeff 0 V = 0 ∧ Weighted V := by
  obtain ⟨W,hw,ht⟩ := construct_fold hu a τ h
  rwa [direct_unique hv hw]


section Map
omit [IsDomain A] [CharZero A]
variable {B : Type*} [CommRing B]

theorem map_tau (f : A →+* B) {a : A} {τ : ℕ → A} (ht : Tau a τ) :
    Tau (f a) (fun i => f (τ i)) := by
  refine ⟨by simp [ht.1],by simp [ht.2.1],?_⟩
  intro n hn
  simp only [ht.2.2 n hn,map_sub,map_mul,map_pow,map_ofNat,map_natCast,map_sum]

theorem map_direct (f : A →+* B) {a : A} {τ : ℕ → A} {V : A⟦X⟧}
    (hv : DirectFold a τ V) :
    DirectFold (f a) (fun i => f (τ i)) (PowerSeries.map f V) := by
  obtain ⟨K,hk,b,hb,he⟩ := hv
  refine ⟨PowerSeries.map f K,⟨by simp [hk.1],?_,?_⟩,fun n j => f (b n j),?_,?_⟩
  · intro m hm
    simpa only [coeff_map,map_mul,map_pow,map_ofNat,map_natCast] using
      congrArg f (hk.2.1 m hm)
  · intro m hm
    simpa only [coeff_map,map_sub,map_mul,map_pow,map_ofNat,map_natCast] using
      congrArg f (hk.2.2 m hm)
  · intro n j hj
    simpa only [← map_pow (PowerSeries.map f),coeff_map,map_neg,map_mul,map_pow f,
      map_ofNat,map_natCast] using congrArg f (hb n j hj)
  · intro n
    rw [coeff_map,he]
    split <;> simp [E,map_ofNat]

theorem ordinary_tau {τ : ℕ → B} (h : Tau 2 τ) (m : ℕ) (hm : 2 ≤ m) :
    τ m = 2^(m-1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m = 2
    · subst m
      simpa using seed2 (2:B) τ h.2.1 h.2.2
    obtain _ | n := m
    · omega
    have hn : 2 ≤ n := by omega
    have hs : (∑ k ∈ Ico 2 n, (n.choose k : B)) = 2^n - (n:B) - 2 := by
      have hh := Nat.sum_range_choose n
      rw [sum_range_succ,← sum_range_add_sum_Ico _ hn] at hh
      have ht := congrArg (Nat.cast : ℕ → B) hh
      simp [sum_range_succ, Nat.cast_sum] at ht
      rw [← ht]
      ring
    have hc : (∑ k ∈ Ico 2 n, (n.choose k : B) * τ k * τ (n-k+1)) =
          (2^n - (n:B) - 2) * 2^(n-1) := by
      rw [← hs, sum_mul]
      apply sum_congr rfl
      intro k hk
      obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
      rw [ih k (by omega) hk1,ih (n-k+1) (by omega) (by omega),
        mul_assoc,← pow_add,show k-1+(n-k+1-1)=n-1 by omega]
    rw [h.2.2 n (by omega), ih n (by omega) hn, hc, Nat.add_sub_cancel]
    calc
      _ = (2:B)^(n-1) * 2 := by ring
      _ = _ := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]

end Map

#print axioms weighted_phi
#print axioms map_direct
#print axioms ordinary_tau

/-- Coefficient form of the two Lagrange inversions, trace relation and normalized
ratio. Here V=φ−1, T is R₂, Y=−P/u, D=S/(2u), C=H(−4u)⁻². -/
structure Traces (V S T P : A⟦X⟧) : Prop where
  s0 : coeff 0 S = 0
  p0 : coeff 0 P = 0
  t1 : coeff 1 T = 2
  hs : ∀ m : ℕ, 1 ≤ m → (m:A) * coeff m S = expansion V m (2*m-1)
  ht : ∀ m : ℕ, 2 ≤ m → (m:A) * coeff m T = 2 * expansion V m (2*m-2)
  hp : ∀ m : ℕ, 2 * coeff m P = coeff m (S*S) - coeff m T

def RatioData (V C : A⟦X⟧) :=
  ∃ S T P Y D : A⟦X⟧, Traces V S T P ∧
    (∀ m, coeff m Y = -coeff (m+1) P) ∧ (∀ m, 2 * coeff m D = coeff (m+1) S) ∧
    C * (Y + X * (D*D)) = Y*Y

section Maps
omit [IsDomain A] [CharZero A]
variable {B : Type*} [CommRing B]

lemma map_expansion (f : A →+* B) (V : A⟦X⟧) (m n : ℕ) :
    f (expansion V m n) = expansion (PowerSeries.map f V) m n := by
  unfold expansion
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [← map_pow (PowerSeries.map f),coeff_map]
  simp only [map_mul,map_natCast,map_pow,map_neg,map_one]

lemma map_ratio (f : A →+* B) {V C : A⟦X⟧} (h : RatioData V C) :
    RatioData (PowerSeries.map f V) (PowerSeries.map f C) := by
  obtain ⟨S,T,P,Y,D,t,hy,hd,hc⟩ := h
  refine ⟨PowerSeries.map f S,PowerSeries.map f T,PowerSeries.map f P,
    PowerSeries.map f Y,PowerSeries.map f D,?_,?_,?_,?_⟩
  · refine ⟨by simp [t.s0],by simp [t.p0],by simp [t.t1,map_ofNat],?_,?_,?_⟩
    · intro m hm
      simpa only [map_expansion,coeff_map,map_mul,map_natCast] using congrArg f (t.hs m hm)
    · intro m hm
      simpa only [map_expansion,coeff_map,map_mul,map_natCast,map_ofNat] using congrArg f (t.ht m hm)
    · intro m
      rw [← map_mul (PowerSeries.map f)]
      simpa only [coeff_map,map_mul f,map_ofNat,map_sub] using congrArg f (t.hp m)
  · intro m
    simp [hy]
  · intro m
    simpa only [coeff_map,map_mul,map_ofNat] using congrArg f (hd m)
  · simpa using congrArg (PowerSeries.map f) hc

end Maps

lemma traces_unique {V S T P S' T' P' : A⟦X⟧}
    (h : Traces V S T P) (g : Traces V S' T' P') : S=S' ∧ P=P' := by
  have hs : S=S' := by
    apply PowerSeries.ext
    intro n
    by_cases hn : n=0
    · rw [hn,h.s0,g.s0]
    have hm : 1 ≤ n := by omega
    exact mul_left_cancel₀ (show (n:A) ≠ 0 by exact_mod_cast hn)
      ((h.hs n hm).trans (g.hs n hm).symm)
  refine ⟨hs,?_⟩
  apply PowerSeries.ext
  intro n
  by_cases hn : n=0
  · rw [hn,h.p0,g.p0]
  have ht : coeff n T = coeff n T' := by
    by_cases he : n=1
    · rw [he,h.t1,g.t1]
    have hm : 2 ≤ n := by omega
    exact mul_left_cancel₀ (show (n:A) ≠ 0 by exact_mod_cast hn)
      ((h.ht n hm).trans (g.ht n hm).symm)
  apply mul_left_cancel₀ (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
  rw [h.hp,g.hp,ht,hs]

lemma ratio_unique {V C C' : A⟦X⟧}
    (h : RatioData V C) (g : RatioData V C') : C=C' := by
  obtain ⟨S,T,P,Y,D,t,hy,hd,hc⟩ := h
  obtain ⟨S',T',P',Y',D',t',hy',hd',hc'⟩ := g
  obtain ⟨he,he'⟩ := traces_unique t t'
  subst S' P'
  have hY : Y=Y' := PowerSeries.ext fun n => (hy n).trans (hy' n).symm
  have hD : D=D' := PowerSeries.ext fun n => mul_left_cancel₀
    (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    ((hd n).trans (hd' n).symm)
  subst Y' D'
  have hp1 : coeff 1 P = -1 := by
    apply mul_left_cancel₀ (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    rw [t.hp,t.t1,trunc_mul]
    simp [sum_range_succ,t.s0]
  have hz : IsUnit (Y+X*(D*D)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hh := hy 0
    rw [Nat.zero_add,hp1,neg_neg,coeff_zero_eq_constantCoeff] at hh
    simp [hh]
  obtain ⟨z,hz⟩ := hz.exists_right_inv
  have he := congrArg (fun w => w*z) (hc.trans hc'.symm)
  simpa only [mul_assoc,hz,mul_one] using he

theorem weighted_ratio (hu : OddUnits A) {a : A} {τ : ℕ → A} (h : Tau a τ)
    {V C : A⟦X⟧} (hv : DirectFold a τ V) (hc : RatioData V C) :
    UnitWeight C := by
  have hw := (weighted_phi hu h hv).2
  obtain ⟨S,T,P,Y,D,t,hy,hd,he⟩ := hc
  obtain ⟨hs,_,hp,hpm⟩ := inverse_branches hu V S T P hw t.s0 t.p0 t.t1 t.hs t.ht t.hp
  obtain ⟨Y',D',C',hy',hd',he',hw'⟩ := normalized_ratio S P hs hp hpm
  have hu' : C=C' := ratio_unique (V:=V) ⟨S,T,P,Y,D,t,hy,hd,he⟩ ⟨S,T,P,Y',D',t,hy',hd',he'⟩
  rwa [hu']

#print axioms weighted_ratio

/-- Existence of the branch data over the odd-local ring itself. -/
theorem construct_ratio (hu : OddUnits A) (V : A⟦X⟧) (hv : Weighted V) :
    ∃ C : A⟦X⟧, RatioData V C ∧ UnitWeight C := by
  have es (m : ℕ) : ∃ z : A, (2:A)^(m+1) ∣ z ∧ (m=0 → z=0) ∧
      (1 ≤ m → (m:A)*z = expansion V m (2*m-1)) := by
    by_cases hm : 1 ≤ m
    · obtain ⟨u,hu'⟩ := transfer hu V hv hm (2*m-1)
      rw [show wt (2*m-1)=m by unfold wt; omega,mul_assoc] at hu'
      exact ⟨_,dvd_mul_right _ _,fun h => by omega,fun _ => hu'.symm⟩
    · exact ⟨0,dvd_zero _,fun _ => rfl,fun h => by omega⟩
  have et (m : ℕ) : ∃ z : A, (m=0 → z=0) ∧ (m=1 → z=1) ∧
      (2 ≤ m → (m:A)*z = expansion V m (2*m-2)) := by
    by_cases hm : 2 ≤ m
    · obtain ⟨u,hu'⟩ := transfer hu V hv (by omega : 0 < m) (2*m-2)
      rw [mul_assoc] at hu'
      exact ⟨_,fun h => by omega,fun h => by omega,fun _ => hu'.symm⟩
    · exact ⟨m,fun h => by simp [h],fun h => by simp [h],fun h => by omega⟩
  choose s ds s0 hs using es
  choose t t0 t1 ht using et
  let S := PowerSeries.mk s
  let T := PowerSeries.mk (fun m => 2*t m)
  have ep (m : ℕ) : ∃ p : A, 2 * p = coeff m (S*S) - coeff m T := by
    have hd : (2:A) ∣ coeff m (S*S) := by
      rw [trunc_mul]
      apply Finset.dvd_sum
      intro i _
      apply dvd_mul_of_dvd_left
      unfold S
      rw [coeff_mk]
      exact dvd_trans (dvd_pow_self _ (by omega : i+1 ≠ 0)) (ds i)
    obtain ⟨z,hz⟩ := hd
    exact ⟨z-t m,by unfold T; rw [hz,coeff_mk,mul_sub]⟩
  choose p hp using ep
  let P := PowerSeries.mk p
  have ts : Traces V S T P := by
    refine ⟨by simp [S,s0 0 rfl],?_,by simp [T,t1 1 rfl],?_,?_,?_⟩
    · apply mul_left_cancel₀ (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
      unfold P
      rw [coeff_mk,hp,trunc_mul]
      simp [S,T,t0 0 rfl,s0 0 rfl]
    · intro m hm
      simpa [S] using hs m hm
    · intro m hm
      unfold T
      rw [coeff_mk,mul_left_comm,ht m hm]
    · intro m
      simpa [P] using hp m
  obtain ⟨hS,_,hP,hpm⟩ := inverse_branches hu V S T P hv ts.s0 ts.p0 ts.t1 ts.hs ts.ht ts.hp
  obtain ⟨Y,D,C,hy,hd,he,hw⟩ := normalized_ratio S P hS hP hpm
  exact ⟨C,⟨S,T,P,Y,D,ts,hy,hd,he⟩,hw⟩

section Raw
omit [IsDomain A] [CharZero A]

private def stepTau (a : A) (n : ℕ) (x : ℕ → A) :=
  2^n * a^(n-1) - (n:A) * x n -
      ∑ k ∈ Ico 2 n, (n.choose k : A) * x k * x (n-k+1)

private lemma stepTau_congr (a : A) (n : ℕ) (x y : ℕ → A)
    (he : ∀ i, i < n+1 → x i = y i) : stepTau a n x = stepTau a n y := by
  unfold stepTau
  rw [he n (by omega)]
  congr 1
  apply sum_congr rfl
  intro k hk
  obtain ⟨h1,h2⟩ := mem_Ico.mp hk
  rw [he k (by omega),he (n-k+1) (by omega)]

noncomputable def foldedTau (a : A) (m : ℕ) : A :=
  if m ≤ 1 then 0 else stepTau a (m-1) (fun i => if _h : i < m then foldedTau a i else 0)
termination_by m

lemma foldedTau_spec (a : A) : Tau a (foldedTau a) := by
  refine ⟨by rw [foldedTau,ite_eq_left (by decide)], by rw [foldedTau,ite_eq_left (by decide)],?_⟩
  intro n hn
  rw [foldedTau,ite_eq_right (by omega), Nat.add_sub_cancel]
  apply stepTau_congr a n _ (foldedTau a)
  intro i hi
  simp [hi]

lemma tau_unique {a : A} {τ σ : ℕ → A} (h : Tau a τ) (g : Tau a σ) : τ = σ := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain _ | n := m
    · exact h.1.trans g.1.symm
    by_cases hn : n=0
    · subst n; exact h.2.1.trans g.2.1.symm
    rw [h.2.2 n (by omega),g.2.2 n (by omega)]
    exact stepTau_congr a n _ _ ih
end Raw

noncomputable abbrev LocalPoly := first.range
noncomputable def ι : LocalPoly →+* QP := first.range.subtype

lemma local_units : OddUnits LocalPoly := by
  intro u hu
  simpa using (graph_units u hu).map first.rangeRestrict

noncomputable def parameter : LocalPoly :=
  ⟨1+Polynomial.X, ⟨⟨(1+Polynomial.X,1+Polynomial.X),1,by decide,1+Polynomial.X,
    by change incl (1+Polynomial.X) = (↑(1:ℕ):QP) * (1+Polynomial.X)
       rw [map_add,map_one,Nat.cast_one,one_mul]
       change 1+Polynomial.map (Int.castRingHom ℚ) Polynomial.X = _
       rw [Polynomial.map_X],
    by change red (1+Polynomial.X) = 1+Polynomial.X
       rw [map_add,map_one]
       change 1+Polynomial.map (Int.castRingHom (ZMod 2)) Polynomial.X = _
       rw [Polynomial.map_X]⟩,rfl⟩⟩

lemma reduce_local (x : LocalPoly) : OddIntegral (ι x) := by
  obtain ⟨z,hz⟩ := x.property
  obtain ⟨u,hu,W,hw,_⟩ := (show Good z.val from z.property)
  exact ⟨u,hu,W, by change incl W = (u:QP)*x.val; rw [← hz]; exact hw⟩

def Scale {B : Type*} [CommRing B] (C Q : B⟦X⟧) :=
  ∀ i : ℕ, coeff (i+1) C = (-4)^(i+1) * coeff i Q

theorem fold_to_cbound {τ : ℕ → QP} (ht : Tau (1+Polynomial.X) τ)
    {V C Q : QP⟦X⟧} (hv : DirectFold (1+Polynomial.X) τ V)
    (hc : RatioData V C) (hQ : Scale C Q) :
    ∀ i : ℕ, OddIntegral (2^i * coeff i Q) := by
  have h := foldedTau_spec parameter
  obtain ⟨V',hv',_,hw⟩ := construct_fold local_units _ _ h
  obtain ⟨C',hc',hw'⟩ := construct_ratio local_units V' hw
  have hi : ι parameter = 1+Polynomial.X := rfl
  have ha := map_tau ι h
  have hb := map_direct ι hv'
  rw [hi] at ha hb
  rw [tau_unique ha ht] at hb
  have hr := map_ratio ι hc'
  rw [direct_unique hb hv] at hr
  have he := ratio_unique hr hc
  intro i
  have hsc := hQ i
  rw [← he,coeff_map] at hsc
  obtain ⟨r,hf⟩ := cbound ι C' hw' (i+1) (by omega) _ hsc
  rw [Nat.add_sub_cancel] at hf
  rw [← hf]
  exact reduce_local r

#print axioms fold_to_cbound

/-- These are the exponential coefficients of (exp(2z)−1−2z)/2. -/
def ordinaryTau (i : ℕ) : ℚ := if i<2 then 0 else 2^(i-1)
noncomputable def evOne := Polynomial.evalRingHom (1 : ℚ)

lemma tau_at_one {τ : ℕ → QP} (h : Tau (1+Polynomial.X) τ) :
    (fun i => evOne (τ i)) = ordinaryTau := by
  have hh := map_tau evOne h
  have he : evOne (1+Polynomial.X) = 2 := by norm_num [evOne]
  rw [he] at hh
  funext i
  unfold ordinaryTau
  split
  · rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact hh.1
    · exact hh.2.1
  · exact ordinary_tau hh i (by omega)

theorem specialize_ratio {τ : ℕ → QP} (h : Tau (1+Polynomial.X) τ)
    {V C Q : QP⟦X⟧} (hv : DirectFold (1+Polynomial.X) τ V)
    (hc : RatioData V C) (hQ : Scale C Q)
    {W L U : ℚ⟦X⟧} (hw : DirectFold 2 ordinaryTau W)
    (hl : RatioData W L) (hu : Scale L U) :
    ∀ j, (coeff j Q).eval 1 = coeff j U := by
  have hd := map_direct evOne hv
  have he : evOne (1+Polynomial.X) = 2 := by norm_num [evOne]
  rw [he,tau_at_one h] at hd
  have hr := map_ratio evOne hc
  rw [direct_unique hd hw] at hr
  have hcl := ratio_unique hr hl
  intro j
  have heq := congrArg evOne (hQ j)
  rw [map_mul,map_pow,map_neg,map_ofNat,← coeff_map,hcl,hu] at heq
  exact mul_left_cancel₀ (show (-4:ℚ)^(j+1) ≠ 0 from pow_ne_zero _ (by norm_num)) heq.symm

theorem formal_clock {τ : ℕ → QP} (h : Tau (1+Polynomial.X) τ)
    {V C Q B : QP⟦X⟧} (hv : DirectFold (1+Polynomial.X) τ V)
    (hc : RatioData V C) (hQ : Scale C Q)
    (h0 : coeff 0 B = 1) (hr : (1 + X * Q) * (B * B) = 1)
    (h1 : 3 * coeff 0 Q = -(Polynomial.X+2))
    {W L U T : ℚ⟦X⟧} (hw : DirectFold 2 ordinaryTau W)
    (hl : RatioData W L) (hu : Scale L U)
    (ht : coeff 0 T = 1) (ht' : (1 + X * U) * (T * T) = 1)
    (m D : ℕ) (N : ZP) (hm : 1 ≤ m) (hD : LeastDen (gamma B m) D N) :
    (gamma B m).eval 1 = gamma T m ∧ (gamma T m).den ∣ D ∧
    D / (gamma T m).den = D.gcd (N.eval 1).natAbs ∧
    multiplicity 2 D = d m ∧ multiplicity 2 (gamma T m).den = d m ∧
    red N = Polynomial.X^m := by
  have hs := root_specialization h0 hr ht ht' (specialize_ratio h hv hc hQ hw hl hu) m
  refine ⟨hs,?_⟩
  rw [← hs]
  exact main_denominators B Q h0 hr h1 (fold_to_cbound h hv hc hQ) m D N hm hD
#print axioms formal_clock



lemma initial_coeffs (a : A) (τ : ℕ → A) (h : Tau a τ)
    {V : A⟦X⟧} (hv : DirectFold a τ V) :
    coeff 0 V = 0 ∧ 3 * coeff 1 V = 4*a-4 ∧ 3 * coeff 2 V = 4*a^2-12*a := by
  obtain ⟨K,hk,b,hb,he⟩ := hv
  have hx := hk.2.1 1 (by decide)
  have hy := hk.2.2 2 (by decide)
  norm_num [Nat.factorial,seed3 a τ h.2.1 h.2.2] at hx
  norm_num [Nat.factorial,seed4 a τ h.2.1 h.2.2] at hy
  have h0 := hb 0 0 (by decide)
  have h1 := hb 1 0 (by decide)
  have h2 := hb 2 0 (by decide)
  have h21 := hb 2 1 (by decide)
  norm_num [Nat.factorial,hk.1] at h0 h1 h2
  have hz : coeff 0 (K^2) = 0 := by
    rw [pow_two,trunc_mul]
    simp [hk.1]
  have ht : b 2 1 = 0 := by
    apply mul_left_cancel₀ (show ((1+1:ℕ).factorial:A) ≠ 0 by exact_mod_cast
      (Nat.factorial_pos _).ne')
    rw [h21]
    norm_num [hz]
  have hv0 : coeff 0 V = 0 := by rw [he]; norm_num [E,h0]
  have hv1 : coeff 1 V = coeff 1 K := by rw [he]; norm_num [E,h1]
  have hv2 : coeff 2 V = coeff 2 K := by rw [he]; norm_num [E,h0,h2,ht,sum_range_succ]
  refine ⟨hv0,?_,?_⟩
  · rw [hv1]
    apply mul_left_cancel₀ (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    linear_combination hx
  · rw [hv2]
    apply mul_left_cancel₀ (show (16:A) ≠ 0 by exact_mod_cast (by decide : (16:ℕ) ≠ 0))
    linear_combination hy

lemma trace_low {V S T P : A⟦X⟧} (t : Traces V S T P) (h0 : coeff 0 V = 0) :
    coeff 1 S = -coeff 1 V ∧ coeff 1 P = -1 ∧ coeff 2 P = coeff 2 V - (coeff 1 V)^2 := by
  have hs := t.hs 1 (by decide)
  have ht := t.ht 2 (by decide)
  have hv : coeff 2 (V^2) = (coeff 1 V)^2 := by
    rw [pow_two,trunc_mul]
    norm_num [sum_range_succ,h0,pow_two]
  norm_num [expansion,show Icc (1:ℕ) 1 = {1} by decide] at hs
  norm_num [expansion,show Icc (1:ℕ) 2 = {1,2} by decide,hv,
    show Nat.choose 2 1 = 2 by decide,show Nat.choose 3 2 = 3 by decide] at ht
  have hp1 := t.hp 1
  rw [trunc_mul,t.t1] at hp1
  simp [sum_range_succ,t.s0] at hp1
  have hp2 := t.hp 2
  rw [trunc_mul] at hp2
  norm_num [sum_range_succ,t.s0,hs] at hp2
  refine ⟨hs,?_,?_⟩
  · apply mul_left_cancel₀ (show (2:A) ≠ 0 by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    linear_combination hp1
  · apply mul_left_cancel₀ (show (4:A) ≠ 0 by exact_mod_cast (by decide : (4:ℕ) ≠ 0))
    linear_combination 2*hp2 - 2*ht

lemma ratio_low {V C : A⟦X⟧} (hr : RatioData V C) (h0 : coeff 0 V = 0) :
    4 * coeff 1 C = -4 * coeff 2 V + 3 * (coeff 1 V)^2 := by
  obtain ⟨S,T,P,Y,D,t,hy,hd,he⟩ := hr
  obtain ⟨hs,hp1,hp2⟩ := trace_low t h0
  have hy0 : coeff 0 Y = 1 := by rw [hy]; simp [hp1]
  have hy1 : coeff 1 Y = - (coeff 2 V - (coeff 1 V)^2) := by rw [hy]; exact congrArg Neg.neg hp2
  have hd0 : 2 * coeff 0 D = -coeff 1 V := by rw [hd]; exact hs
  have hx0 : coeff 0 (X*(D*D)) = 0 := by simp [coeff_zero_eq_constantCoeff]
  have hx1 : coeff 1 (X*(D*D)) = coeff 0 D * coeff 0 D := by
    rw [← pow_one (X:A⟦X⟧)]
    change coeff (0+1) (X^1*(D*D)) = _
    rw [coeff_X_pow_mul,trunc_mul]; simp
  have hc0 := congrArg (coeff 0) he
  rw [trunc_mul,trunc_mul] at hc0
  simp only [sum_range_succ,sum_range_zero,Nat.sub_zero,map_add,hy0,hx0,add_zero,zero_add,mul_one,one_mul] at hc0
  have hc := congrArg (coeff 1) he
  rw [trunc_mul,trunc_mul] at hc
  simp only [sum_range_succ,sum_range_zero,Nat.sub_self,Nat.sub_zero,map_add,hc0,hy0,hy1,hx0,hx1,add_zero,zero_add,mul_one,one_mul] at hc
  have hsq := congrArg (fun z : A => z*z) hd0
  change (2 * coeff 0 D)*(2 * coeff 0 D) = (-coeff 1 V)*(-coeff 1 V) at hsq
  linear_combination 4*hc - hsq

theorem first_c {τ : ℕ → QP} (h : Tau (1+Polynomial.X) τ)
    {V C Q : QP⟦X⟧} (hv : DirectFold (1+Polynomial.X) τ V)
    (hc : RatioData V C) (hQ : Scale C Q) :
    3 * coeff 0 Q = -(Polynomial.X+2) := by
  obtain ⟨h0,h1,h2⟩ := initial_coeffs _ _ h hv
  have hi := ratio_low hc h0
  have hs : coeff 1 C = -4 * coeff 0 Q := by simpa using hQ 0
  rw [hs] at hi
  have hs' : (3 * coeff 1 V)^2 = (4*(1+Polynomial.X)-4)^2 := congrArg (·^2) h1
  apply mul_left_cancel₀ (show (16:QP) ≠ 0 by exact_mod_cast (by decide : (16:ℕ) ≠ 0))
  linear_combination -3*hi + 4*h2 - hs'

#print axioms first_c

section Exist
omit [IsDomain A] [CharZero A]

noncomputable def rootCoeffs (v : A) (Z : A⟦X⟧) (n : ℕ) : A :=
  if n=0 then 1 else v * (coeff n Z -
    ∑ i ∈ range (n-1), if _h : i+1<n ∧ n-(i+1)<n then
      rootCoeffs v Z (i+1) * rootCoeffs v Z (n-(i+1)) else 0)
termination_by n
decreasing_by all_goals omega

theorem has_root (v : A) (hv : 2*v=1) (Q : A⟦X⟧) :
    ∃ B : A⟦X⟧, coeff 0 B = 1 ∧ (1 + X * Q) * (B * B) = 1 := by
  have hu : IsUnit (1+X*Q) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨Z,hz⟩ := hu.exists_right_inv
  have hz0 : coeff 0 Z = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    simpa using congrArg constantCoeff hz
  let B := PowerSeries.mk (rootCoeffs v Z)
  have hb : coeff 0 B = 1 := by
    unfold B
    rw [coeff_mk,rootCoeffs,ite_eq_left rfl]
  refine ⟨B,hb,?_⟩
  suffices B*B=Z by rw [this,hz]
  apply PowerSeries.ext
  intro n
  rw [trunc_mul]
  obtain _ | m := n
  · simp [hb,hz0]
  rw [sum_range_succ, sum_range_succ' _ m,Nat.sub_self, Nat.sub_zero,hb,mul_one,one_mul]
  have hk : coeff (m+1) B = v * (coeff (m+1) Z -
      ∑ i ∈ range m, coeff (i+1) B * coeff (m+1-(i+1)) B) := by
    unfold B
    rw [coeff_mk,rootCoeffs,ite_eq_right (by omega),Nat.add_sub_cancel]
    apply congrArg (fun z => v * (coeff (m+1) Z - z))
    apply sum_congr rfl
    intro i hi
    have hle := mem_range.mp hi
    simp [show i+1<m+1 by omega]
  rw [hk]
  linear_combination (coeff (m+1) Z -
      ∑ i ∈ range m, coeff (i+1) B * coeff (m+1-(i+1)) B) * hv

lemma clear_exists (x : QP) :
    ∃ D : ℕ, 0<D ∧ ∃ N : ZP, incl N = (D:QP)*x := by
  induction x using Polynomial.induction_on with
  | C q =>
    refine ⟨q.den,q.den_pos,Polynomial.C q.num,?_⟩
    change (Polynomial.C q.num).map (Int.castRingHom ℚ) = _
    rw [Polynomial.map_C,← map_natCast (Polynomial.C : ℚ →+* QP),← map_mul]
    congr 1
    exact ((div_eq_iff (by exact_mod_cast q.den_pos.ne')).mp q.num_div_den).trans (mul_comm _ _)
  | add x y hx hy =>
    obtain ⟨d,hd,N,hN⟩ := hx
    obtain ⟨e,he,M,hM⟩ := hy
    refine ⟨d*e,Nat.mul_pos hd he,(e:ZP)*N+(d:ZP)*M,?_⟩
    rw [map_add,map_mul,map_mul,map_natCast,map_natCast,hN,hM,Nat.cast_mul]
    ring
  | monomial n a ih =>
    obtain ⟨d,hd,N,hN⟩ := ih
    refine ⟨d,hd,N*Polynomial.X,?_⟩
    have hi : incl Polynomial.X = Polynomial.X := Polynomial.map_X _
    rw [map_mul,hi,hN,pow_succ]
    ring

theorem least_exists (x : QP) : ∃ D N, LeastDen x D N := by
  classical
  have h := clear_exists x
  obtain ⟨hd,N,hN⟩ := Nat.find_spec h
  exact ⟨Nat.find h,N,hd,hN,fun k hk M hM => Nat.find_min' h ⟨hk,M,hM⟩⟩
end Exist
#print axioms least_exists
#print axioms has_root

def Formal (a : A) (τ : ℕ → A) (B : A⟦X⟧) : Prop :=
  ∃ V C Q : A⟦X⟧, DirectFold a τ V ∧ RatioData V C ∧ Scale C Q ∧
    coeff 0 B = 1 ∧ (1+X*Q)*(B*B)=1

section ScaleMap
omit [IsDomain A] [CharZero A]
variable {L : Type*} [CommRing L]
lemma map_scale (f : A →+* L) {C Q : A⟦X⟧} (h : Scale C Q) :
    Scale (PowerSeries.map f C) (PowerSeries.map f Q) := by
  intro i
  rw [coeff_map,coeff_map,h i,map_mul,map_pow,map_neg,map_ofNat]

lemma map_formal (f : A →+* L) {a : A} {τ : ℕ → A} {B : A⟦X⟧}
    (h : Formal a τ B) : Formal (f a) (fun i => f (τ i)) (PowerSeries.map f B) := by
  obtain ⟨V,C,Q,hv,hc,hq,hb,he⟩ := h
  exact ⟨_,_,_,map_direct f hv,map_ratio f hc,map_scale f hq,by rw [coeff_map,hb,map_one],
    by simpa using congrArg (PowerSeries.map f) he⟩
end ScaleMap

abbrev PolyClock := Formal (1+Polynomial.X : QP) (foldedTau (1+Polynomial.X))
abbrev OrdinaryClock := Formal (2 : ℚ) ordinaryTau

lemma clocks_exist : ∃ B T, PolyClock B ∧ OrdinaryClock T := by
  have h := foldedTau_spec parameter
  obtain ⟨V,hv,_,hw⟩ := construct_fold local_units _ _ h
  obtain ⟨C,hc,_⟩ := construct_ratio local_units V hw
  have hi : ι parameter = 1+Polynomial.X := rfl
  have ht := map_tau ι h
  have hd := map_direct ι hv
  rw [hi] at ht hd
  rw [tau_unique ht (foldedTau_spec _)] at hd
  let v : QP := Polynomial.C (-1/4:ℚ)
  have hv4 : (-4:QP)*v=1 := by
    have h' := congrArg (Polynomial.C : ℚ →+* QP) (show (-4:ℚ) * (-1/4) = 1 by norm_num)
    simpa only [map_mul,map_neg,map_ofNat,map_one] using h'
  let Q := PowerSeries.mk (fun i => v^(i+1)*coeff (i+1) (PowerSeries.map ι C))
  have hQ : Scale (PowerSeries.map ι C) Q := by
    intro i
    unfold Q
    rw [coeff_mk, ← mul_assoc, ← mul_pow, hv4, one_pow,one_mul]
  have hv2 : (2:QP) * Polynomial.C (1/2:ℚ) = 1 := by
    have h' := congrArg (Polynomial.C : ℚ →+* QP) (show (2:ℚ) * (1/2)=1 by norm_num)
    simpa only [map_mul,map_ofNat,map_one] using h'
  obtain ⟨B,hb,he⟩ := has_root _ hv2 Q
  have ha : PolyClock B := ⟨_,_,_,hd,map_ratio ι hc,hQ,hb,he⟩
  have hm := map_formal evOne ha
  have he' : evOne (1+Polynomial.X) = 2 := by norm_num [evOne]
  rw [he',tau_at_one (foldedTau_spec _)] at hm
  exact ⟨_,_,ha,hm⟩

theorem formal_111 {B : QP⟦X⟧} {T : ℚ⟦X⟧}
    (hB : PolyClock B) (hT : OrdinaryClock T) (m : ℕ) (hm : 1 ≤ m) :
    (gamma B m).eval 1 = gamma T m ∧
    ∃ D : ℕ, ∃ N : ZP, LeastDen (gamma B m) D N ∧
      (gamma T m).den ∣ D ∧ D / (gamma T m).den = D.gcd (N.eval 1).natAbs ∧
      multiplicity 2 D = d m ∧ multiplicity 2 (gamma T m).den = d m ∧
      red N = Polynomial.X^m := by
  obtain ⟨V,C,Q,hv,hc,hq,h0,hr⟩ := hB
  obtain ⟨W,L,U,hw,hl,hu,ht,ht'⟩ := hT
  obtain ⟨D,N,hD⟩ := least_exists (gamma B m)
  have hf := foldedTau_spec (1+Polynomial.X : QP)
  obtain ⟨hs,hh⟩ := formal_clock hf hv hc hq h0 hr (first_c hf hv hc hq)
    hw hl hu ht ht' m D N hm hD
  exact ⟨hs,D,N,hD,hh⟩

theorem all_orders :
    ∃ B T, PolyClock B ∧ OrdinaryClock T ∧ ∀ m : ℕ, 1 ≤ m →
    (gamma B m).eval 1 = gamma T m ∧
    ∃ D : ℕ, ∃ N : ZP, LeastDen (gamma B m) D N ∧
      (gamma T m).den ∣ D ∧ D / (gamma T m).den = D.gcd (N.eval 1).natAbs ∧
      multiplicity 2 D = d m ∧ multiplicity 2 (gamma T m).den = d m ∧
      red N = Polynomial.X^m := by
  obtain ⟨B,T,hB,hT⟩ := clocks_exist
  exact ⟨B,T,hB,hT,formal_111 hB hT⟩

#print axioms clocks_exist
#print axioms formal_111
#print axioms all_orders

theorem formal_unique {a : A} {τ : ℕ → A} {B B' : A⟦X⟧}
    (h : Formal a τ B) (h' : Formal a τ B') : B = B' := by
  obtain ⟨V,C,Q,hv,hc,hq,h0,hr⟩ := h
  obtain ⟨W,L,U,hw,hl,hu,ht,ht'⟩ := h'
  have he := direct_unique hv hw
  subst W
  have hy := ratio_unique hc hl
  subst L
  have hz : Q=U := by
    apply PowerSeries.ext
    intro i
    apply mul_left_cancel₀ (show (-4:A)^(i+1) ≠ 0 from
      pow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast (by decide : (4:ℕ) ≠ 0))))
    exact (hq i).symm.trans (hu i)
  subst U
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain _ | n := m
    · exact h0.trans ht.symm
    apply mul_left_cancel₀ (show (2:A)*((n+1:ℕ):A) ≠ 0 from
      mul_ne_zero (by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
        (by exact_mod_cast (Nat.succ_ne_zero n)))
    rw [(root_recurrence B Q h0 hr).2 n,(root_recurrence B' Q ht ht').2 n]
    congr 1
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun z => ((n+1+i:ℕ):A) * coeff (n+1-i-1) Q * z)
      (ih i (mem_range.mp hi))

theorem unique_clocks : (∃! B, PolyClock B) ∧ (∃! T, OrdinaryClock T) := by
  obtain ⟨B,T,hB,hT⟩ := clocks_exist
  exact ⟨⟨B,hB,fun _ h => formal_unique h hB⟩,⟨T,hT,fun _ h => formal_unique h hT⟩⟩

#print axioms unique_clocks

end OrbTowers30.Direct




namespace OrbTowers30.Ordinary
open PowerSeries
abbrev QP := Polynomial ℚ
noncomputable def evOne := Polynomial.evalRingHom (1:ℚ)
def ordinaryTau (i : ℕ) : ℚ := if i<2 then 0 else 2^(i-1)

/-- The specialized exponential generating series, independently of the ratio. -/
noncomputable def ordinarySeries : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => ordinaryTau n / (n.factorial:ℚ))

theorem ordinary_formula :
    2 * ordinarySeries = rescale (2:ℚ) (exp ℚ) - 1 - 2 * X := by
  apply PowerSeries.ext
  intro n
  rw [two_mul,two_mul,map_add,map_sub,map_sub,map_add,coeff_rescale,coeff_exp,coeff_one,coeff_X]
  unfold ordinarySeries
  rw [coeff_mk]
  by_cases hn : n < 2
  · interval_cases n <;> norm_num [ordinaryTau]
  · rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1)]
    unfold ordinaryTau
    rw [ite_eq_right hn,Algebra.algebraMap_self_apply,
      show (2:ℚ)^n = 2^(n-1) * 2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    ring

theorem ordinary_ode :
    2 * ((1+X+ordinarySeries)*derivative ordinarySeries) =
      rescale (4:ℚ) (exp ℚ) - 1 := by
  have h := ordinary_formula
  have h2 : exp ℚ ^ 2 = rescale (2:ℚ) (exp ℚ) := by
    simpa using (PowerSeries.exp_pow_eq_rescale_exp (A:=ℚ) 2)
  have h4 : exp ℚ ^ 4 = rescale (4:ℚ) (exp ℚ) := by
    simpa using (PowerSeries.exp_pow_eq_rescale_exp (A:=ℚ) 4)
  rw [← h2] at h
  rw [← h4]
  have dh := congrArg (derivative (R := ℚ)) h
  simp only [two_mul,pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    derivative_exp,derivative_X,derivative_one] at dh
  have hd : derivative ordinarySeries = exp ℚ ^ 2 - 1 := by
    apply mul_left_cancel₀ (show (2:ℚ⟦X⟧) ≠ 0 by
      intro hz
      have h0 := congrArg constantCoeff hz
      rw [map_ofNat,map_zero] at h0
      norm_num at h0)
    linear_combination dh
  rw [hd]
  linear_combination (exp ℚ ^ 2 - 1) * h

#print axioms ordinary_formula
#print axioms ordinary_ode

theorem specialization_egf {τ : ℕ → QP} (h : (fun i => evOne (τ i)) = ordinaryTau) :
    PowerSeries.map evOne
      (PowerSeries.mk (fun n => Polynomial.C (1 / (n.factorial:ℚ)) * τ n)) = ordinarySeries := by
  have ht := h
  apply PowerSeries.ext
  intro n
  unfold ordinarySeries
  rw [coeff_map,coeff_mk,coeff_mk,map_mul]
  have he : evOne (τ n) = ordinaryTau n := congrFun ht n
  rw [he]
  have hv (x : ℚ) : evOne (Polynomial.C x) = x := by simp [evOne]
  rw [hv]
  ring

#print axioms specialization_egf

/-- In the ordinary tower the power-series argument is 2z−exp(2z)+1.
The fold substitution a=2 makes the exponential argument −2T. -/
theorem ordinary_argument {τ : ℕ → QP} (h : (fun i => evOne (τ i)) = ordinaryTau) :
    let t := PowerSeries.map evOne
       (PowerSeries.mk (fun n => Polynomial.C (1 / (n.factorial:ℚ)) * τ n));
    -(1 - (exp ℚ).subst (-(2 * t))) =
      (exp ℚ).subst (2 * X - rescale (2:ℚ) (exp ℚ) + 1) - 1 := by
  dsimp only
  rw [specialization_egf h,ordinary_formula]
  rw [show -(rescale (2:ℚ) (exp ℚ) - 1 - 2 * X) =
      2 * X - rescale (2:ℚ) (exp ℚ) + 1 by ring,neg_sub]

#print axioms ordinary_argument

end OrbTowers30.Ordinary



namespace OrbTowers30.Direct
open PowerSeries

theorem tower_specialization :
    let t := PowerSeries.map evOne
       (PowerSeries.mk (fun n => Polynomial.C (1 / (n.factorial:ℚ)) *
        foldedTau (1+Polynomial.X : QP) n));
    2 * t = rescale (2:ℚ) (exp ℚ) - 1 - 2 * X ∧
    2 * ((1+X+t)*derivative t) = rescale (4:ℚ) (exp ℚ) - 1 ∧
    -(1 - (exp ℚ).subst (-(2 * t))) =
      (exp ℚ).subst (2 * X - rescale (2:ℚ) (exp ℚ) + 1) - 1 := by
  have h := tau_at_one (foldedTau_spec (1+Polynomial.X : QP))
  have ht := OrbTowers30.Ordinary.specialization_egf (τ:=foldedTau (1+Polynomial.X : QP)) h
  dsimp only
  refine ⟨?_,?_,OrbTowers30.Ordinary.ordinary_argument (τ:=foldedTau (1+Polynomial.X : QP)) h⟩
  · exact (congrArg (fun z : ℚ⟦X⟧ => 2*z) ht).trans OrbTowers30.Ordinary.ordinary_formula
  · exact (congrArg (fun z : ℚ⟦X⟧ => 2*((1+X+z)*derivative z)) ht).trans OrbTowers30.Ordinary.ordinary_ode

#print axioms tower_specialization
end OrbTowers30.Direct


