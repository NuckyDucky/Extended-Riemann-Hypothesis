import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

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
