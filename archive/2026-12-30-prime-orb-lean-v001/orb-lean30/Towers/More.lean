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
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Dynamics.PeriodicPts.Defs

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




namespace OrbTowers30.Inversion
open Finset PowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]

/-- The residue of a derivative vanishes. This formulation only uses ordinary
power series and the coefficient of X^(n+1) after clearing the pole. -/
lemma const_residue (W U : A⟦X⟧) (hu : W*U = 1) (n : ℕ) :
    coeff (n+1) (derivative (X*W) * U^(n+2)) = 0 := by
  have hd := congrArg (derivative (R:=A)) hu
  simp only [Derivation.leibniz,smul_eq_mul,derivative_one] at hd
  have hwu : derivative W * U^2 = -derivative U := by
    have hh := congrArg (fun z => z * U) hd
    change (W * derivative U + U * derivative W) * U = 0*U at hh
    linear_combination hh - derivative U * hu
  have he : derivative (X*W) * U^(n+2) =
      U^(n+1) - X * (U^n * derivative U) := by
    rw [Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,pow_add,pow_succ]
    linear_combination X * U^n * hwu + U^n * U * hu
  rw [he,map_sub,coeff_succ_X_mul,sub_eq_zero]
  have hp := coeff_derivative (U^(n+1)) n
  rw [derivative_pow,Nat.add_sub_cancel,mul_assoc,coeff_natCast_mul, Nat.cast_succ] at hp
  apply mul_left_cancel₀ (show (n:A)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [hp,mul_comm]

omit [IsDomain A] [CharZero A] in
lemma zero_sub (G F : A⟦X⟧) (hg : constantCoeff G = 0) :
    constantCoeff (F.subst G) = constantCoeff F := by
  exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a:=G) hg F

/-- Formal change of variable in a coefficient. Peeling off a constant
and shifting by X reduces n at each step. -/
theorem change_variable (W U : A⟦X⟧) (hu : W*U = 1) (n : ℕ) (F : A⟦X⟧) :
    coeff n (F.subst (X*W) * (derivative (X*W) * U^(n+1))) = coeff n F := by
  have hz : constantCoeff (X*W) = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hz
  induction n generalizing F with
  | zero =>
    have hw := congrArg constantCoeff hu
    simp only [map_mul,map_one] at hw
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul,zero_sub _ _ hz,pow_one,
      Derivation.leibniz, smul_eq_mul,derivative_X,map_add,constantCoeff_X,zero_mul,
      zero_add,mul_one,hw]
  | succ n ih =>
    let T := PowerSeries.mk fun i => coeff (i+1) F
    have he : F = X*T + C (constantCoeff F) := eq_X_mul_shift_add_const F
    conv_lhs => rw [he]
    rw [subst_add hs,subst_mul hs,subst_X hs,subst_C,add_mul,map_add]
    change coeff (n+1) _ + coeff (n+1) (C (constantCoeff F) * _) = _
    rw [coeff_C_mul,const_residue W U hu n,mul_zero,add_zero]
    have hr : X * W * T.subst (X*W) * (derivative (X*W) * U^(n+1+1)) =
        X * (T.subst (X*W) * (derivative (X*W) * U^(n+1))) := by
      rw [pow_succ _ (n+1)]
      linear_combination X * T.subst (X*W) * derivative (X*W) * U^(n+1) * hu
    rw [hr,coeff_succ_X_mul,ih]
    exact coeff_mk _ _

#print axioms change_variable

/-- Lagrange inversion with strictly positive indices. D is the unit multiplying
the input coordinate, Z is its reciprocal. -/
theorem lagrange (G D Z : A⟦X⟧) (hg : constantCoeff G=0)
    (hi : (X * D).subst G = X) (hz : Z*D=1) (n r : ℕ) (hr : r ≤ n) :
    ((n+1:ℕ):A) * coeff (n+1) (G^(r+1)) =
      ((r+1:ℕ):A) * coeff (n-r) (Z^(n+1)) := by
  obtain ⟨W,rfl⟩ := X_dvd_iff.mpr hg
  let G := X*W
  have hs := HasSubst.of_constantCoeff_zero' hg
  let U := D.subst G
  rw [subst_mul hs, subst_X hs,mul_assoc] at hi
  have hwu : W*U=1 := mul_left_cancel₀ X_ne_zero (hi.trans (mul_one X).symm)
  have hzu : Z.subst G * U = 1 := by
    unfold U
    rw [← subst_mul hs,hz]
    rw [← coe_substAlgHom hs,map_one]
  have hv := change_variable W U hwu n (X^r * Z^(n+1))
  rw [subst_mul hs,subst_pow hs,subst_X hs,subst_pow hs] at hv
  have he : G^r * (Z.subst G)^(n+1) * (derivative G * U^(n+1)) =
      G^r * derivative G := by
    calc
      _ = G^r * derivative G * (Z.subst G * U)^(n+1) := by rw [mul_pow]; ring
      _ = _ := by rw [hzu,one_pow,mul_one]
  change coeff n (G^r * (Z.subst G)^(n+1) * (derivative G * U^(n+1))) = _ at hv
  rw [he,coeff_X_pow_mul',ite_eq_left hr] at hv
  have hp := coeff_derivative (G^(r+1)) n
  rw [derivative_pow,Nat.add_sub_cancel,mul_assoc,coeff_natCast_mul,hv] at hp
  rw [Nat.cast_succ, Nat.cast_succ,mul_comm _ (coeff (n+1) _)]
  simpa only [Nat.cast_succ] using hp.symm

#print axioms lagrange

section Binomial
omit [IsDomain A] [CharZero A]

noncomputable def bin (m : ℕ) : A⟦X⟧ :=
  PowerSeries.mk fun k => (-1:A)^k * ((m+k).choose k : A)

lemma bin_step (m : ℕ) : (1+X) * (bin (m+1) : A⟦X⟧) = bin m := by
  apply PowerSeries.ext
  intro k
  rw [add_mul,one_mul,map_add]
  cases k with
  | zero => simp [bin]
  | succ k =>
    rw [coeff_succ_X_mul]
    unfold bin
    rw [coeff_mk,coeff_mk,coeff_mk,show m+1+k=m+(k+1) by omega,
        show m+1+(k+1) = m+(k+1)+1 by omega, Nat.choose_succ_succ, Nat.cast_add,pow_succ]
    ring

lemma bin_first : (1+X) * (bin 0 : A⟦X⟧) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [add_mul,one_mul,map_add]
  cases k with
  | zero => simp [bin]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_one]
    simp [bin,pow_succ]

lemma bin_pow (m : ℕ) : (1+X)^(m+1) * (bin m : A⟦X⟧) = 1 := by
  induction m with
  | zero => rw [pow_one,bin_first]
  | succ m ih => rw [pow_succ,mul_assoc,bin_step,ih]

lemma inverse_bin (V Z : A⟦X⟧) (hv : constantCoeff V = 0) (hz : Z*(1+V)=1)
    (m : ℕ) : (bin m : A⟦X⟧).subst V = Z^(m+1) := by
  have hs := HasSubst.of_constantCoeff_zero' hv
  have h := congrArg (PowerSeries.substAlgHom (R:=A) hs) (bin_pow (A:=A) m)
  rw [map_mul,map_pow,map_add,map_one,coe_substAlgHom] at h
  change (1 + (X : A⟦X⟧).subst V)^(m+1) * (bin m : A⟦X⟧).subst V = 1 at h
  rw [subst_X hs] at h
  calc
    _ = (Z * (1+V))^(m+1) * (bin m : A⟦X⟧).subst V := by rw [hz,one_pow,one_mul]
    _ = _ := by rw [mul_pow,mul_assoc,h,mul_one]

lemma subst_coeff (F V : A⟦X⟧) (hv : constantCoeff V=0) (n : ℕ) :
    coeff n (F.subst V) = ∑ j ∈ range (n+1), coeff j F * coeff n (V^j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hv)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change j ∈ range (n+1)
  apply mem_range.mpr
  by_contra hn
  obtain ⟨W,hw⟩ := X_dvd_iff.mpr hv
  apply hj
  change coeff j F * coeff n (V^j) = 0
  rw [hw,mul_pow,coeff_X_pow_mul',ite_eq_right (by omega : ¬ j ≤ n),mul_zero]

noncomputable def expansion (V : A⟦X⟧) (m n : ℕ) :=
  ∑ k ∈ Icc 1 n, (-1:A)^k * ((m+k-1).choose k : A) * coeff n (V^k)

lemma inverse_coeff (V Z : A⟦X⟧) (hv : constantCoeff V = 0) (hz : Z*(1+V)=1)
    (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    coeff n (Z^m) = expansion V m n := by
  obtain _ | m := m
  · omega
  rw [← inverse_bin V Z hv hz,subst_coeff _ _ hv]
  unfold expansion
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ n+1 by omega)]
  have h0 : coeff n (1:A⟦X⟧) = 0 := by rw [coeff_one,ite_eq_right hn.ne']
  rw [sum_range_one,pow_zero,h0,mul_zero,zero_add]
  have he : Ico 1 (n+1) = Icc 1 n := by ext i; simp
  rw [he]
  apply sum_congr rfl
  intro k _
  unfold bin
  rw [coeff_mk,show m+1+k-1=m+k by omega]

end Binomial

#print axioms inverse_coeff

/-- Folded coefficients in u=t². -/
noncomputable def compress (F : A⟦X⟧) : A⟦X⟧ := PowerSeries.mk (fun m => coeff (2*m) F)
noncomputable def pairSum (G : A⟦X⟧) := compress (G + rescale (-1:A) G)
noncomputable def pairProd (G : A⟦X⟧) := compress (G * rescale (-1:A) G)

omit [IsDomain A] [CharZero A] in
lemma comp (F : A⟦X⟧) (n : ℕ) : coeff n (compress F) = coeff (2*n) F := coeff_mk _ _

omit [IsDomain A] [CharZero A] in
lemma pairCoeff (G : A⟦X⟧) (m : ℕ) :
    coeff m (pairSum G) = 2 * coeff (2*m) G := by
  unfold pairSum
  rw [comp,map_add,coeff_rescale,pow_mul,show (-1:A)^2 = 1 by ring,one_pow,one_mul,two_mul (coeff _ G)]

omit [IsDomain A] [CharZero A] in
lemma lift_pair (G : A⟦X⟧) :
    (pairSum G).subst (X^2 : A⟦X⟧) = G + rescale (-1:A) G := by
  apply PowerSeries.ext
  intro n
  rw [coeff_subst_X_pow (by decide : 2 ≠ 0),map_add,coeff_rescale]
  split
  · rename_i hd
    rw [pairCoeff,Nat.mul_div_cancel' hd]
    obtain ⟨k,rfl⟩ := hd
    rw [pow_mul,show (-1:A)^2 = 1 by ring,one_pow,one_mul,two_mul,Algebra.algebraMap_self_apply]
  · rename_i hd
    obtain ⟨k,rfl⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
    rw [pow_succ,pow_mul,show (-1:A)^2 = 1 by ring,one_pow,one_mul]
    ring

omit [IsDomain A] [CharZero A] in
lemma trace_product (G : A⟦X⟧) (m : ℕ) :
    2 * coeff m (pairProd G) =
      coeff m (pairSum G * pairSum G) - coeff m (pairSum (G^2)) := by
  have hs := HasSubst.X_pow (R:=A) (by decide : 2 ≠ 0)
  have ht : coeff (2*m) ((pairSum G * pairSum G).subst (X^2:A⟦X⟧)) =
      coeff m (pairSum G * pairSum G) := by
    rw [coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),Algebra.algebraMap_self_apply]
  rw [← ht,subst_mul hs,lift_pair]
  unfold pairProd pairSum
  rw [comp,comp,map_pow,← map_sub,two_mul,← map_add]
  congr 1
  ring

lemma lagrange_square (V G D Z : A⟦X⟧) (hv : constantCoeff V=0)
    (hg : constantCoeff G=0) (hi : (X*D).subst G = X)
    (hz : Z*D=1) (hd : D^2=1+V)
    (m : ℕ) (hm : 0 < m) (r : ℕ) (hr : r+1 < 2*m) :
    (m:A) * (2 * coeff (2*m) (G^(r+1))) =
      ((r+1:ℕ):A) * expansion V m (2*m-1-r) := by
  have ht := lagrange G D Z hg hi hz (2*m-1) r (by omega)
  have hi' : Z^2*(1+V)=1 := by rw [← hd,← mul_pow,hz,one_pow]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*m),pow_mul Z 2 m,
    inverse_coeff V _ hv hi' m _ hm (by omega),Nat.cast_mul,Nat.cast_ofNat] at ht
  rw [← ht]; ring

#print axioms trace_product
#print axioms lagrange_square


lemma inverse_unit (P : A⟦X⟧) (h0 : constantCoeff P=0) (h1 : coeff 1 P=1) :
    ∃ G : A⟦X⟧, constantCoeff G=0 ∧ coeff 1 G=1 ∧ P.subst G=X ∧ G.subst P=X := by
  have hu : IsUnit (coeff 1 P) := h1.symm ▸ isUnit_one
  have hh : hu.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec,Units.val_one,h1]
  have he := coeff_one_substInvOfIsUnit P hu
  rw [hh,inv_one,Units.val_one] at he
  exact ⟨_,constantCoeff_substInvOfIsUnit P hu,he,
    subst_substInvOfIsUnit_right P h0 hu,subst_substInvOfIsUnit_left P h0 hu⟩

/-- The two formal inverse maps exist over any domain in which 2 is a unit.
The two equations with X are genuine two-sided substitution identities. -/
theorem inverse_exists (V : A⟦X⟧) (hv : constantCoeff V = 0)
    (Z : A⟦X⟧) (hz0 : coeff 0 Z = 1) (hz : (1+V)*(Z*Z)=1) :
    ∃ D G : A⟦X⟧, constantCoeff D=1 ∧ D^2=1+V ∧ Z*D=1 ∧
      constantCoeff G=0 ∧ coeff 1 G=1 ∧ (X*D).subst G=X ∧ G.subst (X*D)=X := by
  let D := (1+V)*Z
  have hd0 : constantCoeff D=1 := by
    rw [coeff_zero_eq_constantCoeff] at hz0
    simp [D,hv,hz0]
  have hd : D^2=1+V := by
    unfold D
    linear_combination (1+V)*hz
  have hi : Z*D=1 := by
    unfold D
    linear_combination hz
  have h0 : constantCoeff (X*D) = 0 := by simp
  have h1 : coeff 1 (X*D) = 1 := by rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff,hd0]
  obtain ⟨G,hg⟩ := inverse_unit (X*D) h0 h1
  exact ⟨D,G,hd0,hd,hi,hg⟩

lemma trace_first (G : A⟦X⟧) (hg : constantCoeff G = 0) (hg1 : coeff 1 G = 1) :
    coeff 1 (pairSum (G^2)) = 2 := by
  rw [pairCoeff,pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i G * coeff j G)]
  norm_num [sum_range_succ,hg1,coeff_zero_eq_constantCoeff,hg]

#print axioms inverse_exists
#print axioms trace_first
end OrbTowers30.Inversion



namespace OrbTowers30.FoldSeries
open PowerSeries Finset
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℚ A]

noncomputable def egf (τ : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun n => τ n * algebraMap ℚ A (1/(n.factorial:ℚ))

noncomputable def scaled (a : A) (τ : ℕ → A) := C (-a) * rescale (2:A) (egf τ)
noncomputable def y (a : A) : A⟦X⟧ := C (-4*a) * X^2

lemma exp_zero (U : A⟦X⟧) (hu : constantCoeff U=0) :
    constantCoeff ((exp A).subst U) = 1 := by
  have h : constantCoeff ((exp A).subst U) = algebraMap A A (constantCoeff (exp A)) :=
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a:=U) hu (exp A)
  rw [h,constantCoeff_exp,map_one]

lemma only_constant (F : A⟦X⟧) (hc : constantCoeff F=1) (hd : derivative F=0) :
    F=1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have h := coeff_derivative F n
    rw [hd,map_zero] at h
    rw [coeff_one,ite_eq_right (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp h.symm).resolve_right
      (show (n:A)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)

/-- A formal first-order uniqueness argument avoids composition of logarithms. -/
lemma exp_factor (P R B : A⟦X⟧) (hp : constantCoeff P=0) (hr : constantCoeff R=0)
    (hb : constantCoeff B=1) (hd : B * derivative (P-R) = derivative B) :
    (exp A).subst P = B * (exp A).subst R := by
  have hs := HasSubst.of_constantCoeff_zero' hp
  have ht := HasSubst.of_constantCoeff_zero' hr
  have hn : constantCoeff (-P)=0 := by simp [hp]
  have hu := HasSubst.of_constantCoeff_zero' hn
  have hinv : (exp A).subst P * (exp A).subst (-P) = 1 := by
    apply only_constant
    · rw [map_mul,exp_zero P hp,exp_zero _ hn,mul_one]
    · rw [Derivation.leibniz,derivative_subst hs,derivative_subst hu,derivative_exp,map_neg,
        smul_eq_mul,smul_eq_mul]
      ring
  have he : (B * (exp A).subst R) * (exp A).subst (-P) = 1 := by
    apply only_constant
    · rw [map_mul,map_mul,hb,exp_zero R hr,exp_zero _ hn,one_mul,mul_one]
    · rw [Derivation.leibniz,Derivation.leibniz,derivative_subst ht,derivative_subst hu,
        derivative_exp,map_neg,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← hd,map_sub]
      ring
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hinv) (hinv.trans he.symm)

lemma egf_clear (τ : ℕ → A) (n : ℕ) :
    (n.factorial:A) * coeff n (egf τ) = τ n := by
  have hf := congrArg (algebraMap ℚ A) (show (n.factorial:ℚ) * (1/(n.factorial:ℚ))=1 by
    rw [mul_one_div_cancel (by exact_mod_cast (Nat.factorial_pos n).ne')])
  rw [map_mul,map_natCast,map_one] at hf
  unfold egf
  rw [coeff_mk,mul_left_comm,hf,mul_one]

lemma scaled_clear (a : A) (τ : ℕ → A) (n : ℕ) :
    (n.factorial:A)*coeff n (scaled a τ) = -a * 2^n * τ n := by
  unfold scaled
  rw [coeff_C_mul,coeff_rescale,mul_left_comm,mul_left_comm (n.factorial:A),egf_clear,mul_assoc]

def Diff (a : A) (τ : ℕ → A) (K : A⟦X⟧) :=
  coeff 0 K = 0 ∧
  (∀ m : ℕ, 1 ≤ m → ((2*m+1).factorial:A) * coeff (2*m-1) K = 2^(2*m-1) * τ (2*m+1)) ∧
  (∀ m : ℕ, 1 ≤ m → (m:A) * ((2*m).factorial:A) * coeff (2*m-2) K =
     (m:A) * (2^(2*m-2) * τ (2*m)) - ((2*m).factorial:A) * (2^(2*m-2) * a^(m-1)))

omit [IsDomain A] [CharZero A] [Algebra ℚ A] in
lemma ycoeff (a : A) (F : A⟦X⟧) (n : ℕ) :
    coeff n (y a * F) = if 2 ≤ n then -4*a * coeff (n-2) F else 0 := by
  unfold y
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp

lemma even_log (a : A) (τ : ℕ → A) (K : A⟦X⟧) (hk : Diff a τ K)
    (m : ℕ) (hm : 1 ≤ m) :
    (m:A) * coeff (2*m) (scaled a τ - y a * K) = -(4*a)^m := by
  have hx := scaled_clear a τ (2*m)
  have hy := hk.2.2 m hm
  have hp : (2:A)^(2*m) = 4*2^(2*m-2) := by
    rw [show (4:A)=2^2 by ring,← pow_add,show 2+(2*m-2)=2*m by omega]
  rw [hp] at hx
  apply mul_left_cancel₀ (show ((2*m).factorial:A) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [map_sub,ycoeff,ite_eq_left (by omega : 2 ≤ 2*m),mul_pow,
      show (4:A)^m = 4*2^(2*m-2) by rw [← hp,pow_mul]; ring,
      show a^m = a * a^(m-1) by rw [← pow_succ',Nat.sub_add_cancel hm]]
  linear_combination (m:A)*hx + 4*a*hy

lemma odd_log (a : A) (τ : ℕ → A) (K : A⟦X⟧) (hk : Diff a τ K) (h1 : τ 1 = 0)
    (m : ℕ) : coeff (2*m+1) (scaled a τ - y a * K) = 0 := by
  have hx := scaled_clear a τ (2*m+1)
  apply mul_left_cancel₀ (show ((2*m+1).factorial:A) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [map_sub,ycoeff,mul_zero]
  by_cases hm : 1 ≤ m
  · have hy := hk.2.1 m hm
    rw [ite_eq_left (by omega : 2 ≤ 2*m+1),show 2*m+1-2 = 2*m-1 by omega]
    rw [show (2:A)^(2*m+1)=4*2^(2*m-1) by
      rw [show (4:A)=2^2 by ring,← pow_add,show 2+(2*m-1)=2*m+1 by omega]] at hx
    linear_combination hx + 4*a*hy
  · obtain rfl : m = 0 := by omega
    simpa [h1] using hx

omit [IsDomain A] [CharZero A] [Algebra ℚ A] in
lemma euler_coeff (G : A⟦X⟧) (n : ℕ) :
    coeff n (X * derivative G) = (n:A)*coeff n G := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma log_ode (a : A) (τ : ℕ → A) (K : A⟦X⟧) (hk : Diff a τ K) (h1 : τ 1 = 0) :
    (1+y a) * derivative (scaled a τ - y a * K) = derivative (1+y a) := by
  let U := scaled a τ - y a*K
  have he (m : ℕ) (hm : 1 ≤ m) :
      coeff (2*m) (X * derivative U) = -2 * (4*a)^m := by
    rw [euler_coeff,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,even_log a τ K hk m hm]
    ring
  have ho (m : ℕ) : coeff (2*m+1) (X * derivative U) = 0 := by
    rw [euler_coeff,odd_log a τ K hk h1 m,mul_zero]
  apply mul_left_cancel₀ (show (X:A⟦X⟧) ≠ 0 from X_ne_zero)
  change X * ((1+y a) * derivative U) = _
  rw [mul_left_comm,add_mul,one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add,ycoeff,euler_coeff (1+y a),map_add,coeff_one,y,coeff_C_mul_X_pow]
  by_cases h : 2 ∣ n
  · obtain ⟨m,rfl⟩ := h
    by_cases hm : m=0
    · subst m; norm_num [euler_coeff]
    by_cases h2 : m=1
    · subst m
      rw [he 1 (by decide)]
      norm_num [euler_coeff]
    rw [he m (by omega),ite_eq_left (by omega : 2 ≤ 2*m),
      show 2*m-2=2*(m-1) by omega, he (m-1) (by omega),
      ite_eq_right (by omega : 2*m ≠ 0),ite_eq_right (by omega : 2*m ≠ 2),
      show (4*a)^m = (4*a)*(4*a)^(m-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]]
    ring
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m+1 := ⟨n/2,by omega⟩
    rw [ho,ite_eq_right (by omega : 2*m+1 ≠ 0),ite_eq_right (by omega : 2*m+1 ≠ 2)]
    split
    · rw [show 2*m+1-2=2*(m-1)+1 by omega,ho]
      ring
    · ring

#print axioms log_ode

omit [IsDomain A] [CharZero A] [Algebra ℚ A] in
lemma ypow (a : A) (K : A⟦X⟧) (k n : ℕ) :
    coeff n ((y a * K)^k) =
      if 2*k ≤ n then (-4*a)^k * coeff (n-2*k) (K^k) else 0 := by
  unfold y
  rw [mul_pow,mul_pow,← pow_mul,← map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp

def Terms (a : A) (K : A⟦X⟧) (b : ℕ → ℕ → A) :=
  ∀ n j, 2*j ≤ n → ((j+1).factorial:A) * b n j =
      (-4*a)^j * coeff (n-2*j) (K^(j+1))

noncomputable def E (b : ℕ → ℕ → A) (n : ℕ) := ∑ j ∈ range (n/2+1), b n j

lemma exp_partial (a : A) (K : A⟦X⟧) (n : ℕ) :
    coeff n ((exp A).subst (y a * K)) =
      ∑ j ∈ range (n/2+1), coeff j (exp A) * coeff n ((y a*K)^j) := by
  have hz : constantCoeff (y a*K) = 0 := by simp [y]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hz)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change j ∈ range (n/2+1)
  apply mem_range.mpr
  by_contra hn
  apply hj
  change coeff j (exp A) * coeff n ((y a*K)^j) = 0
  rw [ypow,ite_eq_right (by omega : ¬ 2*j ≤ n),mul_zero]

lemma exp_next (a : A) (K : A⟦X⟧) (b : ℕ → ℕ → A) (hb : Terms a K b)
    (n j : ℕ) (hj : j < n/2) :
    coeff (j+1) (exp A) * coeff n ((y a*K)^(j+1)) = -4*a*b (n-2) j := by
  have hf := congrArg (algebraMap ℚ A) (show (((j+1).factorial):ℚ) *
    (1/((j+1).factorial:ℚ))=1 by rw [mul_one_div_cancel (by exact_mod_cast (Nat.factorial_pos _).ne')])
  rw [map_mul,map_natCast,map_one] at hf
  apply mul_left_cancel₀ (show ((j+1).factorial:A) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [coeff_exp,← mul_assoc,hf,one_mul,ypow,ite_eq_left (by omega : 2*(j+1) ≤ n),
      show n-2*(j+1)=n-2-2*j by omega,mul_left_comm ((j+1).factorial:A),
      hb (n-2) j (by omega),pow_succ' (-4*a),mul_assoc]

lemma exp_exact (a : A) (K : A⟦X⟧) (b : ℕ → ℕ → A) (hb : Terms a K b) :
    (exp A).subst (y a*K) = 1 + y a * PowerSeries.mk (E b) := by
  apply PowerSeries.ext
  intro n
  rw [exp_partial,sum_range_succ',map_add,ycoeff,coeff_zero_eq_constantCoeff_apply,
      constantCoeff_exp,pow_zero,one_mul,add_comm]
  congr 1
  split
  · rw [coeff_mk,E,show (n-2)/2+1=n/2 by omega,mul_sum]
    apply sum_congr rfl
    intro j hj
    exact exp_next a K b hb n j (mem_range.mp hj)
  · rw [show n/2=0 by omega,sum_range_zero]

theorem fold_exp (a : A) (τ : ℕ → A) (K : A⟦X⟧) (b : ℕ → ℕ → A)
    (V : A⟦X⟧) (h0 : τ 0=0) (h1 : τ 1=0) (hk : Diff a τ K)
    (hb : Terms a K b)
    (hv : ∀ n, coeff n V = E b n - if 2 ≤ n then 4*a*E b (n-2) else 0) :
    1 - (exp A).subst (scaled a τ) = C (4*a) * X^2 * (1+V) := by
  have hp : constantCoeff (scaled a τ)=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [h0] using scaled_clear a τ 0
  have hr : constantCoeff (y a*K)=0 := by simp [y]
  have hy : constantCoeff (1+y a)=1 := by simp [y]
  have he : V = (1+y a)*PowerSeries.mk (E b) := by
    apply PowerSeries.ext
    intro n
    rw [hv,add_mul,one_mul,map_add,coeff_mk,ycoeff,coeff_mk]
    split <;> ring
  rw [exp_factor _ _ _ hp hr hy (log_ode a τ K hk h1),exp_exact a K b hb,he]
  unfold y
  rw [neg_mul,map_neg]
  ring

#print axioms fold_exp
end OrbTowers30.FoldSeries


namespace OrbTowers30.Realization
open PowerSeries Inversion Direct
variable {A : Type*} [CommRing A] [CharZero A] [IsDomain A] [Algebra ℚ A]

lemma actual_traces (V G D Z : A⟦X⟧) (hv : constantCoeff V=0)
    (hg : constantCoeff G=0) (hg1 : coeff 1 G=1) (hi : (X*D).subst G = X)
    (hz : Z*D=1) (hd : D^2=1+V) :
    Traces V (pairSum G) (pairSum (G^2)) (pairProd G) := by
  refine ⟨?_,?_,trace_first G hg hg1,?_,?_,trace_product G⟩
  · simp [pairCoeff,coeff_zero_eq_constantCoeff,hg]
  · unfold pairProd
    rw [comp,show 2*0=0 by decide,coeff_zero_eq_constantCoeff,map_mul,hg,zero_mul]
  · intro m hm
    rw [pairCoeff]
    simpa [Inversion.expansion,Reversion.expansion] using lagrange_square V G D Z hv hg hi hz hd m hm 0 (by omega)
  · intro m hm
    rw [pairCoeff]
    have h := lagrange_square V G D Z hv hg hi hz hd m (by omega) 1 (by omega)
    rw [show 2*m-1-1=2*m-2 by omega] at h
    norm_num at h
    exact h

lemma lift_prod (G : A⟦X⟧) :
    (pairProd G).subst (X^2:A⟦X⟧) = G * rescale (-1:A) G := by
  have h : 2 * pairProd G = pairSum G * pairSum G - pairSum (G^2) := by
    apply PowerSeries.ext
    intro m
    rw [two_mul,map_add,← two_mul,map_sub,trace_product]
  have hs := HasSubst.X_pow (R:=A) (by decide : 2 ≠ 0)
  have e := congrArg (PowerSeries.substAlgHom (R:=A) hs) h
  rw [map_mul,map_ofNat,map_sub,map_mul,coe_substAlgHom] at e
  change 2 * (pairProd G).subst (X^2:A⟦X⟧) = (pairSum G).subst (X^2:A⟦X⟧) *
    (pairSum G).subst (X^2:A⟦X⟧) - (pairSum (G^2)).subst (X^2:A⟦X⟧) at e
  rw [lift_pair,lift_pair,map_pow] at e
  apply mul_left_cancel₀ (show (2:A⟦X⟧) ≠ 0 by
    intro h2
    have he := congrArg constantCoeff h2
    rw [map_ofNat,map_zero] at he
    norm_num at he)
  rw [e]
  ring

lemma ratio_laurent (G B C' Q Y D : A⟦X⟧)
    (hg1 : coeff 1 G=1) (hc0 : coeff 0 C'=1) (hy0 : coeff 0 Y=1)
    (hs : Scale C' Q) (hb0 : coeff 0 B=1) (hb : (1+X*Q)*(B*B)=1)
    (hsum : pairSum G = 2 * (X*D)) (hprod : pairProd G = -(X*Y))
    (hc : C' * (Y + X*(D*D)) = Y*Y) :
    2 * (rescale (-4:A) B).subst (X^2:A⟦X⟧) * (G * rescale (-1:A) G) =
      X * (rescale (-1:A) G - G) := by
  let H := rescale (-4:A) B
  have hscale : rescale (-4:A) (1 + X*Q) = C' := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [coeff_rescale,coeff_zero_eq_constantCoeff] at hc0 ⊢; exact hc0.symm
    | succ n =>
      rw [coeff_rescale,map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero n),
        zero_add,coeff_succ_X_mul,hs n]
  have hh := congrArg (rescale (-4:A)) hb
  rw [map_mul,hscale,map_mul,map_one] at hh
  have hh' : H^2*Y^2 = Y + X*(D*D) := by
    rw [pow_two,pow_two,← hc,← mul_assoc,mul_comm _ C']
    change C' * (rescale (-4:A) B * rescale (-4:A) B) * _ = _
    rw [hh,one_mul]
  let f := PowerSeries.substAlgHom (R:=A) (HasSubst.X_pow (R:=A) (by decide : 2 ≠ 0))
  have fx : f X = X^2 := substAlgHom_X (HasSubst.X_pow (by decide : 2 ≠ 0))
  have fe : G + rescale (-1:A) G = 2*(X^2*f D) := by
    rw [← lift_pair,hsum]
    rw [← coe_substAlgHom (HasSubst.X_pow (R:=A) (by decide : 2 ≠ 0))]
    change f (2*(X*D)) = _
    rw [map_mul,map_ofNat,map_mul,fx]
  have fp : G * rescale (-1:A) G = -(X^2*f Y) := by
    rw [← lift_prod,hprod]
    rw [← coe_substAlgHom (HasSubst.X_pow (R:=A) (by decide : 2 ≠ 0))]
    change f (-(X*Y)) = _
    rw [map_neg,map_mul,fx]
  have ff := congrArg f hh'
  rw [map_mul,map_pow,map_pow,map_add,map_mul,map_mul,fx] at ff
  have sq : (2 * (X * (f H * f Y)))^2 = (G - rescale (-1:A) G)^2 := by
    calc
      _ = 4*X^2*(f H^2*f Y^2) := by ring
      _ = (G + rescale (-1:A) G)^2 - 4*(G*rescale (-1:A) G) := by
        rw [ff,fe,fp]; ring
      _ = _ := by ring
  have hp : 2 * (X * (f H * f Y)) = G - rescale (-1:A) G := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with h | h
    · exact h
    have e := congrArg (coeff 1) h
    rw [two_mul,map_add,coeff_succ_X_mul,map_neg,map_sub,coeff_rescale,hg1] at e
    have eh : coeff 0 (f H * f Y)=1 := by
      rw [← map_mul]
      unfold f
      rw [coe_substAlgHom]
      change coeff 0 ((H*Y).subst (X^2:A⟦X⟧)) = 1
      rw [coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_zero 2),
        Nat.zero_div,Algebra.algebraMap_self_apply,coeff_zero_eq_constantCoeff,map_mul]
      rw [coeff_zero_eq_constantCoeff] at hy0 hb0
      unfold H
      rw [hy0,mul_one,← coeff_zero_eq_constantCoeff_apply,coeff_rescale,
        pow_zero,one_mul,coeff_zero_eq_constantCoeff,hb0]
    rw [eh] at e
    exfalso
    norm_num at e
  rw [← coe_substAlgHom (HasSubst.X_pow (R:=A) (by decide : 2 ≠ 0))]
  change 2 * f H * _ = _
  rw [fp,← neg_sub G,← hp]
  ring

def BranchClock (a : A) (τ : ℕ → A) (B : A⟦X⟧) :=
  ∃ D G : A⟦X⟧, constantCoeff D=1 ∧ constantCoeff G=0 ∧ coeff 1 G=1 ∧
    (X*D).subst G=X ∧ G.subst (X*D)=X ∧
    1 - (exp A).subst (FoldSeries.scaled a τ) = C (4*a) * (X*D)^2 ∧
    2 * (rescale (-4:A) B).subst (X^2:A⟦X⟧) * (G * rescale (-1:A) G) =
      X * (rescale (-1:A) G - G)

theorem branch_clock (a : A) (τ : ℕ → A) (B : A⟦X⟧) (ht : Tau a τ)
    (hb : Formal a τ B) : BranchClock a τ B := by
  obtain ⟨V,C',Q,hv,hc,hscale,hb0,hb⟩ := hb
  have hv0 := (initial_coeffs _ _ ht hv).1
  have hv0' := hv0
  rw [coeff_zero_eq_constantCoeff] at hv0'
  obtain ⟨U,hu⟩ := X_dvd_iff.mpr hv0'
  have two : (2:A) * algebraMap ℚ A (1/2) = 1 := by
    simpa only [map_mul,map_one,map_ofNat] using
      congrArg (algebraMap ℚ A) (show (2:ℚ) * (1/2)=1 by norm_num)
  obtain ⟨Z,hz0,hz⟩ := has_root _ two U
  rw [← hu] at hz
  obtain ⟨J,G,hj,hd,hz',hg,hg1,hi,hj'⟩ := inverse_exists V hv0' Z hz0 hz
  refine ⟨J,G,hj,hg,hg1,hi,hj',?_,?_⟩
  · obtain ⟨K,hk,b,hb',he⟩ := hv
    rw [FoldSeries.fold_exp a τ K b V ht.1 ht.2.1 hk hb' he,mul_pow,hd,mul_assoc]
  obtain ⟨S,T,P,Y,D,ht',hy,hd',he⟩ := hc
  obtain ⟨hs,hp⟩ := traces_unique ht' (actual_traces V G J Z hv0' hg hg1 hi hz' hd)
  have hy0 : coeff 0 Y=1 := by rw [hy,(trace_low ht' hv0).2.1,neg_neg]
  have hc0 : coeff 0 C'=1 := by
    rw [coeff_zero_eq_constantCoeff] at hy0 ⊢
    simpa [hy0] using congrArg constantCoeff he
  apply ratio_laurent G B C' Q Y D hg1 hc0 hy0 hscale hb0 hb _ _ he
  · rw [← hs]
    apply PowerSeries.ext
    intro m
    cases m with
    | zero => rw [ht'.s0,coeff_zero_eq_constantCoeff]; simp
    | succ m => rw [two_mul,map_add,coeff_succ_X_mul,← two_mul,hd']
  · rw [← hp]
    apply PowerSeries.ext
    intro m
    cases m with
    | zero => rw [ht'.p0,coeff_zero_eq_constantCoeff]; simp
    | succ m => rw [map_neg,coeff_succ_X_mul,hy,neg_neg]

#print axioms actual_traces
#print axioms ratio_laurent
#print axioms branch_clock
end OrbTowers30.Realization



namespace OrbTowers30.Realization
open PowerSeries Finset Direct FoldSeries
variable {A : Type*} [CommRing A] [CharZero A] [IsDomain A] [Algebra ℚ A]

lemma clear_diff (τ : ℕ → A) (n : ℕ) :
    (n.factorial:A) * coeff n (derivative (egf τ)) = τ (n+1) := by
  have h := egf_clear τ (n+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  rw [coeff_derivative,← h]
  ring

lemma clear_convolution (a : A) (τ : ℕ → A) (ht : Tau a τ) (n : ℕ) :
    (n.factorial:A) * coeff n (egf τ * derivative (egf τ)) =
      ∑ k ∈ Ico 2 n, (n.choose k:A) * τ k * τ (n-k+1) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => coeff k (egf τ) * coeff j (derivative (egf τ))),mul_sum]
  calc
    _ = ∑ k ∈ range (n+1), (n.choose k:A) * τ k * τ (n-k+1) := by
      apply sum_congr rfl
      intro k hk
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      have h : (n.choose k:A) * k.factorial * (n-k).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      rw [← h,← egf_clear τ k,← clear_diff τ (n-k)]
      ring
    _ = _ := by
      symm
      apply sum_subset
      · intro k hk
        rw [mem_Ico] at hk
        exact mem_range.mpr (by omega)
      intro k hk hx
      rw [mem_Ico] at hx
      rw [mem_range] at hk
      rcases (show k=0 ∨ k=1 ∨ k=n by omega) with rfl|rfl|rfl <;> simp [ht.1,ht.2.1]

theorem formal_ode (a : A) (τ : ℕ → A) (ht : Tau a τ) :
    C a * ((1+X+egf τ) * derivative (egf τ)) = rescale (2*a) (exp A) - 1 := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (show (n.factorial:A) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne')
  rw [coeff_C_mul,mul_left_comm,add_mul,add_mul,one_mul,map_add,map_add,mul_add,mul_add (n.factorial:A),
    clear_diff,clear_convolution a τ ht,map_sub,coeff_rescale,coeff_one]
  cases n with
  | zero =>
    simp [ht.2.1,coeff_zero_eq_constantCoeff,constantCoeff_exp]
  | succ n =>
    have hx : ((n+1).factorial:A)*coeff (n+1) (X * derivative (egf τ)) =
        ((n+1:ℕ):A) * τ (n+1) := by
      rw [coeff_succ_X_mul,Nat.factorial_succ,Nat.cast_mul,mul_assoc,clear_diff]
    have hf : ((n+1).factorial:A) * coeff (n+1) (exp A) = 1 := by
      rw [coeff_exp]
      simpa only [map_mul,map_natCast,map_one] using congrArg (algebraMap ℚ A)
        (show ((n+1).factorial:ℚ)*(1/((n+1).factorial:ℚ))=1 by
          rw [mul_one_div_cancel (by exact_mod_cast (Nat.factorial_pos _).ne')])
    rw [hx,ite_eq_right (Nat.succ_ne_zero n),sub_zero,mul_left_comm _ ((2*a)^(n+1)),hf,
      ht.2.2 (n+1) (by omega),Nat.add_sub_cancel,mul_pow,pow_succ a]
    ring

theorem paper_clocks :
    ∃ B T, PolyClock B ∧ OrdinaryClock T ∧
      BranchClock (1+Polynomial.X : QP) (foldedTau (1+Polynomial.X)) B ∧
      BranchClock (2:ℚ) ordinaryTau T ∧ ∀ m : ℕ, 1 ≤ m →
    (gamma B m).eval 1 = gamma T m ∧
    ∃ D : ℕ, ∃ N : ZP, LeastDen (gamma B m) D N ∧
      (gamma T m).den ∣ D ∧ D / (gamma T m).den = D.gcd (N.eval 1).natAbs ∧
      multiplicity 2 D = d m ∧ multiplicity 2 (gamma T m).den = d m ∧
      red N = Polynomial.X^m := by
  obtain ⟨B,T,hB,hT,h⟩ := all_orders
  have ht := foldedTau_spec (1+Polynomial.X : QP)
  have ho := map_tau evOne ht
  rw [show evOne (1+Polynomial.X) = 2 by norm_num [evOne],tau_at_one ht] at ho
  exact ⟨B,T,hB,hT,branch_clock _ _ _ ht hB,branch_clock _ _ _ ho hT,h⟩

#print axioms formal_ode
#print axioms paper_clocks
end OrbTowers30.Realization



namespace OrbTowers30.Realization
open PowerSeries Direct
variable {A : Type*} [CommRing A] [CharZero A] [IsDomain A] [Algebra ℚ A]

lemma branch_unique {a : A} (ha : a ≠ 0) {τ : ℕ → A} {B B' : A⟦X⟧}
    (h : BranchClock a τ B) (h' : BranchClock a τ B') : B=B' := by
  obtain ⟨D,G,d0,g0,g1,i,j,e,c⟩ := h
  obtain ⟨D',G',d0',g0',_,i',_,e',c'⟩ := h'
  have ne : C (4*a) ≠ (0:A⟦X⟧) := by
    intro hx
    have hx' := congrArg constantCoeff hx
    simp [ha] at hx'
  have he := mul_left_cancel₀ ne (e.symm.trans e')
  rw [mul_pow,mul_pow] at he
  have dd : D=D' := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) he) with h|h
    · exact h
    have hn := congrArg constantCoeff h
    rw [map_neg,d0,d0'] at hn
    norm_num at hn
  subst D'
  have gg : G=G' := by
    have hd : constantCoeff (X*D)=0 := by simp
    have hv := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hd)
      (HasSubst.of_constantCoeff_zero' g0') G
    rw [i',j,subst_X (HasSubst.of_constantCoeff_zero' g0'),X_subst] at hv
    exact hv.symm
  subst G'
  have ng : G ≠ 0 := by intro hg; simp [hg] at g1
  have nr : rescale (-1:A) G ≠ 0 := by
    intro hr
    have h1 := congrArg (coeff 1) hr
    rw [coeff_rescale,g1,map_zero] at h1
    norm_num at h1
  have hh := mul_left_cancel₀ (show (2:A⟦X⟧) ≠ 0 by
    intro h2
    have he := congrArg constantCoeff h2
    rw [map_ofNat,map_zero] at he
    norm_num at he)
    (mul_right_cancel₀ (mul_ne_zero ng nr) (c.trans c'.symm))
  apply PowerSeries.ext
  intro n
  have hc := congrArg (coeff (2*n)) hh
  simp only [coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),Algebra.algebraMap_self_apply,coeff_rescale] at hc
  exact mul_left_cancel₀ (pow_ne_zero n (show (-4:A) ≠ 0 by norm_num)) hc

theorem branch_111 {B : QP⟦X⟧} {T : ℚ⟦X⟧}
    (hB : BranchClock (1+Polynomial.X : QP) (foldedTau (1+Polynomial.X)) B)
    (hT : BranchClock (2:ℚ) ordinaryTau T) (m : ℕ) (hm : 1 ≤ m) :
    (gamma B m).eval 1 = gamma T m ∧
    ∃ D : ℕ, ∃ N : ZP, LeastDen (gamma B m) D N ∧
      (gamma T m).den ∣ D ∧ D / (gamma T m).den = D.gcd (N.eval 1).natAbs ∧
      multiplicity 2 D = d m ∧ multiplicity 2 (gamma T m).den = d m ∧
      red N = Polynomial.X^m := by
  obtain ⟨P,R,_,_,hp,hr,h⟩ := paper_clocks
  have ha : (1+Polynomial.X : QP) ≠ 0 := by
    intro hx
    have hh := congrArg evOne hx
    norm_num [evOne] at hh
  rw [branch_unique ha hB hp,branch_unique (by norm_num : (2:ℚ) ≠ 0) hT hr]
  exact h m hm

#print axioms branch_unique
#print axioms branch_111
end OrbTowers30.Realization



namespace OrbTowers30.ComplexFold
open Complex Filter
open scoped Topology
noncomputable section

lemma inverse_at {f : ℂ → ℂ} {x y : ℂ} (ha : AnalyticAt ℂ f x)
    (he : f x = y) (hd : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g y ∧ g y=x ∧
      (∀ᶠ z in 𝓝 x, g (f z)=z) ∧ (∀ᶠ z in 𝓝 y, f (g z)=z) := by
  subst y
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hl : ∀ᶠ z in 𝓝 x, g (f z)=z := ha.hasStrictDerivAt.eventually_left_inverse hd
  exact ⟨g,ha.analyticAt_localInverse hd,hl.self_of_nhds,hl,
    ha.hasStrictDerivAt.eventually_right_inverse hd⟩

def radiusMap (x : ℂ) := x / cos x

lemma regular (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    deriv radiusMap d ≠ 0 := by
  have hc : cos d ≠ 0 := by rwa [hd]
  have he := ((hasDerivAt_id' d).fun_div (Complex.hasDerivAt_cos d) hc).deriv
  unfold radiusMap
  rw [he,hd]
  apply div_ne_zero _ (pow_ne_zero _ h0)
  rw [show 1*d-d*(-sin d)=d*(1+sin d) by ring]
  exact mul_ne_zero h0 ha

lemma coord_exp (r : ℂ → ℂ) (ar : AnalyticAt ℂ r 1)
    (er : ∀ᶠ y in 𝓝 1, radiusMap (r y)=y) :
    AnalyticAt ℂ (r ∘ exp) 0 ∧ ∀ᶠ w in 𝓝 0, radiusMap (r (exp w))=exp w := by
  have ae : AnalyticAt ℂ exp (0:ℂ) := analyticAt_cexp
  have ar' : AnalyticAt ℂ r (exp 0) := by rwa [Complex.exp_zero]
  have he := ae.continuousAt.tendsto
  rw [Complex.exp_zero] at he
  exact ⟨ar'.comp ae,he.eventually er⟩

lemma recover (x w : ℂ) (h : radiusMap x=exp w) :
    x=exp w*cos x ∧ cos x ≠ 0 := by
  unfold radiusMap at h
  have hc : cos x ≠ 0 := by
    intro hh
    rw [hh,div_zero] at h
    exact Complex.exp_ne_zero w h.symm
  exact ⟨(div_eq_iff hc).mp h,hc⟩

lemma reg_ratio (d : ℂ) (h : cos d ≠ 0) : AnalyticAt ℂ radiusMap d := by
  exact (show AnalyticAt ℂ (fun t : ℂ => t) d from analyticAt_id).div Complex.analyticAt_cos h

lemma local_coordinate (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    ∃ x : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ x 0=d ∧
      ∀ᶠ w in 𝓝 0, x w = exp w * cos (x w) ∧ cos (x w) ≠ 0 := by
  have hc : cos d ≠ 0 := by rwa [hd]
  have hr : AnalyticAt ℂ radiusMap d := reg_ratio d hc
  have hr0 : radiusMap d=1 := by rw [radiusMap,hd,div_self h0]
  obtain ⟨r,ar,r1,_,er⟩ := inverse_at hr hr0 (regular d hd h0 ha)
  obtain ⟨ax,ex⟩ := coord_exp r ar er
  let x := r ∘ exp
  have x0 : x 0=d := by rw [show x 0=r (exp 0) from rfl,Complex.exp_zero,r1]
  exact ⟨x,ax,x0,ex.mono fun w h => recover (x w) w h⟩

/-- Local implicit multiplier coordinate, with the differential identity
before rescaling by a. This works at any simple complex solution. -/
theorem local_fold (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    ∃ x h Z : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ AnalyticAt ℂ h 0 ∧ AnalyticAt ℂ Z 0 ∧
      x 0=d ∧ h 0=sin d ∧ Z 0=0 ∧ ∀ᶠ w in 𝓝 0,
      x w = exp w * cos (x w) ∧ h w = x w * tan (x w) ∧ Z w=h w-sin d-w ∧
      (1+h w) * deriv x w = x w ∧
      (1+h w) * deriv h w = h w + exp (2*w) ∧
      (1+sin d+w+Z w) * deriv Z w = exp (2*w)-1 := by
  obtain ⟨x,ax,xd,hx⟩ := local_coordinate d hd h0 ha
  let h := fun w => exp w * sin (x w)
  let Z := fun w => h w - sin d - w
  have ah : AnalyticAt ℂ h 0 := analyticAt_cexp.mul (Complex.analyticAt_sin.comp ax)
  have az : AnalyticAt ℂ Z 0 := (ah.sub analyticAt_const).sub analyticAt_id
  have h0' : h 0=sin d := by simp [h,xd]
  have z0 : Z 0=0 := by simp [Z,h0']
  refine ⟨x,h,Z,ax,ah,az,xd,h0',z0,?_⟩
  have ee : x =ᶠ[𝓝 0] (fun w => exp w * cos (x w)) := hx.mono fun _ h => h.1
  filter_upwards [hx,ax.eventually_analyticAt,eventually_eventually_nhds.mpr ee] with w hw aw ew
  have dx := aw.differentiableAt.hasDerivAt
  have dx' := (((Complex.hasDerivAt_exp w).mul dx.ccos).congr_of_eventuallyEq ew).deriv
  have dh : HasDerivAt h (exp w * sin (x w) + exp w * (cos (x w) * deriv x w)) w := (Complex.hasDerivAt_exp w).mul dx.csin
  have dz := ((dh.sub_const (sin d)).sub (hasDerivAt_id' w)).deriv
  have ex : (1+h w) * deriv x w = x w := by
    unfold h
    linear_combination dx' - hw.1
  have es : h w ^ 2 + x w ^ 2 = exp (2*w) := by
    rw [two_mul,Complex.exp_add]
    unfold h
    calc
      _ = (exp w * sin (x w))^2 + (exp w * cos (x w))^2 := by rw [← hw.1]
      _ = _ := by linear_combination exp w^2 * Complex.sin_sq_add_cos_sq (x w)
  have eh : (1+h w) * deriv h w = h w + exp (2*w) := by
    rw [dh.deriv,← es,← mul_assoc (exp w) (cos (x w)),← hw.1]
    unfold h at ex ⊢
    linear_combination x w * ex
  refine ⟨hw.1,?_,rfl,ex,eh,?_⟩
  · unfold h
    rw [Complex.tan_eq_sin_div_cos]
    calc
      _ = (exp w * cos (x w)) * (sin (x w)/cos (x w)) := by field_simp [hw.2]
      _ = _ := by rw [← hw.1]
  · have e : deriv Z w = deriv h w - 1 := by
      rw [dh.deriv]
      exact dz
    rw [e]
    change (1+sin d+w+(h w-sin d-w)) * _ = _
    linear_combination eh

#print axioms local_coordinate
#print axioms local_fold

lemma quadratic (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 0) (h0 : F 0=0)
    (h1 : deriv F 0=0) (h2 : deriv (deriv F) 0=2) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p 0 ∧ p 0=1 ∧ ∀ z, F z=z^2*p z := by
  let g := dslope F 0
  have ag := hf.dslope 0
  have g0 : g 0=0 := by rw [show g 0=deriv F 0 from dslope_same F 0,h1]
  have eg : F = fun z => z * g z := by
    funext z
    simpa [g,smul_eq_mul,h0] using (sub_smul_dslope F 0 z).symm
  have ed : deriv F =ᶠ[𝓝 0] (fun z => 1*g z + z * deriv g z) := by
    filter_upwards [ag.eventually_analyticAt] with z hz
    rw [eg]
    exact ((hasDerivAt_id' z).mul hz.differentiableAt.hasDerivAt).deriv
  have ag' : AnalyticAt ℂ g 0 := ag
  have hd := ((ag'.differentiableAt.hasDerivAt.const_mul 1).add
    ((hasDerivAt_id' (0:ℂ)).mul ag'.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq ed
  have e := hd.deriv
  rw [h2] at e
  refine ⟨dslope g 0,ag'.dslope 0,?_,?_⟩
  · rw [dslope_same]
    linear_combination -e/2
  · intro z
    have he : z * dslope g 0 z = g z := by simpa [smul_eq_mul,g0] using sub_smul_dslope g 0 z
    rw [eg,pow_two,mul_assoc,he]

theorem analytic_branches (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 0) (h0 : F 0=0)
    (h1 : deriv F 0=0) (h2 : deriv (deriv F) 0=2) :
    ∃ D G : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=1 ∧ AnalyticAt ℂ G 0 ∧ G 0=0 ∧
      (∀ᶠ z in 𝓝 0, F z=(z*D z)^2 ∧ G (z*D z)=z) ∧
      (∀ᶠ t in 𝓝 0, G t * D (G t)=t ∧ F (G t)=t^2 ∧ F (G (-t))=t^2) := by
  obtain ⟨p,ap,p0,ep⟩ := quadratic F hf h0 h1 h2
  let sq := fun z : ℂ => z^2
  have asq : AnalyticAt ℂ sq 1 := analyticAt_id.pow 2
  have dsq : deriv sq 1 ≠ 0 := by
    unfold sq
    rw [((hasDerivAt_id' (1:ℂ)).fun_pow 2).deriv]
    norm_num
  obtain ⟨r,ar,r1,_,er⟩ := inverse_at asq (by simp [sq] : sq 1=1) dsq
  let D := r ∘ p
  have ad : AnalyticAt ℂ D 0 := (show AnalyticAt ℂ r (p 0) by rwa [p0]).comp ap
  have d0 : D 0=1 := by simp [D,p0,r1]
  have tp : Tendsto p (𝓝 0) (𝓝 1) := by simpa [p0] using ap.continuousAt.tendsto
  have e : ∀ᶠ z in 𝓝 0, F z=(z*D z)^2 := by
    filter_upwards [tp.eventually er] with z hz
    change D z ^2 = p z at hz
    rw [ep,mul_pow,hz]
  let j := fun z => z * D z
  have aj : AnalyticAt ℂ j 0 := analyticAt_id.mul ad
  have dj : deriv j 0 ≠ 0 := by
    unfold j
    rw [((hasDerivAt_id' (0:ℂ)).fun_mul ad.differentiableAt.hasDerivAt).deriv]
    simp [d0]
  obtain ⟨G,aG,g0,gl,gr⟩ := inverse_at aj (by simp [j] : j 0=0) dj
  have tg : Tendsto G (𝓝 0) (𝓝 0) := by simpa [g0] using aG.continuousAt.tendsto
  have tn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  have et : ∀ᶠ t in 𝓝 0, F (G t)=t^2 := by
    filter_upwards [tg.eventually e,gr] with t h h'
    exact h.trans (congrArg (·^2) h')
  refine ⟨D,G,ad,d0,aG,g0,e.and gl,?_⟩
  filter_upwards [gr,et,tn.eventually et] with t a b c
  exact ⟨a,b,by simpa using c⟩

#print axioms analytic_branches
def fold (a : ℂ) (T : ℂ → ℂ) (z : ℂ) := (1-exp (-a*T z))/a

lemma normalize (a : ℂ) (ha : a ≠ 0) (T : ℂ → ℂ)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0)
    (he : ∀ᶠ z in 𝓝 0, (1+z+T z)*deriv T z=(exp (2*a*z)-1)/a) :
    AnalyticAt ℂ (fold a T) 0 ∧ fold a T 0=0 ∧ deriv (fold a T) 0=0 ∧
      deriv (deriv (fold a T)) 0=2 := by
  have af : AnalyticAt ℂ (fold a T) 0 :=
    (analyticAt_const.sub (analyticAt_const.mul at0).cexp').div analyticAt_const ha
  have ft : fold a T 0=0 := by simp [fold,ht]
  have t1 : deriv T 0=0 := by simpa [ht] using he.self_of_nhds
  have dt := at0.differentiableAt.hasDerivAt
  have dt' := at0.deriv.differentiableAt.hasDerivAt
  have hleft := (((hasDerivAt_id' (0:ℂ)).const_add 1).add dt).mul dt'
  have hright := ((((hasDerivAt_id' (0:ℂ)).const_mul (2*a)).cexp).sub_const 1).div_const a
  have t2 : deriv (deriv T) 0=2 := by
    have e := hleft.unique (hright.congr_of_eventuallyEq he)
    simp [ht,t1] at e
    rw [e]
    field_simp
  have ef : deriv (fold a T) =ᶠ[𝓝 0] (fun z => exp (-a*T z) * deriv T z) := by
    filter_upwards [at0.eventually_analyticAt] with z az
    have dz := az.differentiableAt.hasDerivAt
    have df := ((((dz.const_mul (-a)).cexp).const_sub 1).div_const a).deriv
    unfold fold
    rw [df]
    field_simp
  have ef' := (((dt.const_mul (-a)).cexp).mul dt').congr_of_eventuallyEq ef
  exact ⟨af,ft,by simpa [t1] using ef.self_of_nhds,by simpa [ht,t1,t2] using ef'.deriv⟩

/-- Analytic branches for the actual selected logarithm coordinate around d. -/
theorem physical (d : ℂ) (hd : cos d=d) (h0 : d≠0) (ha : 1+sin d≠0) :
    let a := 1+sin d
    ∃ x T D G : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ x 0=d ∧ AnalyticAt ℂ T 0 ∧ T 0=0 ∧
      (∀ᶠ z in 𝓝 0, x (a*z) = exp (a*z) * cos (x (a*z)) ∧
        a*T z = x (a*z) * tan (x (a*z)) - sin d - a*z ∧
        (1+z+T z)*deriv T z=(exp (2*a*z)-1)/a) ∧
      AnalyticAt ℂ D 0 ∧ D 0=1 ∧ AnalyticAt ℂ G 0 ∧ G 0=0 ∧
      (∀ᶠ z in 𝓝 0, fold a T z=(z*D z)^2 ∧ G (z*D z)=z) ∧
      (∀ᶠ t in 𝓝 0, G t * D (G t)=t ∧ fold a T (G t)=t^2 ∧ fold a T (G (-t))=t^2) := by
  let a := 1+sin d
  obtain ⟨x,h,Z,ax,_,az,xd,_,z0,he⟩ := local_fold d hd h0 ha
  let T := fun z => Z (a*z) / a
  have aa : a≠0 := ha
  have am : AnalyticAt ℂ (fun z => a*z) 0 := analyticAt_const.mul analyticAt_id
  have at0 : AnalyticAt ℂ T 0 :=
    ((show AnalyticAt ℂ Z (a*0) by simpa using az).comp am).div analyticAt_const aa
  have ht : T 0=0 := by simp [T,z0]
  have hm : Tendsto (fun z => a*z) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have hh : ∀ᶠ z in 𝓝 0, x (a*z) = exp (a*z) * cos (x (a*z)) ∧
        a*T z = x (a*z) * tan (x (a*z)) - sin d - a*z ∧
        (1+z+T z)*deriv T z=(exp (2*a*z)-1)/a := by
    filter_upwards [hm.eventually he,hm.eventually az.eventually_analyticAt] with z e u
    obtain ⟨e1,e2,e3,_,_,e4⟩ := e
    refine ⟨e1,?_,?_⟩
    · unfold T
      rw [mul_div_cancel₀ _ aa,e3,e2]
    have dz := u.differentiableAt.hasDerivAt
    have dt : HasDerivAt T (deriv Z (a*z)* (a*1) / a) z :=
      (dz.comp z ((hasDerivAt_id' z).const_mul a)).div_const a
    change (a + a*z + Z (a*z)) * deriv Z (a*z) = exp (2*(a*z))-1 at e4
    rw [dt.deriv,mul_assoc 2 a z,← e4]
    unfold T
    field_simp
  obtain ⟨af,ft,f1,f2⟩ := normalize a aa T at0 ht (hh.mono fun _ h => h.2.2)
  obtain ⟨D,G,g⟩ := analytic_branches _ af ft f1 f2
  exact ⟨x,T,D,G,ax,xd,at0,ht,hh,g⟩

#print axioms physical

end
end OrbTowers30.ComplexFold


namespace OrbTowers30.ComplexFold
open Complex Filter Finset Direct
open scoped Topology

theorem actual_tau (a : ℂ) (ha : a ≠ 0) (T : ℂ → ℂ)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0)
    (he : ∀ᶠ z in 𝓝 0, (1+z+T z)*deriv T z=(exp (2*a*z)-1)/a) :
    Tau a (fun n => iteratedDeriv n T 0) := by
  have t1 : deriv T 0=0 := by simpa [ht] using he.self_of_nhds
  refine ⟨by simpa using ht,by simpa using t1,?_⟩
  intro n hn
  have h : (fun z => deriv T z + z*deriv T z + T z*deriv T z) =ᶠ[𝓝 0]
      (fun z => (exp (2*a*z)-1)/a) := by
    filter_upwards [he] with z hz
    rw [← hz]; ring
  have d : ContDiffAt ℂ n (deriv T) 0 := at0.deriv.contDiffAt
  have t : ContDiffAt ℂ n T 0 := at0.contDiffAt
  have u : ContDiffAt ℂ n (fun z => z*deriv T z) 0 := contDiffAt_id.mul d
  have x : iteratedDeriv n (fun z => z*deriv T z) 0 = (n:ℂ)*iteratedDeriv n T 0 := by
    rw [iteratedDeriv_fun_mul (show ContDiffAt ℂ n (fun z : ℂ => z) 0 from contDiffAt_id) d,
      sum_eq_single 1]
    · rw [iteratedDeriv_fun_id_zero,ite_eq_left rfl,Nat.choose_one_right,mul_one,
        ← iteratedDeriv_succ',Nat.sub_add_cancel hn]
    · intro i _ hi
      rw [iteratedDeriv_fun_id_zero,ite_eq_right hi,mul_zero,zero_mul]
    · intro hn'
      simp at hn'
      omega
  have y : iteratedDeriv n (fun z => T z*deriv T z) 0 =
      ∑ k ∈ Ico 2 n, (n.choose k:ℂ) * iteratedDeriv k T 0 * iteratedDeriv (n-k+1) T 0 := by
    rw [iteratedDeriv_fun_mul t d]
    simp only [← iteratedDeriv_succ']
    symm
    apply sum_subset
    · intro k hk
      rw [mem_Ico] at hk
      exact mem_range.mpr (by omega)
    intro k hk hx
    rw [mem_Ico] at hx
    rw [mem_range] at hk
    rcases (show k=0 ∨ k=1 ∨ k=n by omega) with rfl|rfl|rfl <;> simp [ht,t1]
  have e := (h.iteratedDeriv n).self_of_nhds
  have ex : AnalyticAt ℂ (fun z => exp (2*a*z)) 0 := (analyticAt_const.mul analyticAt_id).cexp'
  rw [iteratedDeriv_fun_add (d.add u) (t.mul d),iteratedDeriv_fun_add d u,x,y,
    ← iteratedDeriv_succ',iteratedDeriv_div_const,
    iteratedDeriv_fun_sub (show ContDiffAt ℂ n _ _ from ex.contDiffAt) contDiffAt_const,
    iteratedDeriv_const,ite_eq_right (by omega : n ≠ 0),iteratedDeriv_cexp_const_mul] at e
  have hp : (2*a)^n/a=2^n*a^(n-1) := by
    rw [div_eq_iff ha,mul_pow,mul_assoc,← pow_succ,Nat.sub_add_cancel hn]
  simp only [mul_zero,Complex.exp_zero,mul_one,sub_zero,hp] at e
  linear_combination e

/-- Specialization of the actual convergent Taylor series of the uniformizing germ. -/
theorem actual_taylor (s : ℂ) (ha : 1+s ≠ 0) (T : ℂ → ℂ)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0)
    (he : ∀ᶠ z in 𝓝 0, (1+z+T z)*deriv T z=(exp (2*(1+s)*z)-1)/(1+s)) :
    HasFPowerSeriesAt T (FormalMultilinearSeries.ofScalars ℂ
      (fun n => Polynomial.eval₂ (algebraMap ℚ ℂ) s
        (foldedTau (1+Polynomial.X : QP) n) / (n.factorial:ℂ))) 0 := by
  let f := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) s
  have h := map_tau f (foldedTau_spec (1+Polynomial.X : QP))
  have hf : f (1+Polynomial.X)=1+s := by simp [f]
  rw [hf] at h
  have heq := tau_unique (actual_tau _ ha T at0 ht he) h
  have hv := at0.hasFPowerSeriesAt
  have e : (fun n => iteratedDeriv n T 0 / (n.factorial:ℂ)) =
      (fun n => f (foldedTau (1+Polynomial.X : QP) n) / (n.factorial:ℂ)) := by
    funext n
    exact congrArg (fun x : ℂ => x / (n.factorial:ℂ)) (congrFun heq n)
  rw [e] at hv
  exact hv

#print axioms actual_tau
#print axioms actual_taylor
end OrbTowers30.ComplexFold


namespace OrbTowers30.Jets
open PowerSeries Finset Filter
open scoped Topology
noncomputable section

def jet (f : ℂ → ℂ) := FoldSeries.egf (fun n => iteratedDeriv n f 0)

lemma clear (f : ℂ → ℂ) (n : ℕ) :
    (n.factorial:ℂ) * coeff n (jet f) = iteratedDeriv n f 0 :=
  FoldSeries.egf_clear _ _

lemma zero (f : ℂ → ℂ) : constantCoeff (jet f) = f 0 := by
  simpa [coeff_zero_eq_constantCoeff] using clear f 0

lemma first (f : ℂ → ℂ) : coeff 1 (jet f) = deriv f 0 := by
  simpa using clear f 1

lemma eq {f g : ℂ → ℂ} (he : f =ᶠ[𝓝 0] g) : jet f=jet g := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne')
  rw [clear,clear,(he.iteratedDeriv n).self_of_nhds]

lemma mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z => f z * g z) = jet f * jet g := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne')
  rw [clear,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => coeff k (jet f) * coeff j (jet g)),mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have h : (n.choose k:ℂ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [← h,← clear f k,← clear g (n-k)]
  ring

lemma sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun z => f z - g z) = jet f - jet g := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne')
  rw [clear,iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,map_sub,mul_sub,clear,clear]

lemma const (a : ℂ) : jet (fun _ => a) = C a := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne')
  rw [clear,iteratedDeriv_const,coeff_C]
  cases n <;> simp

lemma ident : jet (fun z => z) = X := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (show (n.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne')
  rw [clear,iteratedDeriv_fun_id_zero,coeff_X]
  by_cases hn : n=1
  · simp [hn]
  · simp [hn,Ne.symm hn]

lemma jet_exp : jet Complex.exp = exp ℂ := by
  apply PowerSeries.ext
  intro n
  have h := congrFun (iteratedDeriv_cexp_const_mul n 1) 0
  simp only [one_mul,one_pow,mul_zero,Complex.exp_zero] at h
  unfold jet FoldSeries.egf
  change iteratedDeriv n Complex.exp 0 = 1 at h
  simp only [coeff_mk,h,one_mul,coeff_exp]

lemma peel {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0=0) :
    jet (fun z => f (g z)) = jet g * jet (fun z => dslope f 0 (g z)) + C (f 0) := by
  have h : AnalyticAt ℂ (fun z => f (g z)) 0 := (show AnalyticAt ℂ f (g 0) by rwa [hg0]).comp hg
  have p : AnalyticAt ℂ (fun z => dslope f 0 (g z)) 0 := (show AnalyticAt ℂ (dslope f 0) (g 0) by rw [hg0]; exact hf.dslope 0).comp hg
  rw [← sub_eq_iff_eq_add,← const,← sub h analyticAt_const,← mul hg p]
  congr 1
  funext z
  simpa [smul_eq_mul] using (sub_smul_dslope f 0 (g z)).symm

lemma truncate (W F H : ℂ⟦X⟧) (n : ℕ)
    (e : ∀ k ≤ n, coeff k F=coeff k H) : coeff n (W*F) = coeff n (W*H) := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  rw [e p.2 (by omega)]

/-- Composition of Taylor series as ordinary formal substitution. -/
theorem compose {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0=0) :
    jet (fun z => f (g z)) = (jet f).subst (jet g) := by
  have hv : constantCoeff (jet g) = 0 := by rw [zero,hg0]
  have hs := HasSubst.of_constantCoeff_zero' hv
  obtain ⟨W,hw⟩ := X_dvd_iff.mpr hv
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    have h := peel hf (show AnalyticAt ℂ (fun z => z) 0 from analyticAt_id) rfl
    rw [ident] at h
    rw [peel hf hg hg0]
    conv_rhs => rw [h,subst_add hs,subst_mul hs,subst_X hs,subst_C]
    change coeff n (_ + C (f 0)) = coeff n (_ + C (f 0))
    rw [map_add,map_add]
    congr 1
    rw [hw,mul_assoc,mul_assoc]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [coeff_succ_X_mul,coeff_succ_X_mul]
      apply truncate
      intro k hk
      rw [← hw]
      exact ih k (by omega) (hf.dslope 0)

#print axioms compose
end
end OrbTowers30.Jets

namespace OrbTowers30.Jets
open PowerSeries Finset Filter Direct Realization ComplexFold
open scoped Topology
noncomputable section

lemma scale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (r : ℂ) :
    jet (fun z => f (r*z)) = rescale r (jet f) := by
  have ag : AnalyticAt ℂ (fun z => r*z) 0 := analyticAt_const.mul analyticAt_id
  rw [compose hf ag (mul_zero r),mul analyticAt_const (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id),const,ident,
    rescale_eq_subst,PowerSeries.smul_eq_C_mul]

lemma square {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jet (fun z => f z ^ 2) = jet f ^ 2 := by
  simpa only [pow_two] using mul hf hf

lemma actual_fold_jet (a : ℂ) (ha : a ≠ 0) (T D : ℂ → ℂ)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0) (ad : AnalyticAt ℂ D 0)
    (he : ∀ᶠ z in 𝓝 0, fold a T z=(z*D z)^2) :
    1 - (exp ℂ).subst (FoldSeries.scaled a (fun n => iteratedDeriv n T 0)) =
      C (4*a) * (X * jet (fun z => D (2*z)))^2 := by
  have am : AnalyticAt ℂ (fun z : ℂ => 2*z) 0 := analyticAt_const.mul analyticAt_id
  have tm : Tendsto (fun z : ℂ => 2*z) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have ad' : AnalyticAt ℂ (fun z => D (2*z)) 0 := (show AnalyticAt ℂ D (2*0) by simpa using ad).comp am
  have at' : AnalyticAt ℂ (fun z => T (2*z)) 0 := (show AnalyticAt ℂ T (2*0) by simpa using at0).comp am
  have ag : AnalyticAt ℂ (fun z => -a*T (2*z)) 0 := analyticAt_const.mul at'
  have aj : AnalyticAt ℂ (fun z => z*D (2*z)) 0 := analyticAt_id.mul ad'
  have h : (fun z => 1 - Complex.exp (-a*T (2*z))) =ᶠ[𝓝 0]
      (fun z => (4*a) * (z*D (2*z))^2) := by
    filter_upwards [tm.eventually he] with z hz
    unfold ComplexFold.fold at hz
    rw [(div_eq_iff ha).mp hz]
    ring
  have hh := eq h
  have hs : jet (fun z => T (2*z)) = rescale 2 (jet T) := scale at0 2
  rw [sub analyticAt_const ag.cexp',const,map_one,compose analyticAt_cexp ag (by simp [ht]),
    jet_exp,mul analyticAt_const at',const,hs,mul analyticAt_const (show AnalyticAt ℂ (fun z => (z*D (2*z))^2) 0 from aj.pow 2),const,
    square aj,mul (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id) ad',ident] at hh
  exact hh

end
end OrbTowers30.Jets

namespace OrbTowers30.Jets
open PowerSeries Finset Filter Direct Realization ComplexFold
open scoped Topology
noncomputable section

def scaledG (G : ℂ → ℂ) (t : ℂ) := G (2*t) / 2

lemma inverse_jet (D G : ℂ → ℂ) (ad : AnalyticAt ℂ D 0) (ag : AnalyticAt ℂ G 0)
    (g0 : G 0=0) (he : ∀ᶠ t in 𝓝 0, G t*D (G t)=t) :
    AnalyticAt ℂ (scaledG G) 0 ∧ constantCoeff (jet (scaledG G))=0 ∧
    (X * jet (fun z => D (2*z))).subst (jet (scaledG G)) = X := by
  have am : AnalyticAt ℂ (fun z : ℂ => 2*z) 0 := analyticAt_const.mul analyticAt_id
  have tm : Tendsto (fun z : ℂ => 2*z) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have ad' : AnalyticAt ℂ (fun z => D (2*z)) 0 :=
    (show AnalyticAt ℂ D (2*0) by simpa using ad).comp am
  have ag' : AnalyticAt ℂ (scaledG G) 0 :=
    ((show AnalyticAt ℂ G (2*0) by simpa using ag).comp am).div analyticAt_const (by norm_num)
  have h0 : scaledG G 0=0 := by simp [scaledG,g0]
  have aj : AnalyticAt ℂ (fun z => z*D (2*z)) 0 := analyticAt_id.mul ad'
  have e : (fun t => scaledG G t * D (2 * scaledG G t)) =ᶠ[𝓝 0] (fun t => t) := by
    filter_upwards [tm.eventually he] with t h
    unfold scaledG
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),div_mul_eq_mul_div,h]
    ring
  refine ⟨ag',by rw [zero,h0],?_⟩
  have h := eq e
  rw [compose aj ag' h0,mul (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id) ad',ident] at h
  exact h

end
end OrbTowers30.Jets



namespace OrbTowers30.Jets
open PowerSeries Filter Direct Realization ComplexFold
open scoped Topology
noncomputable section

/-- Twice H at X=-4t². The unit D replaces t/G(t), including at t=0. -/
def clock (D G : ℂ → ℂ) (t : ℂ) := D (G (2*t)) + D (G (2*(-t)))

lemma clock_identity (D G : ℂ → ℂ) (ad : AnalyticAt ℂ D 0) (ag : AnalyticAt ℂ G 0)
    (g0 : G 0=0) (he : ∀ᶠ t in 𝓝 0, G t*D (G t)=t) :
    AnalyticAt ℂ (clock D G) 0 ∧
    jet (clock D G) * (jet (scaledG G) * rescale (-1:ℂ) (jet (scaledG G))) =
      X * (rescale (-1:ℂ) (jet (scaledG G)) - jet (scaledG G)) := by
  have ap : AnalyticAt ℂ (fun t : ℂ => 2*t) 0 := analyticAt_const.mul analyticAt_id
  have an : AnalyticAt ℂ (fun t : ℂ => 2*(-t)) 0 := analyticAt_const.mul analyticAt_id.neg
  have tp : Tendsto (fun z : ℂ => 2*z) (𝓝 0) (𝓝 0) := by simpa using ap.continuousAt.tendsto
  have tn : Tendsto (fun z : ℂ => 2*(-z)) (𝓝 0) (𝓝 0) := by simpa using an.continuousAt.tendsto
  have ac : AnalyticAt ℂ (clock D G) 0 := by
    have h : AnalyticAt ℂ (D ∘ G) 0 := (show AnalyticAt ℂ D (G 0) by rwa [g0]).comp ag
    exact ((show AnalyticAt ℂ (D ∘ G) (2*0) by simpa using h).comp ap).add
      ((show AnalyticAt ℂ (D ∘ G) (2*(-0)) by simpa using h).comp (f:=fun t : ℂ => 2*(-t)) an)
  have au := (inverse_jet D G ad ag g0 he).1
  have av : AnalyticAt ℂ (fun t => scaledG G (-t)) 0 :=
    (show AnalyticAt ℂ (scaledG G) (-0) by simpa using au).comp analyticAt_id.neg
  have e : (fun t => clock D G t * (scaledG G t * scaledG G (-t))) =ᶠ[𝓝 0]
      (fun t => t * (scaledG G (-t) - scaledG G t)) := by
    filter_upwards [tp.eventually he,tn.eventually he] with t hp hn
    unfold clock scaledG
    linear_combination G (2*(-t)) / 4 * hp + G (2*t) / 4 * hn
  have js : jet (fun t => scaledG G (-t)) = rescale (-1:ℂ) (jet (scaledG G)) := by
    simpa using scale au (-1)
  have j := eq e
  rw [mul ac (show AnalyticAt ℂ (fun t => scaledG G t * scaledG G (-t)) 0 from au.mul av),mul au av,mul (show AnalyticAt ℂ (fun t : ℂ => t) 0 from analyticAt_id) (show AnalyticAt ℂ (fun t => scaledG G (-t) - scaledG G t) 0 from av.sub au),sub av au,ident,js] at j
  exact ⟨ac,j⟩

lemma identify (a : ℂ) (ha : a ≠ 0) (T D G : ℂ → ℂ)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0) (ad : AnalyticAt ℂ D 0) (d0 : D 0=1)
    (ag : AnalyticAt ℂ G 0) (g0 : G 0=0)
    (he : ∀ᶠ z in 𝓝 0, fold a T z=(z*D z)^2)
    (hi : ∀ᶠ t in 𝓝 0, G t*D (G t)=t)
    (B : ℂ⟦X⟧) (hb : BranchClock a (fun n => iteratedDeriv n T 0) B) :
    AnalyticAt ℂ (clock D G) 0 ∧
    jet (clock D G) = 2 * (rescale (-4:ℂ) B).subst (X^2:ℂ⟦X⟧) := by
  obtain ⟨U,V,u0,v0,v1,_,vl,ve,vc⟩ := hb
  have e := actual_fold_jet a ha T D at0 ht ad he
  have ne : C (4*a) ≠ (0:ℂ⟦X⟧) := by
    intro hx
    have hx' := congrArg constantCoeff hx
    simp [ha] at hx'
  have h := mul_left_cancel₀ ne (ve.symm.trans e)
  rw [mul_pow,mul_pow] at h
  have hu : U=jet (fun z => D (2*z)) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) h) with h|h
    · exact h
    have hn := congrArg constantCoeff h
    rw [map_neg,u0,zero,mul_zero,d0] at hn
    norm_num at hn
  obtain ⟨_,gi,ge⟩ := inverse_jet D G ad ag g0 hi
  rw [← hu] at ge
  have hv : jet (scaledG G) = V := by
    have hd : constantCoeff (X*U)=0 := by simp
    have hh := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hd)
      (HasSubst.of_constantCoeff_zero' gi) V
    rw [ge,vl,subst_X (HasSubst.of_constantCoeff_zero' gi),X_subst] at hh
    exact hh
  have ng : V ≠ 0 := by intro hg; simp [hg] at v1
  have nr : rescale (-1:ℂ) V ≠ 0 := by
    intro hr
    have h1 := congrArg (coeff 1) hr
    rw [coeff_rescale,v1,map_zero] at h1
    norm_num at h1
  obtain ⟨ac,j⟩ := clock_identity D G ad ag g0 hi
  rw [hv] at j
  exact ⟨ac,mul_right_cancel₀ (mul_ne_zero ng nr) (j.trans vc.symm)⟩

/-- Convergent Taylor coefficients of the analytic branches in the same
normalization as the denominator theorem. -/
theorem physical_coefficients (d : ℂ) (hd : Complex.cos d=d) (h0 : d ≠ 0)
    (ha : 1+Complex.sin d ≠ 0) (B : QP⟦X⟧) (hb : PolyClock B) :
    let a := 1+Complex.sin d
    ∃ x T D G : ℂ → ℂ, AnalyticAt ℂ x 0 ∧ x 0=d ∧ AnalyticAt ℂ T 0 ∧ T 0=0 ∧
      (∀ᶠ z in 𝓝 0, x (a*z) = Complex.exp (a*z) * Complex.cos (x (a*z)) ∧
        a*T z = x (a*z) * Complex.tan (x (a*z)) - Complex.sin d - a*z ∧
        (1+z+T z)*deriv T z=(Complex.exp (2*a*z)-1)/a) ∧
      AnalyticAt ℂ D 0 ∧ D 0=1 ∧ AnalyticAt ℂ G 0 ∧ G 0=0 ∧
      (∀ᶠ z in 𝓝 0, fold a T z=(z*D z)^2 ∧ G (z*D z)=z) ∧
      (∀ᶠ t in 𝓝 0, G t * D (G t)=t ∧ fold a T (G t)=t^2 ∧ fold a T (G (-t))=t^2) ∧
      AnalyticAt ℂ (clock D G) 0 ∧
      ∀ m : ℕ, iteratedDeriv (2*m) (clock D G) 0 / ((2*m).factorial:ℂ) =
        (-4:ℂ)^m * Polynomial.eval₂ (algebraMap ℚ ℂ) (Complex.sin d) (gamma B m) := by
  obtain ⟨x,T,D,G,ax,xd,at0,ht,he,ad,d0,ag,g0,ed,eg⟩ := physical d hd h0 ha
  let f := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (Complex.sin d)
  have h := map_formal f hb
  have hf : f (1+Polynomial.X)=1+Complex.sin d := by simp [f]
  rw [hf] at h
  have mt := map_tau f (foldedTau_spec (1+Polynomial.X : QP))
  rw [hf] at mt
  have tt := actual_tau _ ha T at0 ht (he.mono fun _ h => h.2.2)
  rw [tau_unique mt tt] at h
  have bh := branch_clock _ _ _ tt h
  obtain ⟨ac,j⟩ := identify _ ha T D G at0 ht ad d0 ag g0 (ed.mono fun _ h => h.1)
    (eg.mono fun _ h => h.1) _ bh
  refine ⟨x,T,D,G,ax,xd,at0,ht,he,ad,d0,ag,g0,ed,eg,ac,?_⟩
  intro m
  have hfact : ((2*m).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [← clear (clock D G) (2*m),mul_div_cancel_left₀ _ hfact,j,two_mul (_ : ℂ⟦X⟧),map_add,
    coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_mul_right 2 m),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),Algebra.algebraMap_self_apply,
    coeff_rescale,coeff_map]
  change _ = (-4:ℂ)^m * f (2 * coeff m B)
  rw [map_mul,map_ofNat]
  ring

#print axioms clock_identity
#print axioms identify
#print axioms physical_coefficients
end
end OrbTowers30.Jets



namespace OrbTowers30.Jets
open PowerSeries Filter Direct Realization ComplexFold
open scoped Topology
noncomputable section

def ordinaryT (z : ℂ) := (Complex.exp (2*z) - 1 - 2*z)/2

theorem ordinary (z : ℂ) :
    let μ := Complex.exp (2*z)
    let L := μ * Complex.exp (-μ)
    let p := Complex.exp μ
    L*p=μ ∧ p=Complex.exp (L*p) ∧
      Complex.exp 1 * (L-Complex.exp (-1))/2 = -fold 2 ordinaryT z ∧
      (1+z+ordinaryT z)*deriv ordinaryT z=(Complex.exp (2*2*z)-1)/2 := by
  let μ := Complex.exp (2*z)
  let L := μ * Complex.exp (-μ)
  let p := Complex.exp μ
  have he : L*p=μ := by
    unfold L p
    rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  refine ⟨he,by rw [he],?_,?_⟩
  · change Complex.exp 1 * (Complex.exp (2*z) * Complex.exp (-Complex.exp (2*z)) -
      Complex.exp (-1))/2 = _
    unfold fold ordinaryT
    rw [mul_sub,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,
      add_neg_cancel,Complex.exp_zero,show -2*((Complex.exp (2*z)-1-2*z)/2)=
        (1+(2*z + -Complex.exp (2*z))) by ring]
    ring
  · have dz := (hasDerivAt_id' z).const_mul (2:ℂ)
    have dt : HasDerivAt ordinaryT ((Complex.exp (2*z)*(2*1)-2*1)/2) z :=
      ((dz.cexp.sub_const 1).sub dz).div_const 2
    rw [dt.deriv,show (2:ℂ)*2*z=2*z+2*z by ring,Complex.exp_add]
    unfold ordinaryT
    ring

theorem ordinary_coefficients (B : ℚ⟦X⟧) (hb : OrdinaryClock B) :
    ∃ D G : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=1 ∧ AnalyticAt ℂ G 0 ∧ G 0=0 ∧
      (∀ᶠ z in 𝓝 0, fold 2 ordinaryT z=(z*D z)^2 ∧ G (z*D z)=z) ∧
      (∀ᶠ t in 𝓝 0, G t * D (G t)=t ∧ fold 2 ordinaryT (G t)=t^2 ∧
        fold 2 ordinaryT (G (-t))=t^2) ∧
      AnalyticAt ℂ (clock D G) 0 ∧
      ∀ m : ℕ, iteratedDeriv (2*m) (clock D G) 0 / ((2*m).factorial:ℂ) =
        (-4:ℂ)^m * algebraMap ℚ ℂ (gamma B m) := by
  have am : AnalyticAt ℂ (fun z : ℂ => 2*z) 0 := analyticAt_const.mul analyticAt_id
  have at0 : AnalyticAt ℂ ordinaryT 0 :=
    ((am.cexp'.sub analyticAt_const).sub am).div analyticAt_const (by norm_num)
  have ht : ordinaryT 0=0 := by simp [ordinaryT]
  have he : ∀ᶠ z in 𝓝 0, (1+z+ordinaryT z)*deriv ordinaryT z=
      (Complex.exp (2*2*z)-1)/2 := Eventually.of_forall fun z => (ordinary z).2.2.2
  have ha : (2:ℂ) ≠ 0 := by norm_num
  obtain ⟨af,ft,f1,f2⟩ := normalize 2 ha ordinaryT at0 ht he
  obtain ⟨D,G,ad,d0,ag,g0,ed,eg⟩ := analytic_branches _ af ft f1 f2
  have h := map_formal (algebraMap ℚ ℂ) hb
  have hf := foldedTau_spec (1+Polynomial.X : QP)
  have ho := map_tau evOne hf
  rw [show evOne (1+Polynomial.X) = 2 by norm_num [evOne],tau_at_one hf] at ho
  have mt := map_tau (algebraMap ℚ ℂ) ho
  rw [map_ofNat] at h mt
  have tt := actual_tau _ ha ordinaryT at0 ht he
  rw [tau_unique mt tt] at h
  have bh := branch_clock _ _ _ tt h
  obtain ⟨ac,j⟩ := identify _ ha ordinaryT D G at0 ht ad d0 ag g0 (ed.mono fun _ h => h.1)
    (eg.mono fun _ h => h.1) _ bh
  refine ⟨D,G,ad,d0,ag,g0,ed,eg,ac,?_⟩
  intro m
  have hfact : ((2*m).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [← clear (clock D G) (2*m),mul_div_cancel_left₀ _ hfact,j,two_mul (_ : ℂ⟦X⟧),map_add,
    coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_mul_right 2 m),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),Algebra.algebraMap_self_apply,
    coeff_rescale,coeff_map,gamma,map_mul,map_ofNat]
  ring

#print axioms ordinary
#print axioms ordinary_coefficients
end
end OrbTowers30.Jets



namespace OrbTowers30.ComplexFold
open Complex Filter
open scoped Topology

lemma simple (d : ℂ) (hd : cos d=d) : d≠0 ∧ 1+sin d≠0 := by
  have h : d≠0 := by intro hx; simp [hx] at hd
  refine ⟨h,?_⟩
  intro hs
  have he := Complex.sin_sq_add_cos_sq d
  rw [hd] at he
  apply pow_ne_zero 2 h
  linear_combination he - (sin d - 1)*hs

/-- The two selected logarithms give a true fixed pair at this parameter. -/
theorem fixed_pair (w x : ℂ) (hx : x = exp w * cos x) :
    let h := x * tan x
    let U := h + x * I
    let V := h - x * I
    let L := I * exp w * exp (-h)
    L * exp V = U ∧ -L * exp U = V ∧ U*V = exp (2*w) := by
  have hc : cos x≠0 := by
    intro he
    have hz : x=0 := hx.trans (by rw [he,mul_zero])
    simp [hz] at he
  have hh : x*tan x=exp w*sin x := by
    rw [Complex.tan_eq_sin_div_cos,← mul_div_assoc,div_eq_iff hc]
    linear_combination sin x * hx
  let h := x*tan x
  have hp : exp (-h)*exp (h+x*I)=cos x+sin x*I := by
    rw [← Complex.exp_add,neg_add_cancel_left,Complex.exp_mul_I]
  have hm : exp (-h)*exp (h-x*I)=cos x-sin x*I := by
    rw [← Complex.exp_add,show -h+(h-x*I)=(-x)*I by ring,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg,neg_mul,sub_eq_add_neg]
  change I * exp w * exp (-h) * exp (h-x*I) = h+x*I ∧
    -(I * exp w * exp (-h)) * exp (h+x*I) = h-x*I ∧ (h+x*I)*(h-x*I)=exp (2*w)
  change h = exp w * sin x at hh
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc _ (exp (-h)),hm,hh]
    linear_combination -I*hx - exp w * sin x * Complex.I_sq
  · rw [neg_mul,mul_assoc _ (exp (-h)),hp,hh]
    linear_combination I*hx - exp w * sin x * Complex.I_sq
  · rw [two_mul,Complex.exp_add,hh]
    linear_combination (x + exp w * cos x)*hx - x^2 * Complex.I_sq +
      exp w^2 * Complex.sin_sq_add_cos_sq x

theorem physical_parameter (d a z x t : ℂ)
    (hx : x = exp (a*z) * cos x) (ht : a*t = x*tan x - sin d - a*z) :
    let L := I * exp (a*z) * exp (-(x*tan x))
    let U := x*tan x + x*I
    let V := x*tan x - x*I
    L * exp V = U ∧ -L * exp U = V ∧ U*V = exp (2*(a*z)) ∧
    -I*L = exp (-sin d) * exp (-a*t) := by
  obtain ⟨p,q,r⟩ := fixed_pair (a*z) x hx
  refine ⟨p,q,r,?_⟩
  rw [← mul_assoc,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  linear_combination ht

#print axioms fixed_pair
#print axioms physical_parameter
end OrbTowers30.ComplexFold



namespace OrbTowers30.Jets
open PowerSeries Filter Complex
open scoped Topology
noncomputable section

def argumentScale (c : ℂ) := (2 * I * c)⁻¹
def lambda (c : ℂ) (G : ℂ → ℂ) (t : ℂ) := log (Complex.exp (2*c*G (2*(argumentScale c*t))))
def invE (c : ℂ) (G : ℂ → ℂ) (t : ℂ) :=
  - ((lambda c G t)⁻¹ - (lambda c G (-t))⁻¹)⁻¹ ^ 2
def regularClock (c : ℂ) (D G : ℂ → ℂ) (t : ℂ) := clock D G (argumentScale c*t)

lemma log_coordinate (c : ℂ) (G : ℂ → ℂ) (ag : AnalyticAt ℂ G 0) (g0 : G 0=0) :
    ∀ᶠ t in 𝓝 0, lambda c G t = 2*c*G (2*(argumentScale c*t)) := by
  let f := fun t => 2*c*G (2*(argumentScale c*t))
  have am : AnalyticAt ℂ (fun t => 2*(argumentScale c*t)) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  have af : AnalyticAt ℂ f 0 := analyticAt_const.mul
    ((show AnalyticAt ℂ G (2*(argumentScale c*0)) by simpa using ag).comp (f:=fun t : ℂ => 2*(argumentScale c*t)) am)
  have h : ContinuousAt (fun t => (f t).im) 0 := Complex.continuous_im.continuousAt.comp af.continuousAt
  have l : -Real.pi < (f 0).im := by simp [f,g0,Real.pi_pos]
  have r : (f 0).im < Real.pi := by simp [f,g0,Real.pi_pos]
  filter_upwards [h.eventually (lt_mem_nhds l),h.eventually (gt_mem_nhds r)] with t a b
  exact Complex.log_exp a (le_of_lt b)

lemma normalized (c : ℂ) (hc : c ≠ 0) (D G : ℂ → ℂ)
    (ag : AnalyticAt ℂ G 0) (g0 : G 0=0)
    (he : ∀ᶠ z in 𝓝 0, G z*D (G z)=z) :
    ∀ᶠ t in 𝓝 0, t≠0 → regularClock c D G t =
      -2*I*t*((lambda c G t)⁻¹-(lambda c G (-t))⁻¹) := by
  have am : AnalyticAt ℂ (fun t => 2*(argumentScale c*t)) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  have tm : Tendsto (fun t => 2*(argumentScale c*t)) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have tn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  have hi : ∀ᶠ t in 𝓝 0, t≠0 → D (G (2*(argumentScale c*t))) = -2*I*t*(lambda c G t)⁻¹ := by
    filter_upwards [log_coordinate c G ag g0,tm.eventually he] with t hl hh ht
    have h : argumentScale c ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hc)
    have hn : G (2*(argumentScale c*t)) ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hh
      exact (mul_ne_zero (by norm_num : (2:ℂ)≠0) (mul_ne_zero h ht)) hh.symm
    rw [hl,← div_eq_mul_inv,eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hc) hn)]
    calc
      _ = 2*c*(G (2*(argumentScale c*t))*D (G (2*(argumentScale c*t)))) := by ring
      _ = _ := by
        rw [hh]
        unfold argumentScale
        field_simp [Complex.I_ne_zero]
        linear_combination Complex.I_sq
  filter_upwards [hi,tn.eventually hi] with t a b ht
  unfold regularClock clock
  rw [a ht,← mul_neg,b (neg_ne_zero.mpr ht)]
  ring

theorem beta (c : ℂ) (hc : c ≠ 0) (D G : ℂ → ℂ)
    (ac : AnalyticAt ℂ (clock D G) 0) (m : ℕ) (γ : ℂ)
    (he : iteratedDeriv (2*m) (clock D G) 0 / ((2*m).factorial:ℂ) = (-4:ℂ)^m * γ) :
    c^(2*m) * (iteratedDeriv (2*m) (regularClock c D G) 0 / ((2*m).factorial:ℂ)) = γ := by
  have hfact : ((2*m).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have e : jet (regularClock c D G) = rescale (argumentScale c) (jet (clock D G)) := scale ac (argumentScale c)
  rw [← clear (clock D G) (2*m),mul_div_cancel_left₀ _ hfact] at he
  rw [← clear (regularClock c D G) (2*m),mul_div_cancel_left₀ _ hfact,e,coeff_rescale,he,
    ← mul_assoc,← mul_assoc,← mul_pow,pow_mul,← mul_pow]
  have h : (c*argumentScale c)^2*(-4)=1 := by
    unfold argumentScale
    rw [mul_pow,inv_pow,mul_pow,mul_pow,Complex.I_sq]
    field_simp
    <;> ring
  rw [h,one_pow,one_mul]

#print axioms normalized
#print axioms beta
end
end OrbTowers30.Jets



namespace OrbTowers30.Jets
open PowerSeries Filter Direct Realization ComplexFold
open scoped Topology
noncomputable section

def normalizedRoot (c : ℂ) (D G : ℂ → ℂ) (t : ℂ) := 2 / regularClock c D G t

structure Germ (a c : ℂ) (T D G : ℂ → ℂ) : Prop where
  cne : c≠0
  ad : AnalyticAt ℂ D 0
  d0 : D 0=1
  ag : AnalyticAt ℂ G 0
  g0 : G 0=0
  left : ∀ᶠ z in 𝓝 0, fold a T z=(z*D z)^2 ∧ G (z*D z)=z
  right : ∀ᶠ t in 𝓝 0, G t * D (G t)=t ∧ fold a T (G t)=t^2 ∧ fold a T (G (-t))=t^2

theorem canonical {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G) :
    AnalyticAt ℂ (regularClock c D G) 0 ∧ regularClock c D G 0=2 ∧
    AnalyticAt ℂ (normalizedRoot c D G) 0 ∧ normalizedRoot c D G 0=1 ∧
    ∀ᶠ t in 𝓝 0, t≠0 →
      (t*normalizedRoot c D G t)^2=invE c G t ∧
      2/(t*normalizedRoot c D G t) = regularClock c D G t / t := by
  have hi := h.right.mono fun _ e => e.1
  have ac := (clock_identity D G h.ad h.ag h.g0 hi).1
  have ar : AnalyticAt ℂ (regularClock c D G) 0 :=
    (show AnalyticAt ℂ (clock D G) (argumentScale c*0) by simpa using ac).comp
      (show AnalyticAt ℂ (fun t => argumentScale c*t) 0 from analyticAt_const.mul analyticAt_id)
  have r0 : regularClock c D G 0=2 := by simp [regularClock,clock,h.g0,h.d0]; norm_num
  have rn : regularClock c D G 0≠0 := by rw [r0]; norm_num
  refine ⟨ar,r0,analyticAt_const.div ar rn,by simp [normalizedRoot,r0],?_⟩
  filter_upwards [ar.continuousAt.eventually_ne rn,normalized c h.cne D G h.ag h.g0 hi]
    with t hr he ht
  let q := (lambda c G t)⁻¹-(lambda c G (-t))⁻¹
  have e : regularClock c D G t = -2*Complex.I*t*q := he ht
  have nq : q≠0 := by
    intro hq
    rw [e,hq,mul_zero] at hr
    exact hr rfl
  constructor
  · change (t*(2/regularClock c D G t))^2 = -(q⁻¹^2)
    rw [e,mul_pow,div_pow,mul_pow,mul_pow,mul_pow,Complex.I_sq]
    field_simp
    <;> ring
  · unfold normalizedRoot
    field_simp

def coefficient (c : ℂ) (D G : ℂ → ℂ) (m : ℕ) :=
  iteratedDeriv (2*m) (regularClock c D G) 0 / ((2*m).factorial:ℂ)

/-- The same formal polynomial and rational series work at all orders,
and agree with the normalized analytic clocks of both folds. -/
theorem realized_111 (d₀ : ℂ) (hd : Complex.cos d₀=d₀) :
    let s := Complex.sin d₀
    let a := 1+s
    ∃ (B : QP⟦X⟧) (R : ℚ⟦X⟧) (x T D G U V : ℂ → ℂ),
    PolyClock B ∧ OrdinaryClock R ∧
    AnalyticAt ℂ x 0 ∧ x 0=d₀ ∧ AnalyticAt ℂ T 0 ∧ T 0=0 ∧
    (∀ᶠ z in 𝓝 0, x (a*z) = Complex.exp (a*z) * Complex.cos (x (a*z)) ∧
        a*T z = x (a*z) * Complex.tan (x (a*z)) - s - a*z ∧
        (1+z+T z)*deriv T z=(Complex.exp (2*a*z)-1)/a) ∧
    Germ a a T D G ∧ Germ 2 1 ordinaryT U V ∧ ∀ m : ℕ, 1 ≤ m →
    a^(2*m)*coefficient a D G m =
       Polynomial.eval₂ (algebraMap ℚ ℂ) s (gamma B m) ∧
    coefficient 1 U V m = algebraMap ℚ ℂ (gamma R m) ∧
    (gamma B m).eval 1 = gamma R m ∧
    ∃ M : ℕ, ∃ N : ZP, LeastDen (gamma B m) M N ∧
      (gamma R m).den ∣ M ∧ M / (gamma R m).den = M.gcd (N.eval 1).natAbs ∧
      multiplicity 2 M = d m ∧ multiplicity 2 (gamma R m).den = d m ∧
      red N = Polynomial.X^m := by
  obtain ⟨h0,ha⟩ := simple d₀ hd
  obtain ⟨B,R,hb,hr,h⟩ := all_orders
  obtain ⟨x,T,D,G,ax,xd,at0,ht,he,ad,d0,ag,g0,ed,eg,ac,ec⟩ :=
    physical_coefficients d₀ hd h0 ha B hb
  obtain ⟨U,V,au,u0,av,v0,eu,ev,ac',ec'⟩ := ordinary_coefficients R hr
  refine ⟨B,R,x,T,D,G,U,V,hb,hr,ax,xd,at0,ht,he,
    ⟨ha,ad,d0,ag,g0,ed,eg⟩,⟨one_ne_zero,au,u0,av,v0,eu,ev⟩,?_⟩
  intro m hm
  refine ⟨beta _ ha _ _ ac m _ (ec m),?_,h m hm⟩
  simpa [coefficient] using beta 1 one_ne_zero _ _ ac' m _ (ec' m)

#print axioms canonical
#print axioms realized_111
end
end OrbTowers30.Jets



namespace OrbTowers30.Jets
open Complex Filter ComplexFold
open scoped Topology
noncomputable section

/-- Scalar derivative in the two-step tower at a fixed pair. -/
lemma pair_derivative (L U V : ℂ) (hu : L*exp V=U) (hv : -L*exp U=V) :
    let f := fun p => exp (L*exp (-L*p))
    f (exp U) = exp U ∧ deriv f (exp U) = U*V := by
  have h := (((((hasDerivAt_id' (exp U)).const_mul (-L)).cexp).const_mul L).cexp).deriv
  refine ⟨by dsimp only; rw [hv,hu],?_⟩
  rw [hv,hu] at h
  refine h.trans ?_
  calc
    _ = (L * exp V) * (-L * exp U) := by ring
    _ = _ := by rw [hu,hv]

lemma argument_square (c : ℂ) (hc : c≠0) (t : ℂ) :
    -(c^2)*(2*(argumentScale c*t))^2=t^2 := by
  unfold argumentScale
  rw [mul_pow,mul_pow,inv_pow,mul_pow,mul_pow,Complex.I_sq]
  field_simp
  <;> ring

/-- The scalar parameter at either branch agrees with κΔ=t². -/
theorem physical_alignment (d a t z x : ℂ) (T : ℂ → ℂ) (ha : a≠0)
    (hx : x = exp (a*z)*cos x) (ht : a*T z=x*tan x-sin d-a*z)
    (hz : fold a T z=(2*(argumentScale a*t))^2) :
    let y := exp (-sin d)
    let L := I*exp (a*z)*exp (-(x*tan x))
    let Δ := -I*L-y
    let U := x*tan x+x*I
    let f := fun p => exp (L*exp (-L*p))
    L=I*(y+Δ) ∧ (a/y)*Δ=t^2 ∧ f (exp U)=exp U ∧ deriv f (exp U)=exp (2*(a*z)) := by
  obtain ⟨hu,hv,hμ,hl⟩ := physical_parameter d a z x (T z) hx ht
  obtain ⟨e,ed⟩ := pair_derivative _ _ _ hu hv
  refine ⟨?_,?_,e,ed.trans hμ⟩
  · linear_combination (I*exp (a*z)*exp (-(x*tan x))) * Complex.I_sq
  · rw [hl,← argument_square a ha t,← hz]
    unfold fold
    rw [neg_mul a]
    field_simp [Complex.exp_ne_zero]
    <;> ring

/-- Ordinary parameter and one-step multiplier at either branch. -/
theorem ordinary_alignment (t z : ℂ)
    (hz : fold 2 ordinaryT z=(2*(argumentScale 1*t))^2) :
    let μ := exp (2*z)
    let L := μ * exp (-μ)
    let p := exp μ
    exp 1 * (L-exp (-1))/2=t^2 ∧ exp (L*p)=p ∧ deriv (fun q => exp (L*q)) p=μ := by
  obtain ⟨hp,hq,he,_⟩ := ordinary z
  refine ⟨?_,hq.symm,?_⟩
  · rw [he,hz]
    simpa using argument_square 1 one_ne_zero t
  · let μ := exp (2*z)
    let L := μ * exp (-μ)
    let p := exp μ
    have e := (((hasDerivAt_id' p).const_mul L).cexp).deriv
    refine e.trans ?_
    change exp (L*p) * (L*1) = μ
    change p = exp (L*p) at hq
    change L*p=μ at hp
    rw [mul_one,← hq,mul_comm,hp]

#print axioms physical_alignment
#print axioms ordinary_alignment
end
end OrbTowers30.Jets




namespace OrbTowers30.Jets
open PowerSeries Filter Direct Realization ComplexFold
open scoped Topology
noncomputable section

theorem clock_series {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G) :
    HasFPowerSeriesAt (regularClock c D G) (FormalMultilinearSeries.ofScalars ℂ
      (fun n => if n=0 then 2 else if n%2=1 then 0 else coefficient c D G (n/2))) 0 := by
  obtain ⟨ar,r0,_⟩ := canonical h
  have even : (fun z => regularClock c D G (-z)) = regularClock c D G := by
    funext z
    unfold regularClock clock
    rw [mul_neg,neg_neg,add_comm]
  have e : (fun n => iteratedDeriv n (regularClock c D G) 0 / (n.factorial:ℂ)) =
      (fun n => if n=0 then 2 else if n%2=1 then 0 else coefficient c D G (n/2)) := by
    funext n
    by_cases hn : n=0
    · subst n; simp [r0]
    rw [ite_eq_right hn]
    split
    · rename_i ho
      have he := iteratedDeriv_comp_neg n (regularClock c D G) 0
      have hp : (-1:ℂ)^n = -1 := by
        obtain ⟨k,hk⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
        rw [hk,pow_succ,pow_mul,show (-1:ℂ)^2=1 by norm_num,one_pow,one_mul]
      rw [even,hp,neg_zero,smul_eq_mul] at he
      have hz : iteratedDeriv n (regularClock c D G) 0=0 := by linear_combination he/2
      rw [hz,zero_div]
    · unfold coefficient
      rw [show 2*(n/2)=n by omega]
  have hs := ar.hasFPowerSeriesAt
  rw [e] at hs
  exact hs

lemma germ_parameters {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G) :
    ∀ᶠ t in 𝓝 0, let z := G (2*(argumentScale c*t)); let z' := G (2*(argumentScale c*(-t))); -(c^2)*fold a T z=t^2 ∧ -(c^2)*fold a T z'=t^2 ∧ (t≠0 → z≠z') := by
  have am : AnalyticAt ℂ (fun t => 2*(argumentScale c*t)) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  have tm : Tendsto (fun t => 2*(argumentScale c*t)) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have tn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  filter_upwards [tm.eventually h.right,tn.eventually (tm.eventually h.right)] with t hp hn
  refine ⟨?_,?_,?_⟩
  · rw [hp.2.1,argument_square c h.cne]
  · rw [hn.2.1,argument_square c h.cne,neg_sq]
  · intro ht he
    have ee := hp.1
    rw [he,hn.1] at ee
    have hq : argumentScale c * t=0 := by
      rw [mul_neg] at ee
      linear_combination -ee/4
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h.cne)) ht hq

#print axioms clock_series
#print axioms germ_parameters
end
end OrbTowers30.Jets



namespace OrbTowers30.Formula
open PowerSeries Finset Direct Realization Inversion
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]

/-- Negative first power in the printed Lagrange formula, with the pole
cleared by writing t/G(t)=D(G(t)). -/
theorem reciprocal (G D Z : A⟦X⟧) (hg : constantCoeff G=0)
    (gi : G.subst (X*D)=X) (dz : D*Z=1) (n : ℕ) :
    ((n+1:ℕ):A) * coeff (n+2) (D.subst G) = -coeff (n+2) (Z^(n+1)) := by
  have hd := congrArg (derivative (R:=A)) dz
  simp only [Derivation.leibniz,smul_eq_mul,derivative_one] at hd
  have hdz : derivative D * Z^2 = -derivative Z := by
    have hh := congrArg (fun z => z * Z) hd
    change (D * derivative Z + Z * derivative D) * Z = 0*Z at hh
    linear_combination hh - derivative Z * dz
  have he : derivative (X*D) * Z^(n+2) =
      Z^(n+1) - X * (Z^n * derivative Z) := by
    rw [Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,pow_add,pow_succ]
    linear_combination X * Z^n * hdz + Z^n * Z * dz
  have h0 : constantCoeff (X*D)=0 := by simp
  have hv := change_variable D Z dz (n+2) (D.subst G)
  have hf : D * (derivative (X*D) * Z^(n+2+1)) = derivative (X*D) * Z^(n+2) := by
    rw [pow_succ _ (n+2)]
    linear_combination derivative (X*D) * Z^(n+2) * dz
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hg)
    (HasSubst.of_constantCoeff_zero' h0),gi,X_subst,hf,he,
    map_sub,coeff_succ_X_mul] at hv
  have hp := coeff_derivative (Z^(n+1)) (n+1)
  rw [derivative_pow,Nat.add_sub_cancel,mul_assoc,coeff_natCast_mul] at hp
  rw [← hv]
  push_cast at hp ⊢
  linear_combination -hp

lemma even_clock (G D B : A⟦X⟧) (hg : constantCoeff G=0) (hg1 : coeff 1 G=1)
    (hi : (X*D).subst G=X)
    (hc : 2 * (rescale (-4:A) B).subst (X^2:A⟦X⟧) * (G * rescale (-1:A) G) =
      X * (rescale (-1:A) G - G)) (m : ℕ) :
    (-4:A)^m * gamma B m = 2 * coeff (2*m) (D.subst G) := by
  rw [subst_mul (HasSubst.of_constantCoeff_zero' hg),
    subst_X (HasSubst.of_constantCoeff_zero' hg)] at hi
  have hn := congrArg (rescale (-1:A)) hi
  rw [map_mul,rescale_X] at hn
  have ng : G≠0 := by intro h; simp [h] at hg1
  have nr : rescale (-1:A) G≠0 := by
    intro h
    have h1 := congrArg (coeff 1) h
    rw [coeff_rescale,hg1,map_zero] at h1
    norm_num at h1
  have hh : 2*(rescale (-4:A) B).subst (X^2:A⟦X⟧) =
      D.subst G + rescale (-1:A) (D.subst G) := by
    apply mul_right_cancel₀ (mul_ne_zero ng nr)
    rw [hc]
    simp only [map_neg,map_one,neg_mul,one_mul,neg_smul,one_smul] at hn
    linear_combination -rescale (-1:A) G * hi - G * hn
  have h := congrArg (coeff (2*m)) hh
  rw [two_mul (_ : A⟦X⟧),map_add,map_add,
    coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_mul_right 2 m),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),Algebra.algebraMap_self_apply,
    coeff_rescale,coeff_rescale,pow_mul,show (-1:A)^2=1 by ring,one_pow,one_mul] at h
  unfold gamma
  linear_combination h

lemma weighted_inverse (V G D Z : A⟦X⟧) (hu : OddUnits A) (hw : Reversion.Weighted V)
    (hv : constantCoeff V=0) (hd : D^2=1+V) (hz : Z*D=1)
    (hg : constantCoeff G=0) (hg1 : coeff 1 G=1) (hi : (X*D).subst G=X) :
    (∀ m : ℕ, (2:A)^(m+1) ∣ coeff m (pairSum G)) ∧
    coeff 0 (pairProd G) = 0 ∧ coeff 1 (pairProd G) = -1 ∧
    ∀ m : ℕ, 2 ≤ m → (2:A)^m ∣ coeff m (pairProd G) := by
  have h : Traces V (pairSum G) (pairSum (G^2)) (pairProd G) := by
    refine ⟨?_,?_,trace_first G hg hg1,?_,?_,trace_product G⟩
    · simp [pairCoeff,coeff_zero_eq_constantCoeff,hg]
    · unfold pairProd
      rw [comp,show 2*0=0 by decide,coeff_zero_eq_constantCoeff,map_mul,hg,zero_mul]
    · intro m hm
      rw [pairCoeff]
      simpa [Inversion.expansion,Reversion.expansion] using lagrange_square V G D Z hv hg hi hz hd m hm 0 (by omega)
    · intro m hm
      rw [pairCoeff]
      have h := lagrange_square V G D Z hv hg hi hz hd m (by omega) 1 (by omega)
      rw [show 2*m-1-1=2*m-2 by omega] at h
      norm_num at h
      exact h
  exact Reversion.inverse_branches hu _ _ _ _ hw h.s0 h.p0 h.t1 h.hs h.ht h.hp

lemma rescale_C (a b : A) : rescale a (C b) = C b := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale,coeff_C]
  cases n <;> simp

lemma scale_exp [Algebra ℚ A] (v : A) (F : A⟦X⟧) (hf : constantCoeff F=0) :
    rescale v ((exp A).subst F) = (exp A).subst (rescale v F) := by
  have h : constantCoeff (v • (X:A⟦X⟧))=0 := by
    rw [constantCoeff_smul,constantCoeff_X,smul_zero]
  rw [rescale_eq_subst,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf)
    (HasSubst.of_constantCoeff_zero' h),← rescale_eq_subst]

theorem coefficient_formula (B : QP⟦X⟧) (h : PolyClock B) :
    ∃ D Z : QP⟦X⟧, constantCoeff D = 1 ∧ D*Z=1 ∧
    1 - (exp QP).subst (C (-(1+Polynomial.X : QP)) *
       FoldSeries.egf (foldedTau (1+Polynomial.X : QP))) =
      C (1+Polynomial.X) * X^2 * D^2 ∧
    ∀ m : ℕ, 1 ≤ m → (1-2*(m:QP))*gamma B m =
      2*(-1:QP)^m * coeff (2*m) (Z^(2*m-1)) := by
  obtain ⟨D,G,d0,g0,g1,hi,gi,fe,hc⟩ := branch_clock _ _ _ (foldedTau_spec _) h
  obtain ⟨Z,dz⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff D) by rw [d0]; exact isUnit_one)).exists_right_inv
  let v : QP := Polynomial.C (1/2:ℚ)
  have hv : (2:QP)*v=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (Polynomial.C : ℚ →+* QP)
      (show (2:ℚ)*(1/2)=1 by norm_num)
  have hv' : (4:QP)*v^2=1 := by
    rw [show (4:QP)=(2:QP)^2 by ring,← mul_pow,hv,one_pow]
  refine ⟨rescale v D,rescale v Z,?_,by rw [← map_mul,dz,map_one],?_,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff,d0]
  · let a := (1+Polynomial.X : QP)
    let T := FoldSeries.egf (foldedTau a)
    have ht : constantCoeff T = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simpa using (FoldSeries.egf_clear (foldedTau a) 0).trans (foldedTau_spec a).1
    have hs : constantCoeff (C (-a)*rescale (2:QP) T) = 0 := by
      rw [map_mul,← coeff_zero_eq_constantCoeff_apply (rescale _ _),coeff_rescale,pow_zero,
        one_mul,coeff_zero_eq_constantCoeff,ht,mul_zero]
    have e := congrArg (rescale v) fe
    unfold FoldSeries.scaled at e
    unfold T a at hs
    rw [map_sub,map_one,scale_exp v _ hs,map_mul,rescale_C,
      rescale_rescale,hv,rescale_one,RingHom.id_apply,map_mul,rescale_C,map_pow,
      map_mul (rescale v) X D,rescale_X,mul_pow,mul_pow] at e
    rw [e]
    have h4 := congrArg (C : QP →+* QP⟦X⟧) hv'
    rw [map_mul,map_pow,map_ofNat,map_one] at h4
    rw [map_mul C (4:QP),map_ofNat]
    linear_combination C (1+Polynomial.X : QP) * X^2 * (rescale v D)^2 * h4
  · intro m hm
    have he := even_clock G D B g0 g1 hi hc m
    have hu := reciprocal G D Z g0 gi dz (2*m-2)
    rw [show 2*m-2+2=2*m by omega,show 2*m-2+1=2*m-1 by omega,
      Nat.cast_sub (by omega : 1≤2*m),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hu
    apply mul_left_cancel₀ (pow_ne_zero m (show (-4:QP)≠0 by
      intro hn; have hh := congrArg evOne hn; norm_num [evOne] at hh))
    rw [← map_pow,coeff_rescale]
    have ep : (-4:QP)^m * ((-1:QP)^m * v^(2*m))=1 := by
      rw [pow_mul,← mul_pow,← mul_pow,show (-4:QP)*(-1*v^2)=4*v^2 by ring,hv',one_pow]
    linear_combination (1-2*(m:QP))*he - 2*hu - 2*coeff (2*m) (Z^(2*m-1))*ep

#print axioms reciprocal
#print axioms weighted_inverse
#print axioms coefficient_formula
end OrbTowers30.Formula



namespace OrbTowers30.Invariant
open Complex Filter Jets ComplexFold
open scoped Topology
noncomputable section

def root (z : ℂ) := z ^ (1/2:ℂ)
lemma root_sq (z : ℂ) : root z ^ 2=z := by
  unfold root
  rw [← Complex.cpow_mul_nat]
  norm_num

lemma descend (f : ℂ → ℂ) (a : AnalyticAt ℂ f 0) (e : ∀ z, f (-z)=f z) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ z, g (z^2)=f z := by
  let g := f ∘ root
  have hg (z : ℂ) : g (z^2)=f z := by
    unfold g
    simp only [Function.comp_apply]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (root_sq (z^2)) with h|h
    · rw [h]
    · rw [h,e]
  have r0 : root 0=0 := by
    by_contra hn
    exact pow_ne_zero 2 hn (root_sq 0)
  have rc : ContinuousAt root 0 := Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (by simp)) (by norm_num)
  have tr : Tendsto root (𝓝 0) (𝓝 0) := by simpa [r0] using rc.tendsto
  have cg : ContinuousAt g 0 := (show ContinuousAt f (root 0) by rw [r0]; exact a.continuousAt).comp rc
  refine ⟨g,Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ cg,hg⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (tr.eventually a.eventually_analyticAt),
    self_mem_nhdsWithin] with z az hz
  have hn : root z≠0 := by
    intro h
    apply (show z≠0 from hz)
    rw [← root_sq z,h]; norm_num
  have af : AnalyticAt ℂ (fun x : ℂ => x^2) (root z) := analyticAt_id.pow 2
  have df : deriv (fun x : ℂ => x^2) (root z) ≠ 0 := by
    rw [((hasDerivAt_id' (root z)).fun_pow 2).deriv]
    simp [hn]
  have ah : AnalyticAt ℂ (g ∘ fun x : ℂ => x^2) (root z) := by
    rw [show (g ∘ fun x : ℂ => x^2) = f from funext hg]
    exact az
  have aa := (analyticAt_comp_iff_of_deriv_ne_zero af df).mp ah
  rw [root_sq] at aa
  exact aa.differentiableAt

def branchUnit (c : ℂ) (D G : ℂ → ℂ) (z : ℂ) := D (G (2*(argumentScale c*z)))

def b (c : ℂ) (G : ℂ → ℂ) (t : ℂ) :=
  (lambda c G t)⁻¹ + (lambda c G (-t))⁻¹

theorem remove_pole {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0=deriv D 0/c ∧ ∀ᶠ t in 𝓝 0, t≠0 → B (t^2)=b c G t := by
  let U := branchUnit c D G
  let r := argumentScale c
  let k := 4*c*r
  have mr : r ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h.cne)
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h.cne) mr
  have am : AnalyticAt ℂ (fun t => 2*(r*t)) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  have tm : Tendsto (fun t => 2*(r*t)) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have ag : AnalyticAt ℂ (D ∘ G) 0 :=
    (show AnalyticAt ℂ D (G 0) by rw [h.g0]; exact h.ad).comp h.ag
  have au : AnalyticAt ℂ U 0 :=
    (show AnalyticAt ℂ (D ∘ G) (2*(r*0)) by simpa using ag).comp (f:=fun t : ℂ => 2*(r*t)) am
  let Q := dslope U 0
  have aq : AnalyticAt ℂ Q 0 := au.dslope 0
  have an : AnalyticAt ℂ (fun t => Q (-t)) 0 :=
    (show AnalyticAt ℂ Q (-0) by simpa using aq).comp analyticAt_id.neg
  let F := fun t => (Q t + Q (-t))/k
  have af : AnalyticAt ℂ F 0 := (aq.add an).div analyticAt_const hk
  obtain ⟨B,ab,eb⟩ := descend F af (fun t => by unfold F; rw [neg_neg,add_comm])
  have he : ∀ᶠ t in 𝓝 0, t≠0 → (lambda c G t)⁻¹=U t/(k*t) := by
    filter_upwards [log_coordinate c G h.ag h.g0,tm.eventually h.right] with t l g ht
    have el : lambda c G t * U t = k*t := by
      rw [l]
      change 2*c*G (2*(r*t))*D (G (2*(r*t))) = 4*c*r*t
      rw [mul_assoc _ (G _) _,g.1]; ring
    rw [eq_div_iff (mul_ne_zero hk ht),← el,inv_mul_cancel_left₀]
    intro hz
    rw [hz,zero_mul] at el
    exact mul_ne_zero hk ht el.symm
  have tn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  have dg : deriv G 0=1 := by
    have jd : HasDerivAt (fun t => G t*D (G t)) 1 0 :=
      (hasDerivAt_id' (0:ℂ)).congr_of_eventuallyEq (h.right.mono fun _ e => e.1)
    have hd : AnalyticAt ℂ D (G 0) := by rw [h.g0]; exact h.ad
    have je := (h.ag.differentiableAt.hasDerivAt.mul
      (hd.differentiableAt.hasDerivAt.comp (0:ℂ) h.ag.differentiableAt.hasDerivAt)).unique jd
    simpa [h.g0,h.d0] using je
  have dU : deriv U 0=deriv D 0*(2*r) := by
    have de : HasDerivAt G 1 (2*(r*0)) := by
      rw [mul_zero,mul_zero,← dg]
      exact h.ag.differentiableAt.hasDerivAt
    have dd : HasDerivAt D (deriv D 0) (G (2*(r*0))) := by
      rw [mul_zero,mul_zero,h.g0]
      exact h.ad.differentiableAt.hasDerivAt
    have dx := ((hasDerivAt_id' (0:ℂ)).const_mul r).const_mul (2:ℂ)
    have du : HasDerivAt U (deriv D 0 * (1*(2*(r*1)))) 0 :=
      dd.comp (0:ℂ) (de.comp (0:ℂ) dx)
    simpa using du.deriv
  refine ⟨B,ab,?_,?_⟩
  · have ej := eb 0
    rw [show (0:ℂ)^2=0 by norm_num] at ej
    rw [ej]
    unfold F Q k
    rw [neg_zero,dslope_same,dU]
    field_simp [h.cne]
    <;> ring
  filter_upwards [he,tn.eventually he] with t hp hn ht
  rw [eb,b,hp ht,hn (neg_ne_zero.mpr ht)]
  have eq (x : ℂ) : x*Q x=U x-U 0 := by simpa [Q,smul_eq_mul] using sub_smul_dslope U 0 x
  unfold F
  field_simp
  linear_combination eq t - eq (-t)

/-- The two analytic invariants are functions of t² and the second one
descends through the first. The scaling κ converts t² to Δ. -/
theorem invariants {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G) (κ : ℂ) :
    ∃ E B : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0=0 ∧ deriv E 0=1 ∧
      deriv (fun Δ => E (κ*Δ)) 0=κ ∧ AnalyticAt ℂ B 0 ∧ B 0=deriv D 0/c ∧
      ∀ᶠ t in 𝓝 0, t≠0 → E (t^2)=invE c G t ∧ B (invE c G t)=b c G t := by
  obtain ⟨_,_,ar,r0,er⟩ := canonical h
  have even (z : ℂ) : normalizedRoot c D G (-z)=normalizedRoot c D G z := by
    unfold normalizedRoot regularClock clock
    rw [mul_neg,neg_neg,add_comm]
  obtain ⟨R,aR,eR⟩ := descend _ ar even
  have hR : R 0=1 := by simpa [r0] using eR 0
  let E := fun z => z*R z^2
  have aE : AnalyticAt ℂ E 0 := analyticAt_id.mul (aR.pow 2)
  have e0 : E 0=0 := by simp [E]
  have de : deriv E 0=1 := by
    have he : HasDerivAt E (1 * R 0^2 + 0 * deriv (fun z => R z^2) 0) 0 :=
      (hasDerivAt_id' (0:ℂ)).mul
        (show AnalyticAt ℂ (fun z => R z^2) 0 from aR.pow 2).differentiableAt.hasDerivAt
    simpa [hR] using he.deriv
  have dk : deriv (fun Δ => E (κ*Δ)) 0=κ := by
    have hd : HasDerivAt E 1 (κ*0) := by
      rw [mul_zero,← de]
      exact aE.differentiableAt.hasDerivAt
    simpa [Function.comp_def] using (hd.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_mul κ)).deriv
  obtain ⟨U,au,u0,ue,_⟩ := inverse_at aE e0 (by rw [de]; exact one_ne_zero)
  obtain ⟨F,af,f0,ef⟩ := remove_pole h
  have ts : Tendsto (fun t : ℂ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using (show AnalyticAt ℂ (fun t : ℂ => t^2) 0 from analyticAt_id.pow 2).continuousAt.tendsto
  refine ⟨E,F ∘ U,aE,e0,de,dk,(show AnalyticAt ℂ F (U 0) by rwa [u0]).comp au,by rw [Function.comp_apply,u0,f0],?_⟩
  filter_upwards [er,ef,ts.eventually ue] with t et ft ut ht
  have ev : E (t^2)=invE c G t := by
    unfold E
    rw [eR,← mul_pow,(et ht).1]
  exact ⟨ev,by rw [Function.comp_apply,← ev,ut,ft ht]⟩

#print axioms descend
#print axioms remove_pole
#print axioms invariants
end
end OrbTowers30.Invariant



namespace OrbTowers30.Cycles
open Function Complex
open scoped ComplexConjugate
noncomputable section

def H (y : ℝ) (x : ℂ) := exp (I*y*conj x)
def g (y : ℝ) := (H y)^[2]
def weight (y : ℝ) (x : ℂ) := I*y*H y x

lemma square (y : ℝ) : g y = fun x => exp (I*y*exp (-(I*y)*x)) := by
  funext x
  change exp (I*y*conj (exp (I*y*conj x))) = _
  rw [← Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,
    starRingEnd_self_apply,neg_mul]

lemma weight_ne {y : ℝ} (hy : y≠0) (z : ℂ) : weight y z≠0 :=
  mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy)) (exp_ne_zero _)

lemma deriv_square (y : ℝ) (x : ℂ) :
    HasDerivAt (g y) (weight y (H y x)*conj (weight y x)) x := by
  have e : H y (H y x)=exp (I*y*exp (-(I*y)*x)) := congrFun (square y) x
  unfold weight
  rw [square,e,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
  have h : conj (H y x)=exp (-(I*y)*x) := by
    unfold H
    rw [← Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,
      starRingEnd_self_apply,neg_mul]
  rw [h]
  convert (((((hasDerivAt_id' x).const_mul (-(I*y))).cexp).const_mul (I*y)).cexp) using 1
  ring

def μ (y : ℝ) (n : ℕ) (x : ℂ) := deriv ((g y)^[n]) x

lemma derivative_iter (y : ℝ) (n : ℕ) (x : ℂ) :
    HasDerivAt ((g y)^[n]) (μ y n x) x := by
  unfold μ
  apply DifferentiableAt.hasDerivAt
  exact (show Differentiable ℂ (g y) from fun z => (deriv_square y z).differentiableAt).iterate n x

lemma step (y : ℝ) (n : ℕ) (x : ℂ) :
    μ y (n+1) x = weight y (H y ((g y)^[n] x))*conj (weight y ((g y)^[n] x))*μ y n x := by
  unfold μ
  rw [iterate_succ']
  exact ((deriv_square y _).comp x (derivative_iter y n x)).deriv

lemma mu_ne {y : ℝ} (hy : y≠0) (n : ℕ) (x : ℂ) : μ y n x ≠ 0 := by
  induction n with
  | zero => simp [μ]
  | succ n ih =>
    rw [step]
    exact mul_ne_zero (mul_ne_zero (weight_ne hy _) ((map_ne_zero _).mpr (weight_ne hy _))) ih

lemma transport (y : ℝ) (n : ℕ) (x : ℂ) :
    μ y n (H y x)*weight y x = weight y ((g y)^[n] x)*conj (μ y n x) := by
  induction n with
  | zero => simp [μ]
  | succ n ih =>
    have co : (g y)^[n] (H y x) = H y ((g y)^[n] x) := by
      unfold g
      rw [← iterate_mul,← iterate_succ_apply,iterate_succ_apply']
    rw [step,step,co,map_mul,map_mul,starRingEnd_self_apply,iterate_succ_apply']
    change _ = weight y (H y (H y ((g y)^[n] x))) * _
    linear_combination weight y (H y (H y ((g y)^[n] x))) *
      conj (weight y (H y ((g y)^[n] x))) * ih

lemma merge (y : ℝ) (k n : ℕ) (x : ℂ) :
    μ y (k+n) x = μ y k ((g y)^[n] x) * μ y n x := by
  unfold μ
  rw [iterate_add]
  exact ((derivative_iter y k _).comp x (derivative_iter y n x)).deriv

lemma odd_multiplier {y : ℝ} (hy : y≠0) (k : ℕ) (x : ℂ)
    (hp : (H y)^[2*k+1] x=x) : ∃ r : ℝ, 0<r ∧ μ y (2*k+1) x = r := by
  rw [iterate_succ_apply',iterate_mul] at hp
  change H y ((g y)^[k] x)=x at hp
  let z := (g y)^[k] x
  let v := weight y z * conj (μ y k x)
  have nv : v≠0 := mul_ne_zero (weight_ne hy _) ((map_ne_zero _).mpr (mu_ne hy k x))
  refine ⟨normSq v,Complex.normSq_pos.mpr nv,?_⟩
  have eq : (g y)^[k+1] x=H y x := by
    rw [iterate_succ_apply']
    change H y (H y ((g y)^[k] x)) = _
    rw [hp]
  rw [show 2*k+1=k+(k+1) by omega,merge,eq,step,hp,← Complex.mul_conj]
  unfold v z
  rw [map_mul,starRingEnd_self_apply]
  linear_combination conj (weight y ((g y)^[k] x)) * μ y k x * transport y k x

lemma even_multiplier {y : ℝ} (hy : y≠0) (k : ℕ) (x : ℂ)
    (hp : (H y)^[2*k] x=x) : μ y k (H y x)=conj (μ y k x) := by
  rw [iterate_mul] at hp
  change (g y)^[k] x=x at hp
  have h := transport y k x
  rw [hp,mul_comm (weight y x)] at h
  exact mul_right_cancel₀ (weight_ne hy x) h

def orbit (f : ℂ → ℂ) (x : ℂ) := Set.range (fun i : ℕ => f^[i] x)

lemma split (y : ℝ) (x : ℂ) :
    orbit (H y) x = orbit (g y) x ∪ orbit (g y) (H y x) := by
  ext z
  constructor
  · rintro ⟨n,rfl⟩
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with e|e
    · exact Or.inl ⟨n/2,by dsimp only; unfold g; rw [← iterate_mul,← e]⟩
    · exact Or.inr ⟨n/2,by dsimp only; unfold g; rw [← iterate_mul,← iterate_succ_apply,Nat.succ_eq_add_one,← e]⟩
  · rintro (⟨n,rfl⟩|⟨n,rfl⟩)
    · exact ⟨2*n,by dsimp only; unfold g; rw [iterate_mul]⟩
    · exact ⟨2*n+1,by dsimp only; unfold g; rw [iterate_succ_apply,iterate_mul]⟩

theorem odd_cycle {y : ℝ} (hy : y≠0) (k : ℕ) (x : ℂ)
    (hp : minimalPeriod (H y) x=2*k+1) :
    minimalPeriod (g y) x=2*k+1 ∧ orbit (H y) x=orbit (g y) x ∧
    ∃ r : ℝ, 0<r ∧ μ y (2*k+1) x = r := by
  have hx : (H y)^[2*k+1] x = x := by rw [← hp,iterate_minimalPeriod]
  refine ⟨?_,?_,odd_multiplier hy k x hx⟩
  · unfold g
    have hg : Nat.gcd (2*k+1) 2 = 1 := by
      rw [Nat.gcd_comm,Nat.gcd_rec,show (2*k+1)%2=1 by omega]
      norm_num
    rw [minimalPeriod_iterate_eq_div_gcd (by decide : 2≠0),hp,hg,Nat.div_one]
  · rw [split]
    apply Set.union_eq_self_of_subset_right
    rintro _ ⟨n,rfl⟩
    have he : (g y)^[k+1] x=H y x := by
      unfold g
      rw [← iterate_mul,show 2*(k+1)=2*k+1+1 by omega,iterate_succ_apply',hx]
    exact ⟨n+(k+1),by dsimp only; rw [iterate_add_apply,he]⟩

theorem even_cycle {y : ℝ} (hy : y≠0) (k : ℕ) (hk : 0<k) (x : ℂ)
    (hp : minimalPeriod (H y) x=2*k) :
    minimalPeriod (g y) x=k ∧ minimalPeriod (g y) (H y x)=k ∧
    orbit (H y) x=orbit (g y) x ∪ orbit (g y) (H y x) ∧
    Disjoint (orbit (g y) x) (orbit (g y) (H y x)) ∧
    μ y k (H y x)=conj (μ y k x) := by
  have hx : IsPeriodicPt (H y) (2*k) x := by rw [← hp]; exact isPeriodicPt_minimalPeriod _ _
  have hper : x ∈ periodicPts (H y) := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have hg : Nat.gcd (2*k) 2=2 := Nat.gcd_eq_right (dvd_mul_right _ _)
  refine ⟨?_,?_,split y x,?_,even_multiplier hy k x hx⟩
  · unfold g
    rw [minimalPeriod_iterate_eq_div_gcd (by decide : 2≠0),hp,hg,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  · unfold g
    rw [minimalPeriod_iterate_eq_div_gcd (by decide : 2≠0),minimalPeriod_apply hper,hp,hg,
      Nat.mul_div_cancel_left _ (by decide : 0<2)]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨m,rfl⟩ ⟨n,e⟩
    change (g y)^[n] (H y x) = (g y)^[m] x at e
    unfold g at e
    rw [← iterate_mul,← iterate_mul,← iterate_succ_apply] at e
    have ee : (H y)^[(2*n+1)%(2*k)] x = (H y)^[(2*m)%(2*k)] x := by
      rw [hx.iterate_mod_apply,hx.iterate_mod_apply,e]
    have eq := (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hp]; exact Nat.mod_lt _ (by omega)) (by rw [hp]; exact Nat.mod_lt _ (by omega))).mp ee
    have hmod := congrArg (· % 2) eq
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k),Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)] at hmod
    omega

#print axioms square
#print axioms odd_cycle
#print axioms even_cycle
end
end OrbTowers30.Cycles



namespace OrbTowers30.ClockChange
open PowerSeries Jets ComplexFold Filter Finset
open scoped Topology
noncomputable section

lemma first_three (B Q : ℂ⟦X⟧) (hb : coeff 0 B=1)
    (h : (1+X*Q)*(B*B)=1) :
    gamma B 1 = -coeff 0 Q ∧
    gamma B 2 = 3/4*(coeff 0 Q)^2 - coeff 1 Q ∧
    gamma B 3 = -5/8*(coeff 0 Q)^3+3/2*coeff 0 Q*coeff 1 Q-coeff 2 Q := by
  have h0 : gamma B 0=2 := by rw [gamma,hb,mul_one]
  have e1 := gamma_recurrence B Q hb h 0
  have e2 := gamma_recurrence B Q hb h 1
  have e3 := gamma_recurrence B Q hb h 2
  norm_num [sum_range_succ,h0] at e1 e2 e3
  rw [← coeff_zero_eq_constantCoeff_apply] at e1 e2 e3
  have h1 : gamma B 1 = -coeff 0 Q := by linear_combination e1/2
  rw [h1] at e2 e3
  have h2 : gamma B 2 = 3/4*(coeff 0 Q)^2 - coeff 1 Q := by linear_combination e2/4
  rw [h2] at e3
  exact ⟨h1,h2,by linear_combination e3/6⟩

theorem reparametrize (E : ℂ → ℂ) (a : AnalyticAt ℂ E 0) (e : E 0=0)
    (κ : ℂ) (hκ : κ≠0) (de : deriv E 0=κ) :
    ∃ (B : ℂ → ℂ) (Q : ℂ⟦X⟧), AnalyticAt ℂ B 0 ∧ B 0=1 ∧
      (∀ᶠ t in 𝓝 0, E (t^2/κ) = (t / B (t^2))^2) ∧
      (1+X*Q)*(jet B*jet B)=1 ∧
      (∀ n, coeff n Q = coeff (n+2) (jet E) / κ^(n+2)) ∧
      gamma (jet B) 0=2 ∧
      (∀ n : ℕ, 2 * ((n+1 : ℕ) : ℂ) * gamma (jet B) (n+1) =
        -∑ i ∈ range (n+1), ((n+1+i : ℕ) : ℂ) * coeff (n+1-i-1) Q * gamma (jet B) i) ∧
      gamma (jet B) 1 = -coeff 0 Q ∧
      gamma (jet B) 2 = 3/4*(coeff 0 Q)^2 - coeff 1 Q ∧
      gamma (jet B) 3 = -5/8*(coeff 0 Q)^3+3/2*coeff 0 Q*coeff 1 Q-coeff 2 Q := by
  let F := fun z => E (κ⁻¹*z)
  have am : AnalyticAt ℂ (fun z => κ⁻¹*z) 0 := analyticAt_const.mul analyticAt_id
  have af : AnalyticAt ℂ F 0 := (show AnalyticAt ℂ E (κ⁻¹*0) by simpa using a).comp am
  have f0 : F 0=0 := by simp [F,e]
  have hd : HasDerivAt E κ (κ⁻¹*0) := by rw [mul_zero,← de]; exact a.differentiableAt.hasDerivAt
  let A := dslope F 0
  have aa : AnalyticAt ℂ A 0 := af.dslope 0
  have a0 : A 0=1 := by
    rw [show A 0=deriv F 0 from dslope_same _ _]
    simpa [Function.comp_def,F,hκ] using (hd.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_mul κ⁻¹)).deriv
  have fa (z : ℂ) : F z=z*A z := by simpa [A,smul_eq_mul,f0] using (sub_smul_dslope F 0 z).symm
  let sq := fun z : ℂ => z^2
  have asq : AnalyticAt ℂ sq 1 := analyticAt_id.pow 2
  have dsq : deriv sq 1 ≠ 0 := by
    unfold sq
    rw [((hasDerivAt_id' (1:ℂ)).fun_pow 2).deriv]
    norm_num
  obtain ⟨r,ar,r1,_,er⟩ := inverse_at asq (by simp [sq] : sq 1=1) dsq
  let U := r ∘ A
  have au : AnalyticAt ℂ U 0 := (show AnalyticAt ℂ r (A 0) by rwa [a0]).comp aa
  have u0 : U 0=1 := by simp [U,a0,r1]
  have un : U 0≠0 := by rw [u0]; exact one_ne_zero
  have ta : Tendsto A (𝓝 0) (𝓝 1) := by simpa [a0] using aa.continuousAt.tendsto
  let B := fun z => (U z)⁻¹
  have ab : AnalyticAt ℂ B 0 := au.inv un
  have b0 : B 0=1 := by simp [B,u0]
  have be : (fun z => A z * (B z * B z)) =ᶠ[𝓝 0] (fun _ => 1) := by
    filter_upwards [ta.eventually er,au.continuousAt.eventually_ne un] with z hz hu
    change U z^2=A z at hz
    unfold B
    rw [← hz]
    field_simp
  have je := Jets.eq be
  rw [Jets.mul aa (show AnalyticAt ℂ (fun z => B z*B z) 0 from ab.mul ab),
    Jets.mul ab ab,Jets.const,map_one] at je
  have bj : coeff 0 (jet B)=1 := by rw [coeff_zero_eq_constantCoeff,Jets.zero,b0]
  let Q := PowerSeries.mk fun n => coeff (n+1) (jet A)
  have he : jet A=1+X*Q := by
    rw [add_comm]
    simpa [Jets.zero,a0,Q] using eq_X_mul_shift_add_const (jet A)
  rw [he] at je
  refine ⟨B,Q,ab,b0,?_,je,?_,by rw [gamma,bj,mul_one],
    gamma_recurrence _ _ bj je,first_three _ _ bj je⟩
  · have ts : Tendsto (fun t : ℂ => t^2) (𝓝 0) (𝓝 0) := by
      simpa using (show AnalyticAt ℂ (fun t : ℂ => t^2) 0 from analyticAt_id.pow 2).continuousAt.tendsto
    filter_upwards [ts.eventually (ta.eventually er)] with t h
    change U (t^2)^2=A (t^2) at h
    rw [div_eq_inv_mul]
    change F (t^2)=_
    rw [fa,← h]
    unfold B
    rw [div_inv_eq_mul,mul_pow]
  · intro n
    have jf : rescale κ⁻¹ (jet E) = X*jet A := by
      rw [← Jets.scale a]
      change jet F=_
      conv_lhs => rw [show F=(fun z => z*A z) from funext fa]
      rw [Jets.mul (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id) aa,Jets.ident]
    have j := congrArg (coeff (n+2)) jf
    rw [coeff_succ_X_mul,coeff_rescale,inv_pow,← div_eq_inv_mul] at j
    exact (coeff_mk _ _).trans j.symm

#print axioms first_three
#print axioms reparametrize
end
end OrbTowers30.ClockChange


namespace OrbTowers30.Parabolic
open Complex Jets
noncomputable section

def gen (a z : ℂ) := exp (a*(exp z-1))
def touch (n : ℕ) (a : ℂ) := iteratedDeriv n (gen a) 0
def scalar (L z : ℂ) := exp (L*exp (-L*z))
def germ (L P u : ℂ) := scalar L (P+u)-P

lemma deriv_gen (a z : ℂ) : HasDerivAt (gen a) (gen a z * (a*exp z)) z :=
  (((Complex.hasDerivAt_exp z).sub_const 1).const_mul a).cexp

lemma low (a : ℂ) :
    touch 1 a=a ∧ touch 2 a=a+a^2 ∧ touch 3 a=a+3*a^2+a^3 := by
  let F := fun z => a*exp z
  have df (z : ℂ) : HasDerivAt F (F z) z := (Complex.hasDerivAt_exp z).const_mul a
  have d1 : deriv (gen a) = fun z => gen a z * F z := funext fun z => (deriv_gen a z).deriv
  have d2 : deriv (deriv (gen a)) = fun z => gen a z * F z * F z + gen a z * F z := by
    rw [d1]
    funext z
    exact ((deriv_gen a z).mul (df z)).deriv
  have d3 := ((((deriv_gen a 0).mul (df 0)).mul (df 0)).add
    ((deriv_gen a 0).mul (df 0))).deriv
  have e : deriv (fun z => gen a z * F z * F z + gen a z * F z) 0 =
      (gen a 0 * F 0 * F 0 + gen a 0 * F 0)*F 0 + gen a 0 * F 0 * F 0 +
      (gen a 0 * F 0 * F 0 + gen a 0 * F 0) := d3
  have h : gen a 0=1 := by simp [gen]
  have f : F 0=a := by simp [F]
  have j2 : iteratedDeriv 2 (gen a)=deriv (deriv (gen a)) := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have j3 : iteratedDeriv 3 (gen a)=deriv (deriv (deriv (gen a))) := by
    rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,j2]
  unfold touch
  rw [iteratedDeriv_one,j3,j2,d2,e,d1,h,f]
  simp only [h,f] <;> exact ⟨by ring,by ring,by ring⟩

lemma shape (L P a : ℂ) (hp : P=exp a) (hl : L*exp (-L*P)=a) :
    germ L P = fun u => P*(gen a (-L*u)-1) := by
  funext u
  unfold germ scalar gen
  rw [mul_add,Complex.exp_add,← mul_assoc,hl,mul_sub,mul_one]
  congr 1
  conv_rhs => lhs; rw [hp]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem expansion (L P a : ℂ) (hp : P=exp a) (hl : L*exp (-L*P)=a)
    (hu : P*a*(-L)=1) (n : ℕ) (hn : 1≤n) :
    PowerSeries.coeff n (jet (germ L P)) =
      touch n a * (-L)^(n-1) / ((n.factorial:ℂ)*a) := by
  have ha : a≠0 := by intro h; simp [h] at hu
  have hfac : (n.factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have ag (z : ℂ) : AnalyticAt ℂ (gen a) z :=
    (analyticAt_const.mul (analyticAt_cexp.sub analyticAt_const)).cexp'
  have cg : ContDiff ℂ n (gen a) := contDiff_iff_contDiffAt.mpr (fun z => (ag z).contDiffAt)
  have hd : ContDiffAt ℂ n (fun u => gen a (-L*u)) 0 :=
    ((ag (-L*0)).comp (f:=fun u => -L*u) (analyticAt_const.mul analyticAt_id)).contDiffAt
  rw [eq_div_iff (mul_ne_zero hfac ha),← mul_assoc,mul_comm _ (n.factorial:ℂ),
    clear,shape L P a hp hl,iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub hd contDiffAt_const,
    iteratedDeriv_const,ite_eq_right (by omega : n≠0),sub_zero,iteratedDeriv_comp_const_mul cg]
  simp only [mul_zero]
  rw [show (-L)^n=(-L)^(n-1)*(-L) by rw [← pow_succ,Nat.sub_add_cancel hn]]
  unfold touch
  linear_combination (-L)^(n-1)*iteratedDeriv n (gen a) 0 * hu

lemma fixed (d : ℂ) (hd : cos d=d) :
    let a := sin d + d*I
    let v := sin d - d*I
    let L := I*exp (-sin d)
    L * exp v = a ∧ -L * exp a = v ∧ a * v = 1 := by
  have hn := (ComplexFold.simple d hd).1
  have h : d*tan d=sin d := by
    rw [Complex.tan_eq_sin_div_cos,hd,mul_div_cancel₀ _ hn]
  have e := ComplexFold.fixed_pair 0 d (by rw [Complex.exp_zero,one_mul,hd])
  dsimp only at e
  simpa only [h,Complex.exp_zero,mul_one,mul_zero] using e

lemma parameter (y P a v : ℂ)
    (hl : I*y*exp v=a) (hv : -(I*y)*P=v) (hp : exp a=P) :
    deriv (fun Δ => scalar (I*(y+Δ)) P-P) 0 = I*P*exp v*(1+v) := by
  have dl : HasDerivAt (fun Δ : ℂ => I*(y+Δ)) (I*1) 0 :=
    ((hasDerivAt_id' (0:ℂ)).const_add y).const_mul I
  have d := ((dl.mul ((dl.neg.mul_const P).cexp)).cexp.sub_const P).deriv
  simp only [Pi.mul_apply,Pi.neg_apply,add_zero,mul_one,hv,hl,hp] at d
  refine d.trans ?_
  conv_rhs => rhs; rw [← hv]
  ring

theorem parabolic (d : ℂ) (hd : cos d=d) :
    let s := sin d
    let y := exp (-s)
    let L := I*y
    let a := s + d*I
    let P := exp a
    let f := germ L P
    let A := deriv (fun Δ => scalar (I*(y+Δ)) P-P) 0
    let B := PowerSeries.coeff 2 (jet f)
    f 0=0 ∧ deriv f 0=1 ∧ B≠0 ∧ B= -L*(1+a)/2 ∧ A*B=(1+s)/y ∧
    PowerSeries.coeff 3 (jet f)/B^2 = 1-s/(3*(1+s)) ∧
    (∀ u, f u = P*(gen a (-L*u)-1)) ∧
    ∀ n : ℕ, 1≤n → PowerSeries.coeff n (jet f) =
      touch n a * (-L)^(n-1) / ((n.factorial:ℂ)*a) := by
  let s := sin d
  let y := exp (-s)
  let L := I*y
  let a := s+d*I
  let v := s-d*I
  let P := exp a
  let M := exp v
  have hy : y≠0 := exp_ne_zero _
  have hs : 1+s≠0 := (ComplexFold.simple d hd).2
  have hn : L≠0 := mul_ne_zero I_ne_zero hy
  obtain ⟨hl,hv,ha⟩ := fixed d hd
  change L*M=a at hl
  change -L*P=v at hv
  change a*v=1 at ha
  have an : a≠0 := by intro h; rw [h,zero_mul] at ha; exact zero_ne_one ha
  have av : a+v=2*s := by unfold a v; ring
  have ap : (1+a)*(1+v)=2*(1+s) := by linear_combination av + ha
  have anu : 1+a≠0 := by
    intro h; rw [h,zero_mul] at ap; exact mul_ne_zero (by norm_num) hs ap.symm
  have hu : P*a*(-L)=1 := by rw [show P*a*(-L)=a*(-L*P) by ring,hv,ha]
  have he : L*exp (-L*P)=a := by rw [hv]; exact hl
  have ex := expansion L P a rfl he hu
  have ec := shape L P a rfl he
  have ht := parameter y P a v hl hv rfl
  have hb : PowerSeries.coeff 2 (jet (germ L P)) = -L*(1+a)/2 := by
    rw [ex 2 (by decide),(low a).2.1]
    norm_num [Nat.factorial]
    field_simp
    <;> ring
  refine ⟨?_,?_,?_,hb,?_,?_,congrFun ec,ex⟩
  · change germ L P 0=0
    rw [ec]
    simp [gen]
  · change deriv (germ L P) 0=1
    rw [← Jets.first,ex 1 (by decide),(low a).1]
    simp [an]
  · rw [hb]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) anu) (by norm_num)
  · rw [ht,hb]
    apply (eq_div_iff hy).mpr
    calc
      _ = (P*a*(-L)) * ((1+a)*(1+v))/2 := by
        change I*P*M*(1+v) * (-L*(1+a)/2)*y=_
        rw [← hl]
        unfold L
        ring
      _ = _ := by rw [hu,ap]; ring
  · rw [hb,ex 3 (by decide),(low a).2.2]
    have hrel : a^2+1=2*s*a := by linear_combination a*av-ha
    norm_num [Nat.factorial]
    field_simp
    <;> ring_nf
    <;> grind

#print axioms expansion
#print axioms parabolic
end
end OrbTowers30.Parabolic




namespace OrbTowers30.Formula
open PowerSeries Direct

theorem general_channel {R A F : Type*} [CommRing R] [CommRing A] [CommRing F]
    [CharP F 2] [IsDomain F]
    (f : R →+* A) (hf : Function.Injective f) (g : R →+* F)
    (hu : OddUnits R) (ha : IsUnit (2:A)) (Q : A⟦X⟧)
    (h : ∀ i, ∃ q, f q=2^i * coeff i Q)
    (h1 : ∀ q, f q=coeff 0 Q → g q≠0) :
    ∃! B : A⟦X⟧, coeff 0 B=1 ∧ (1+X*Q)*(B*B)=1 ∧
      ∀ m : ℕ, 1≤m →
        (∃ t : R, f t=2^d m * gamma B m ∧ g t ≠ 0 ∧
          ∀ q : R, f q=coeff 0 Q → g t=(g q)^m) ∧
        ¬∃ y : R, f (2*y)=2^d m * gamma B m := by
  obtain ⟨v,hv⟩ := ha.exists_right_inv
  obtain ⟨B,hb,hr⟩ := has_root v hv Q
  choose q hq using h
  have hh : f (q 0)=coeff 0 Q := by simpa using hq 0
  refine ⟨B,⟨hb,hr,?_⟩,?_⟩
  · intro m hm
    obtain ⟨⟨t,ht,hg,hn⟩,hy⟩ := channel_exact f hf g hu B Q hb hr q hq (h1 _ hh) m hm
    exact ⟨⟨t,ht,hn,fun u eu => by rw [hf (eu.trans hh.symm),hg]⟩,hy⟩
  · rintro W ⟨hw,he,_⟩
    have hz : IsUnit (1+X*Q) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have hw' : IsUnit (W+B) := by
      rw [coeff_zero_eq_constantCoeff] at hw hb
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      rw [map_add,hw,hb,one_add_one_eq_two]
      exact ha
    have eq : W*W=B*B := hz.mul_right_inj.mp (he.trans hr.symm)
    apply sub_eq_zero.mp
    apply hw'.mul_right_inj.mp
    rw [mul_zero]
    linear_combination eq

#print axioms general_channel
end OrbTowers30.Formula



namespace OrbTowers30.Invariant
open ComplexFold Direct PowerSeries Jets Filter Finset
open scoped Topology

theorem slope {s : ℂ} {T D G : ℂ → ℂ} (h : Germ (1+s) (1+s) T D G)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0)
    (he : ∀ᶠ z in 𝓝 0, (1+z+T z)*deriv T z=(Complex.exp (2*(1+s)*z)-1)/(1+s)) :
    deriv D 0=s/3 := by
  obtain ⟨B,_,hb,_⟩ := clocks_exist
  let f := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) s
  have hh := map_formal f hb
  have hf : f (1+Polynomial.X)=1+s := by simp [f]
  have mt := map_tau f (foldedTau_spec (1+Polynomial.X : QP))
  rw [hf] at mt hh
  have tt := actual_tau _ h.cne T at0 ht he
  rw [tau_unique mt tt] at hh
  obtain ⟨V,_,_,hv,_⟩ := hh
  have v1 := (initial_coeffs _ _ tt hv).2.1
  obtain ⟨K,hk,b,hb',ee⟩ := hv
  have ef := FoldSeries.fold_exp (1+s) (fun n => iteratedDeriv n T 0) K b V tt.1 tt.2.1 hk hb' ee
  have ej := actual_fold_jet _ h.cne T D at0 ht h.ad (h.left.mono fun _ e => e.1)
  have ne : C (4*(1+s)) ≠ (0:ℂ⟦X⟧) := by
    intro hx
    have hx' := congrArg constantCoeff hx
    simp [h.cne] at hx'
  have eg := ef.symm.trans ej
  rw [mul_pow,mul_assoc] at eg
  have ev := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (mul_left_cancel₀ ne eg)
  have ev1 := congrArg (coeff 1) ev
  rw [Jets.scale h.ad,pow_two,Reversion.trunc_mul,map_add,coeff_one] at ev1
  norm_num [sum_range_succ,coeff_rescale,Jets.first,coeff_zero_eq_constantCoeff,Jets.zero,h.d0] at ev1
  linear_combination v1/12 - ev1/4

theorem residue {s : ℂ} {T D G : ℂ → ℂ} (h : Germ (1+s) (1+s) T D G)
    (at0 : AnalyticAt ℂ T 0) (ht : T 0=0)
    (he : ∀ᶠ z in 𝓝 0, (1+z+T z)*deriv T z=(Complex.exp (2*(1+s)*z)-1)/(1+s)) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0=s/(3*(1+s)) ∧
      ∀ᶠ t in 𝓝 0, t≠0 → B (invE (1+s) G t)=b (1+s) G t := by
  obtain ⟨_,B,_,_,_,_,ab,b0,he'⟩ := invariants h 1
  refine ⟨B,ab,?_,he'.mono fun t et ht => (et ht).2⟩
  rw [b0,slope h at0 ht he,div_div]
  <;> ring

#print axioms residue
end OrbTowers30.Invariant



namespace OrbTowers30.Reflection
open Complex Filter ComplexFold Jets
open scoped Topology ComplexConjugate
noncomputable section

lemma ct : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
  simpa using (Complex.continuous_conj.continuousAt (x:=(0:ℂ))).tendsto

lemma symmetry (d : ℂ) (hd : cos d=d) (real : conj d=d)
    (x T : ℂ → ℂ) (ax : AnalyticAt ℂ x 0) (xd : x 0=d)
    (he : ∀ᶠ z in 𝓝 0, x ((1+sin d)*z) = exp ((1+sin d)*z) * cos (x ((1+sin d)*z)) ∧
      (1+sin d)*T z=x ((1+sin d)*z)*tan (x ((1+sin d)*z))-sin d-(1+sin d)*z) :
    ∀ᶠ z in 𝓝 0, fold (1+sin d) T (conj z)=conj (fold (1+sin d) T z) := by
  obtain ⟨h0,ha⟩ := simple d hd
  have hc : cos d≠0 := by rwa [hd]
  have h1 : radiusMap d=1 := by rw [radiusMap,hd,div_self h0]
  obtain ⟨r,_,_,hl,_⟩ := inverse_at (reg_ratio d hc) h1 (regular d hd h0 ha)
  let a := 1+sin d
  have hs : conj (sin d)=sin d := by rw [← Complex.sin_conj,real]
  have ar : conj a=a := by unfold a; rw [map_add,map_one,hs]
  have tx : Tendsto (fun z => x (a*z)) (𝓝 0) (𝓝 d) := by
    have am : AnalyticAt ℂ (fun z => a*z) 0 := analyticAt_const.mul analyticAt_id
    have tm : Tendsto (fun z => a*z) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
    exact (show Tendsto x (𝓝 0) (𝓝 d) by simpa [xd] using ax.continuousAt.tendsto).comp tm
  have cp : Tendsto (fun z => conj (x (a*z))) (𝓝 0) (𝓝 d) :=
    (show Tendsto (conj : ℂ → ℂ) (𝓝 d) (𝓝 d) by
      simpa [real] using (Complex.continuous_conj.continuousAt (x:=d)).tendsto).comp tx
  have hh : ∀ᶠ z in 𝓝 d, r (radiusMap z)=z ∧ cos z ≠ 0 :=
    hl.and (Complex.continuous_cos.continuousAt.eventually_ne hc)
  filter_upwards [he,ct.eventually he,ct.eventually (tx.eventually hh),cp.eventually hh]
    with z e f u v
  change x (a*z) = exp (a*z)*cos (x (a*z)) ∧ a*T z=x (a*z)*tan (x (a*z))-sin d-a*z at e
  change x (a*conj z)=exp (a*conj z)*cos (x (a*conj z)) ∧
    a*T (conj z)=x (a*conj z)*tan (x (a*conj z))-sin d-a*conj z at f
  have ex := congrArg (conj : ℂ → ℂ) e.1
  rw [map_mul,← Complex.exp_conj,← Complex.cos_conj,map_mul,ar] at ex
  have ux : x (a*conj z) = conj (x (a*z)) := by
    have h : radiusMap (x (a*conj z)) = exp (a*conj z) := (div_eq_iff u.2).mpr f.1
    have j : radiusMap (conj (x (a*z))) = exp (a*conj z) := (div_eq_iff v.2).mpr ex
    exact u.1.symm.trans ((congrArg r (h.trans j.symm)).trans v.1)
  have eh := congrArg (conj : ℂ → ℂ) e.2
  simp only [map_mul,map_sub,ar,hs,← Complex.tan_conj,← ux] at eh
  have et : T (conj z)=conj (T z) := mul_left_cancel₀ ha (f.2.trans eh.symm)
  change fold a T (conj z)=conj (fold a T z)
  unfold fold
  rw [map_div₀,map_sub,map_one,← Complex.exp_conj,map_mul,map_neg,ar,et]

lemma branches {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G)
    (hf : ∀ᶠ z in 𝓝 0, fold a T (conj z)=conj (fold a T z)) :
    ∀ᶠ z in 𝓝 0, G (conj z)=conj (G z) := by
  have cp : ContinuousAt (fun z => D (conj z) + conj (D z)) 0 :=
    ((show ContinuousAt D (conj 0) by rw [map_zero]; exact h.ad.continuousAt).comp
      Complex.continuous_conj.continuousAt).add
      (Complex.continuous_conj.continuousAt.comp h.ad.continuousAt)
  have cn : D (conj 0)+conj (D 0)≠0 := by rw [map_zero,h.d0,map_one]; norm_num
  have ev : ∀ᶠ z in 𝓝 0, D (conj z)=conj (D z) := by
    filter_upwards [hf,h.left,ct.eventually h.left,cp.eventually_ne cn] with z e p q hn
    by_cases hz : z=0
    · rw [hz,map_zero,h.d0,map_one]
    rw [p.1,q.1,map_pow,map_mul,mul_pow,mul_pow] at e
    have eq := mul_left_cancel₀ (pow_ne_zero 2 ((map_ne_zero _).mpr hz)) e
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with a|a
    · exact a
    · exact False.elim (hn (by rw [a,neg_add_cancel]))
  have tg : Tendsto G (𝓝 0) (𝓝 0) := by simpa [h.g0] using h.ag.continuousAt.tendsto
  filter_upwards [h.right,tg.eventually ev,(ct.comp tg).eventually h.left] with z p u v
  have e := congrArg (conj : ℂ → ℂ) p.1
  rw [map_mul,← u] at e
  exact (congrArg G e.symm).trans v.2

theorem real_parameters {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G)
    (hc : conj c=c) (hf : ∀ᶠ z in 𝓝 0, fold a T (conj z)=conj (fold a T z)) :
    ∀ᶠ t in 𝓝 (0:ℂ), conj t=t → t≠0 →
      lambda c G (-t)=conj (lambda c G t) ∧
      conj (Invariant.b c G t)=Invariant.b c G t ∧
      ∃ r : ℝ, 0<r ∧ invE c G t=r := by
  have ac : conj (argumentScale c) = -argumentScale c := by
    unfold argumentScale
    rw [map_inv₀,map_mul,map_mul,map_ofNat,Complex.conj_I,hc,mul_neg,neg_mul,inv_neg]
  have am : AnalyticAt ℂ (fun t => 2*(argumentScale c*t)) 0 :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id)
  have tm : Tendsto (fun t => 2*(argumentScale c*t)) (𝓝 0) (𝓝 0) := by simpa using am.continuousAt.tendsto
  have tn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℂ))).tendsto
  obtain ⟨ar,r0,_⟩ := canonical h
  have rn : regularClock c D G 0≠0 := by rw [r0]; norm_num
  have el := log_coordinate c G h.ag h.g0
  have en := normalized c h.cne D G h.ag h.g0 (h.right.mono fun _ h => h.1)
  filter_upwards [el,tn.eventually el,en,ar.continuousAt.eventually_ne rn,
    tm.eventually (branches h hf)] with t p q e nr g rt ht
  have u : lambda c G (-t)=conj (lambda c G t) := by
    rw [p,q,map_mul,map_mul,map_ofNat,hc,← g,map_mul,map_mul,map_ofNat,ac,rt,neg_mul,mul_neg]
    <;> ring_nf
  let δ := (lambda c G t)⁻¹ - (lambda c G (-t))⁻¹
  have dn : δ≠0 := by
    intro hz
    have he : regularClock c D G t = -2*I*t*δ := e ht
    rw [he,hz,mul_zero] at nr
    exact nr rfl
  have cd : conj δ = -δ := by
    unfold δ
    rw [u,map_sub,map_inv₀,map_inv₀,starRingEnd_self_apply,neg_sub]
  refine ⟨u,?_,(normSq δ)⁻¹,inv_pos.mpr (Complex.normSq_pos.mpr dn),?_⟩
  · unfold Invariant.b
    rw [u,map_add,map_inv₀,map_inv₀,starRingEnd_self_apply,add_comm]
  · change -(δ⁻¹^2) = _
    rw [Complex.ofReal_inv,← Complex.mul_conj,cd,mul_neg,inv_neg,inv_pow,pow_two]

#print axioms symmetry
#print axioms branches
#print axioms real_parameters
end
end OrbTowers30.Reflection



namespace OrbTowers30.Invariant
open PowerSeries Filter Jets ComplexFold
open scoped Topology
noncomputable section

/-- Recover the coefficient series of the analytic E in Δ. -/
theorem recover_q {a c : ℂ} {T D G : ℂ → ℂ} (h : Germ a c T D G)
    (κ : ℂ) (hk : κ≠0) (B Q : ℂ⟦X⟧)
    (hc : (1+X*Q)*(B*B)=1)
    (he : ∀ m, c^(2*m)*coefficient c D G m = gamma B m) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E 0 ∧ E 0=0 ∧ deriv E 0=κ ∧
      (∀ᶠ t in 𝓝 0, t≠0 → E (t^2/κ)=invE c G t) ∧
      ∀ n : ℕ, coeff n Q=c^(2*(n+1))*coeff (n+2) (jet E)/κ^(n+2) := by
  obtain ⟨ar,r0,_,_,ee⟩ := canonical h
  have even (z : ℂ) : regularClock c D G (-z)=regularClock c D G z := by
    unfold regularClock clock
    rw [mul_neg,neg_neg,add_comm]
  obtain ⟨F,af,ef⟩ := descend _ ar even
  have f0 : F 0=2 := by simpa [r0] using ef 0
  have fs : jet (regularClock c D G)=(jet F).subst (X^2:ℂ⟦X⟧) := by
    rw [← show (fun x : ℂ => F (x^2))=regularClock c D G from funext ef]
    rw [Jets.compose af (show AnalyticAt ℂ (fun x : ℂ => x^2) 0 from analyticAt_id.pow 2)
      (by norm_num),Jets.square (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id),Jets.ident]
  have hF : rescale (c^2) (jet F)=2*B := by
    apply PowerSeries.ext
    intro m
    have hfact : ((2*m).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have e := he m
    unfold coefficient gamma at e
    rw [← Jets.clear (regularClock c D G) (2*m),mul_div_cancel_left₀ _ hfact,fs,
      coeff_subst_X_pow (by decide : 2 ≠ 0),ite_eq_left (dvd_mul_right 2 m),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),Algebra.algebraMap_self_apply] at e
    rw [coeff_rescale,two_mul B,map_add,← two_mul,← pow_mul]
    exact e
  let R := fun z => 2/F z
  have hn : F 0≠0 := by rw [f0]; norm_num
  have aR : AnalyticAt ℂ R 0 := analyticAt_const.div af hn
  have r1 : R 0=1 := by simp [R,f0]
  have fr : (fun z => F z*R z) =ᶠ[𝓝 0] (fun _ => 2) := by
    filter_upwards [af.continuousAt.eventually_ne hn] with z hz
    exact mul_div_cancel₀ _ hz
  have jr := congrArg (rescale (c^2)) (Jets.eq fr)
  rw [Jets.mul af aR,Jets.const,map_mul,hF,map_ofNat,map_ofNat,mul_assoc] at jr
  have n2 : (2:ℂ⟦X⟧)≠0 := by
    intro hz
    have hh := congrArg constantCoeff hz
    rw [map_ofNat,map_zero] at hh
    norm_num at hh
  have br := mul_left_cancel₀ n2 (jr.trans (mul_one 2).symm)
  have hr : rescale (c^2) (jet R^2)=1+X*Q := by
    rw [map_pow]
    calc
      _ = (1+X*Q) * (B*B) * (rescale (c^2) (jet R))^2 := by rw [hc,one_mul]
      _ = (1+X*Q) * (B*rescale (c^2) (jet R))^2 := by ring
      _ = _ := by rw [br,one_pow,mul_one]
  let U := fun z => z*R z^2
  let E := fun z => U (κ*z)
  have au : AnalyticAt ℂ U 0 := analyticAt_id.mul (aR.pow 2)
  have ae : AnalyticAt ℂ E 0 := (show AnalyticAt ℂ U (κ*0) by simpa using au).comp
    (show AnalyticAt ℂ (fun z => κ*z) 0 from analyticAt_const.mul analyticAt_id)
  have ju : jet U = X * jet R^2 := by
    unfold U
    rw [Jets.mul (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id)
      (show AnalyticAt ℂ (fun z => R z^2) 0 from aR.pow 2),Jets.ident,Jets.square aR]
  have je : jet E = rescale κ (X * jet R^2) := (Jets.scale au κ).trans (by rw [ju])
  refine ⟨E,ae,by simp [E,U],?_,?_,?_⟩
  · rw [← Jets.first,je,coeff_rescale,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,map_pow,
      Jets.zero,r1]; ring
  · filter_upwards [ee] with t et ht
    unfold E U R
    rw [mul_div_cancel₀ _ hk,ef,← mul_pow]
    exact (et ht).1
  · intro n
    have eq := congrArg (coeff (n+1)) hr
    rw [map_add,coeff_one,ite_eq_right (Nat.succ_ne_zero n),zero_add,coeff_succ_X_mul,coeff_rescale,
      ← pow_mul] at eq
    rw [je,coeff_rescale,coeff_succ_X_mul,← eq]
    field_simp

#print axioms recover_q
end
end OrbTowers30.Invariant



namespace OrbTowers30
open PowerSeries Direct Jets Filter
open scoped Topology
noncomputable section

theorem integral_floor (a : Polynomial ℤ) (n : ℕ) :
    (2 : Polynomial ℤ)^ell n ∣ foldedTau a n ∧
      (8 ≤ n → n ≠ 9 → (2 : Polynomial ℤ)^(ell n+1) ∣ foldedTau a n) := by
  obtain ⟨h0,h1,h⟩ := foldedTau_spec a
  refine ⟨fold_floor a _ h0 h1 h n,?_⟩
  intro hn hn'
  simpa only [bonus,ite_eq_left (And.intro hn hn')] using fold_residues a _ h0 h1 h n

theorem unique_reverse {R : Type} [CommRing R] [IsDomain R] [CharZero R] (D : R⟦X⟧) (d : constantCoeff D = 1) :
    ∃! G : R⟦X⟧, constantCoeff G=0 ∧ coeff 1 G=1 ∧ (X*D).subst G=X ∧ G.subst (X*D)=X := by
  have hd : constantCoeff (X*D)=0 := by simp
  have h1 : coeff 1 (X*D)=1 := by rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff,d]
  obtain ⟨G,hg⟩ := Inversion.inverse_unit _ hd h1
  refine ⟨G,hg,?_⟩
  rintro W ⟨w0,_,i,_⟩
  have hv := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hd)
    (HasSubst.of_constantCoeff_zero' w0) G
  rw [i,hg.2.2.2,subst_X (HasSubst.of_constantCoeff_zero' w0),X_subst] at hv
  exact hv

theorem ClockChange.laurent (E : ℂ → ℂ) (a : AnalyticAt ℂ E 0) (e : E 0=0)
    (κ : ℂ) (hκ : κ≠0) (de : deriv E 0=κ) (π : ℂ) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0=1 ∧
      (∀ᶠ t in 𝓝 0, E (t^2/κ) = (t / B (t^2))^2 ∧
        2*π/(t/B (t^2))-2*π/t = π/t*(2*B (t^2)-2)) ∧
      (∀ n : ℕ, 2*((n+1 : ℕ) : ℂ)*gamma (jet B) (n+1) =
        -∑ i ∈ Finset.range (n+1), ((n+1+i : ℕ) : ℂ) *
          (coeff (n+1-i-1+2) (jet E) / κ^(n+1-i-1+2)) * gamma (jet B) i) ∧
      π*gamma (jet B) 1 = -π*coeff 2 (jet E)/κ^2 ∧
      π*gamma (jet B) 2 = π/κ^3*(3*(coeff 2 (jet E))^2/(4*κ)-coeff 3 (jet E)) ∧
      π*gamma (jet B) 3 = π*(-8*κ^2*coeff 4 (jet E)+12*κ*coeff 2 (jet E)*coeff 3 (jet E)
        -5*(coeff 2 (jet E))^3)/(8*κ^6) := by
  obtain ⟨B,Q,ab,b0,he,_,hq,_,hr,h1,h2,h3⟩ := reparametrize E a e κ hκ de
  refine ⟨B,ab,b0,?_,?_,?_,?_,?_⟩
  · filter_upwards [he] with t ht
    refine ⟨ht,?_⟩
    rw [div_div_eq_mul_div]
    ring
  · intro n
    simpa only [hq] using hr n
  · rw [h1,hq]
    norm_num
    ring
  · rw [h2,hq,hq]
    norm_num
    field_simp
  · rw [h3,hq,hq,hq]
    norm_num
    field_simp
    ring

#print axioms integral_floor
#print axioms unique_reverse
#print axioms ClockChange.laurent
end
end OrbTowers30



namespace OrbTowers30.Invariant
open PowerSeries Filter Jets ComplexFold Direct
open scoped Topology
noncomputable section

theorem physical_q (d : ℂ) (hd : Complex.cos d=d) :
    let s := Complex.sin d
    let a := 1+s
    let κ := a/Complex.exp (-s)
    let f := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) s
    ∃ (B Q : QP⟦X⟧) (x T D G E : ℂ → ℂ), PolyClock B ∧
      coeff 0 B=1 ∧ (1+X*Q)*(B*B)=1 ∧ AnalyticAt ℂ x 0 ∧ x 0=d ∧
      AnalyticAt ℂ T 0 ∧ T 0=0 ∧
      (∀ᶠ z in 𝓝 0, x (a*z)=Complex.exp (a*z)*Complex.cos (x (a*z)) ∧
        a*T z=x (a*z)*Complex.tan (x (a*z))-s-a*z ∧
        (1+z+T z)*deriv T z=(Complex.exp (2*a*z)-1)/a) ∧
      Germ a a T D G ∧ AnalyticAt ℂ E 0 ∧ E 0=0 ∧ deriv E 0=κ ∧
      (∀ᶠ t in 𝓝 0, t≠0 → E (t^2/κ)=invE a G t) ∧
      (∀ n : ℕ, f (coeff n Q)=a^(2*(n+1))*coeff (n+2) (jet E)/κ^(n+2)) ∧
      (∀ m : ℕ, a^(2*m)*coefficient a D G m=f (gamma B m)) ∧
      ∀ n : ℕ, 2*((n+1 : ℕ):QP)*gamma B (n+1) =
        -∑ i ∈ Finset.range (n+1), ((n+1+i : ℕ):QP) * coeff (n+1-i-1) Q * gamma B i := by
  intro s a κ f
  obtain ⟨B,R,x,T,D,G,U,V,hb,_,ax,x0,at0,t0,hx,h,_,he⟩ := realized_111 d hd
  have hb' := hb
  obtain ⟨_,_,Q,_,_,_,b0,hq⟩ := hb'
  have hi (m : ℕ) : a^(2*m)*coefficient a D G m=f (gamma B m) := by
    by_cases hm : m=0
    · subst m
      simp [coefficient,gamma,b0]
      rw [map_ofNat]
      exact (canonical h).2.1
    · exact (he m (by omega)).1
  have hc : (1+X*PowerSeries.map f Q)*(PowerSeries.map f B*PowerSeries.map f B)=1 := by
    simpa using congrArg (PowerSeries.map f) hq
  have hi' (m : ℕ) : a^(2*m)*coefficient a D G m=gamma (PowerSeries.map f B) m := by
    rw [hi,gamma,gamma,coeff_map,map_mul,map_ofNat]
  have hk : κ≠0 := div_ne_zero h.cne (Complex.exp_ne_zero _)
  obtain ⟨E,ae,e0,de,et,eq⟩ := recover_q h κ hk _ _ hc hi'
  refine ⟨B,Q,x,T,D,G,E,hb,b0,hq,ax,x0,at0,t0,hx,h,ae,e0,de,et,?_,hi,gamma_recurrence B Q b0 hq⟩
  intro n
  rw [← eq,coeff_map]

#print axioms physical_q
end
end OrbTowers30.Invariant



namespace OrbTowers30.Parabolic
open PowerSeries Filter Jets Complex
open scoped Topology
noncomputable section

private lemma unique_limit (g : ℂ → ℂ) (ag : AnalyticAt ℂ g 0) (A : ℂ) (K : ℝ)
    (h : ∀ᶠ z in 𝓝[≠] 0, ‖g z-A‖ ≤ K*‖z‖) : g 0=A := by
  have lt : Tendsto (fun z => ‖g z-A‖) (𝓝[≠] 0) (𝓝 ‖g 0-A‖) :=
    (ag.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds |>.norm
  have rt : Tendsto (fun z : ℂ => K*‖z‖) (𝓝[≠] 0) (𝓝 (K*‖(0:ℂ)‖)) :=
    (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).norm.const_mul K
  have he := le_of_tendsto_of_tendsto lt rt h
  simpa [sub_eq_zero] using he

lemma factor (f : ℂ → ℂ) (af : AnalyticAt ℂ f 0) (h0 : f 0=0) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0=coeff 2 (jet f) ∧
      ∀ z, f z=deriv f 0*z+z^2*R z := by
  let g := dslope f 0
  have ag : AnalyticAt ℂ g 0 := af.dslope 0
  have eg : f = fun z => z*g z := by
    funext z
    simpa [g,smul_eq_mul,h0] using (sub_smul_dslope f 0 z).symm
  have jf : jet f = X*jet g := by
    conv_lhs => rw [eg]
    rw [Jets.mul (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id) ag,Jets.ident]
  refine ⟨dslope g 0,ag.dslope 0,?_,?_⟩
  · rw [dslope_same,jf,coeff_succ_X_mul,Jets.first]
  · intro z
    have he : z * dslope g 0 z = g z-deriv f 0 := by
      simpa [g,smul_eq_mul,dslope_same] using sub_smul_dslope g 0 z
    conv_lhs => rw [eg]
    linear_combination -z*he

/-- The two coordinate slices suffice for uniqueness of the two coefficients. -/
theorem mixed (d : ℂ) (hd : cos d=d) (A B : ℂ) (K : ℝ) :
    let s := sin d
    let y := exp (-s)
    let L := I*y
    let P := exp (s+d*I)
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0),
      ‖scalar (I*(y+p.1)) (P+p.2)-(P+p.2)-(A*p.1+B*p.2^2)‖ ≤
      K*(‖p.2‖^3+‖p.1*p.2‖+‖p.1‖^2)) →
    A=deriv (fun Δ => scalar (I*(y+Δ)) P-P) 0 ∧ B=coeff 2 (jet (germ L P)) ∧ A*B=(1+s)/y := by
  intro s y L P ho
  obtain ⟨h0,h1,_,_,hp,_⟩ := parabolic d hd
  let f := germ L P
  let q := fun Δ => scalar (I*(y+Δ)) P-P
  have af : AnalyticAt ℂ f 0 := by
    unfold f germ scalar
    exact (analyticAt_const.mul (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).cexp').cexp'.sub analyticAt_const
  have aq : AnalyticAt ℂ q 0 := by
    unfold q scalar
    have l : AnalyticAt ℂ (fun z => I*(y+z)) 0 := analyticAt_const.mul (analyticAt_const.add analyticAt_id)
    exact (l.mul (l.neg.mul analyticAt_const).cexp').cexp'.sub analyticAt_const
  have q0 : q 0=0 := by simpa [q,f,germ,L,P,y,s] using h0
  have tm : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have tc : Tendsto (fun _ : ℂ => (0:ℂ)) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds
  have ha : deriv q 0=A := by
    rw [← dslope_same]
    apply unique_limit _ (aq.dslope 0) A K
    filter_upwards [(tm.prodMk_nhds tc).eventually ho,self_mem_nhdsWithin] with z he hz
    have hn : z≠0 := hz
    have hq : ‖q z-A*z‖ ≤ K*‖z‖^2 := by simpa [q] using he
    have e : z*dslope q 0 z=q z := by simpa [smul_eq_mul,q0] using sub_smul_dslope q 0 z
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
    rw [← norm_mul,mul_sub,e,mul_comm z A]
    exact hq.trans_eq (by ring)
  obtain ⟨R,ar,r0,er⟩ := factor f af h0
  have hb : coeff 2 (jet f)=B := by
    rw [← r0]
    apply unique_limit _ ar B K
    filter_upwards [(tc.prodMk_nhds tm).eventually ho,self_mem_nhdsWithin] with z he hz
    have hn : z≠0 := hz
    have hq : ‖f z-z-B*z^2‖ ≤ K*‖z‖^3 := by
      rw [show f z-z=scalar (I*y) (P+z)-(P+z) by unfold f germ L; ring]
      simpa using he
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (pow_ne_zero 2 hn))
    have ez : z^2*(R z-B)=f z-z-B*z^2 := by
      have ed : deriv f 0=1 := h1
      rw [er,ed]
      ring
    rw [← norm_mul,ez,norm_pow]
    exact hq.trans_eq (by ring)
  exact ⟨ha.symm,hb.symm,by rw [← ha,← hb]; exact hp⟩

#print axioms factor
#print axioms mixed
end
end OrbTowers30.Parabolic



namespace OrbTowers30.Formula
open PowerSeries Direct Inversion Realization
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]

theorem paired (V G D : A⟦X⟧) (hu : OddUnits A) (hw : Reversion.Weighted V)
    (hv : constantCoeff V=0) (hd : D^2=1+V) (d0 : constantCoeff D=1)
    (hg : constantCoeff G=0) (hg1 : coeff 1 G=1) (hi : (X*D).subst G=X) :
    ∃ S P : A⟦X⟧, pairSum G=X*(4*rescale 2 S) ∧
      pairProd G+X=X*(X*(4*rescale 2 P)) := by
  obtain ⟨Z,dz⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff D) by rw [d0]; exact isUnit_one)).exists_right_inv
  obtain ⟨hs,p0,p1,hp⟩ := weighted_inverse V G D Z hu hw hv hd ((mul_comm _ _).trans dz) hg hg1 hi
  choose s es using hs
  choose p ep using (fun n : ℕ => hp (n+2) (by omega))
  refine ⟨PowerSeries.mk (fun n => s (n+1)),PowerSeries.mk p,?_,?_⟩
  · apply PowerSeries.ext
    rintro (_|n)
    · rw [pairCoeff,show 2*0=0 by decide,coeff_zero_eq_constantCoeff,hg,mul_zero,
        map_mul,constantCoeff_X,zero_mul]
    · rw [es,coeff_succ_X_mul,show (4:A⟦X⟧)=C 4 by rw [map_ofNat],coeff_C_mul,coeff_rescale,
        coeff_mk,pow_succ,pow_succ]
      ring
  · apply PowerSeries.ext
    intro k
    rcases k with (_|(_|n))
    · rw [map_add,p0,zero_add,coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul]
    · rw [map_add,p1,coeff_one_X,neg_add_cancel,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,
        map_mul,constantCoeff_X,zero_mul]
    · rw [map_add,ep n,coeff_X,ite_eq_right (by omega),add_zero,coeff_succ_X_mul,
        coeff_succ_X_mul,show (4:A⟦X⟧)=C 4 by rw [map_ofNat],coeff_C_mul,coeff_rescale,coeff_mk,
        pow_succ,pow_succ]
      ring

#print axioms paired
end OrbTowers30.Formula



namespace OrbTowers30.Formula
open PowerSeries Direct

theorem local_fold_weight (a : LocalPoly) :
    let x := ι a
    let τ := foldedTau x
    ∃ φ : QP⟦X⟧, 1 - (exp QP).subst (FoldSeries.scaled x τ) =
      C (4*x) * X^2 * φ ∧ coeff 0 φ=1 ∧
      ∀ k : ℕ, 1 ≤ k → ∃ y, OddIntegral y ∧ coeff k φ=2^(Reversion.wt k+1)*y := by
  intro x τ
  have h := foldedTau_spec a
  obtain ⟨V,hv,v0,hw⟩ := construct_fold local_units a _ h
  have ht := map_tau ι h
  have hd := map_direct ι hv
  rw [tau_unique ht (foldedTau_spec _)] at hd
  obtain ⟨K,hk,b,hb,he⟩ := hd
  have hτ : Tau x τ := foldedTau_spec x
  refine ⟨1+PowerSeries.map ι V, FoldSeries.fold_exp x τ K b _ hτ.1 hτ.2.1 hk hb he,?_,?_⟩
  · rw [map_add,coeff_map,v0,map_zero,add_zero,coeff_one,ite_eq_left rfl]
  · intro k hk'
    obtain ⟨y,hy⟩ := hw k
    refine ⟨ι y,reduce_local y,?_⟩
    rw [map_add,coeff_one,ite_eq_right (by omega : k≠0),zero_add,coeff_map,hy,map_mul,map_pow,map_ofNat]

theorem actual_integer_tau (a : ZP) :
    let τ := foldedTau (incl a)
    let T := FoldSeries.egf τ
    C (incl a) * ((1+X+T) * derivative T) = rescale (2*incl a) (exp QP) - 1 ∧
    coeff 0 T=0 ∧ coeff 1 T=0 ∧ coeff 2 T=1 ∧
    ∀ n : ℕ, (n.factorial : QP)*coeff n T=incl (foldedTau a n) := by
  intro τ T
  have h : Tau (incl a) τ := foldedTau_spec _
  have hc : ∀ n, (n.factorial : QP)*coeff n T = τ n := FoldSeries.egf_clear τ
  refine ⟨Realization.formal_ode _ _ h,?_,?_,?_,?_⟩
  · simpa [h.1] using hc 0
  · simpa [h.2.1] using hc 1
  · have e := hc 2
    rw [seed2 _ _ h.2.1 h.2.2] at e
    norm_num [Nat.factorial] at e
    exact e
  · intro n
    rw [hc]
    exact (congrFun (tau_unique (map_tau incl (foldedTau_spec a)) h) n).symm

#print axioms local_fold_weight
#print axioms actual_integer_tau
end OrbTowers30.Formula



namespace OrbTowers30.Formula
open PowerSeries Finset Direct

theorem ode_unique {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (a : A) (ha : a ≠ 0) (T U : A⟦X⟧) (t0 : coeff 0 T=0) (u0 : coeff 0 U=0)
    (h : C a * ((1+X+T)*derivative T)=C a * ((1+X+U)*derivative U)) :
    T=U := by
  have ne : C a ≠ (0:A⟦X⟧) := by
    intro hz
    have e := congrArg constantCoeff hz
    simp [ha] at e
  have he := mul_left_cancel₀ ne h
  apply PowerSeries.ext
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain _|n := k
    · exact t0.trans u0.symm
    have e := congrArg (coeff n) he
    rw [Reversion.trunc_mul,Reversion.trunc_mul,sum_range_succ' _ n,sum_range_succ' _ n] at e
    have same :
        (∑ i ∈ range n, coeff (i+1) (1+X+T)*coeff (n-(i+1)) (derivative T)) =
         ∑ i ∈ range n, coeff (i+1) (1+X+U)*coeff (n-(i+1)) (derivative U) := by
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      simp only [map_add,coeff_derivative]
      rw [ih (i+1) (by omega),ih (n-(i+1)+1) (by omega)]
    rw [same] at e
    have hh := add_left_cancel e
    have hT : coeff 0 (1+X+T)=1 := by rw [map_add,t0,add_zero,map_add,coeff_X,coeff_one]; norm_num
    have hU : coeff 0 (1+X+U)=1 := by rw [map_add,u0,add_zero,map_add,coeff_X,coeff_one]; norm_num
    rw [hT,hU,one_mul,one_mul,Nat.sub_zero,coeff_derivative,coeff_derivative] at hh
    exact mul_right_cancel₀ (show (n:A)+1≠0 by exact_mod_cast Nat.succ_ne_zero n) hh

#print axioms ode_unique
end OrbTowers30.Formula


