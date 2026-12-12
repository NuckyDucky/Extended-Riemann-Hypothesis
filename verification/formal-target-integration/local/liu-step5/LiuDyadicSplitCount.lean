import LiuSplitComparison
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic

/-! The normalized residue-class coefficient and the two four-cut estimates
are adapted from Liu and collaborators' SplitPrimes and DyadicCount, PR 12 at
254a97f8bcce66a678bc1a3c28b86c629b8415e9, under Apache-2.0. -/

namespace FieldTarget.LiuStepFive
open Complex Real NumberField Finset ArithmeticFunction
open scoped NumberField BigOperators Real Classical ArithmeticFunction.vonMangoldt
noncomputable section

/-- The normalized ideal von Mangoldt sum on the residue class `1 mod q`:
`a_K(q, n) = (1 / [K : ℚ]) * ∑_{N I = n} Λ_K(I)` if `n ≡ 1 (mod q)`, else `0`. -/
def splitResidueClass (K : Type) [Field K] [NumberField K] (q : ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod q) = 1 then
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), New.Tower.idealVonMangoldt K I) /
      (Module.finrank ℚ K : ℝ)
  else 0

lemma splitResidueClass_nonneg (K : Type) [Field K] [NumberField K] (q n : ℕ) :
    0 ≤ splitResidueClass K q n := by
  unfold splitResidueClass
  split_ifs
  · exact div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
      New.Tower.idealVonMangoldt_nonneg K _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Monotonicity discrete difference: for nonnegative `a = splitResidueClass K Q`,
`∑_{Y < n ≤ 2Y} a(n) ≥ 4 * ((R₁(2Y) - R₁(7Y/4)) - (R₁(5Y/4) - R₁(Y)))`. -/
lemma rieszSum_splitResidueClass_dyadic_lower {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {Y : ℝ} (hY : 0 < Y) :
    4 * ((TauCeti.rieszSum (fun n ↦ (splitResidueClass K Q n : ℂ)) (2 * Y)).re -
        (TauCeti.rieszSum (fun n ↦ (splitResidueClass K Q n : ℂ)) (7 / 4 * Y)).re -
        ((TauCeti.rieszSum (fun n ↦ (splitResidueClass K Q n : ℂ)) (5 / 4 * Y)).re -
        (TauCeti.rieszSum (fun n ↦ (splitResidueClass K Q n : ℂ)) Y).re)) ≤
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, splitResidueClass K Q n := by
  let aC : ℕ → ℂ := fun n ↦ (splitResidueClass K Q n : ℂ)
  let N := ⌊2 * Y⌋₊
  have hf1 : ⌊2 * Y⌋₊ ≤ N := le_rfl
  have hf2 : ⌊7 / 4 * Y⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have hf3 : ⌊5 / 4 * Y⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have hf4 : ⌊Y⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have hsum_re (y : ℝ) (hy : ⌊y⌋₊ ≤ N) :
      (TauCeti.rieszSum aC y).re =
        ∑ n ∈ Finset.Icc 1 N, splitResidueClass K Q n * max (y / n - 1) 0 := by
    rw [TauCeti.rieszSum_eq_sum_max_of_floor_le aC hy, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [aC, Complex.ofReal_re]
  rw [hsum_re _ hf1, hsum_re _ hf2, hsum_re _ hf3, hsum_re _ hf4]
  have hcomb :
      (∑ n ∈ Finset.Icc 1 N, splitResidueClass K Q n * max (2 * Y / n - 1) 0 -
        ∑ n ∈ Finset.Icc 1 N, splitResidueClass K Q n * max (7 / 4 * Y / n - 1) 0) -
      (∑ n ∈ Finset.Icc 1 N, splitResidueClass K Q n * max (5 / 4 * Y / n - 1) 0 -
        ∑ n ∈ Finset.Icc 1 N, splitResidueClass K Q n * max (Y / n - 1) 0) =
      ∑ n ∈ Finset.Icc 1 N, splitResidueClass K Q n *
        ((max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
          (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [hcomb]
  have hsplit : Finset.Ioc ⌊Y⌋₊ N ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    exact ⟨by omega, hn.2⟩
  have hterm_le (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      splitResidueClass K Q n *
          ((max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
            (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0)) ≤
        if n ∈ Finset.Ioc ⌊Y⌋₊ N then (1 / 4 : ℝ) * splitResidueClass K Q n else 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have ha_nn : 0 ≤ splitResidueClass K Q n := splitResidueClass_nonneg K Q n
    by_cases hmem : n ∈ Finset.Ioc ⌊Y⌋₊ N
    · simp only [hmem, ↓reduceIte]
      have hmem1 : ⌊Y⌋₊ < n := (Finset.mem_Ioc.mp hmem).1
      have hYn : (Y : ℝ) < n := (Nat.floor_lt' (by omega)).mp hmem1
      have h_yn1 : max (Y / n - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr ((div_le_one hn_pos).mpr hYn.le))
      have h_diff27 : max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0 ≤ Y / (4 * n) := by
        by_cases h2 : 0 ≤ 2 * Y / n - 1
        · rw [max_eq_left h2]
          have hle := le_max_left (7 / 4 * Y / n - 1) 0
          calc 2 * Y / n - 1 - max (7 / 4 * Y / n - 1) 0
              ≤ 2 * Y / n - 1 - (7 / 4 * Y / n - 1) := by linarith
            _ = Y / (4 * n) := by field_simp; ring
        · push Not at h2
          rw [max_eq_right h2.le]
          have hpos : 0 ≤ max (7 / 4 * Y / n - 1) 0 := le_max_right _ _
          have hY4 : 0 ≤ Y / (4 * n) := by positivity
          linarith
      have h_w : (max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
          (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0) ≤ 1 / 4 := by
        rw [h_yn1, sub_zero]
        have h5 : 0 ≤ max (5 / 4 * Y / n - 1) 0 := le_max_right _ _
        have hYn_le : Y / (4 * n) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      calc splitResidueClass K Q n * _ ≤ splitResidueClass K Q n * (1 / 4) :=
            mul_le_mul_of_nonneg_left h_w ha_nn
        _ = (1 / 4) * splitResidueClass K Q n := by ring
    · simp only [hmem, ↓reduceIte]
      have hn_le : n ≤ ⌊Y⌋₊ := by
        have hn_N := (Finset.mem_Icc.mp hn).2
        simp only [Finset.mem_Ioc, not_and] at hmem
        exact le_of_not_gt fun hgt ↦ absurd hn_N (hmem hgt)
      have hn_le_Y : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp hn_le
      have h1 : 1 ≤ Y / n := (one_le_div hn_pos).mpr hn_le_Y
      have h2 : 1 ≤ 2 * Y / n := by linarith [show 2 * Y / n = 2 * (Y / n) by ring]
      have h7 : 1 ≤ 7 / 4 * Y / n := by linarith [show 7 / 4 * Y / n = 7 / 4 * (Y / n) by ring]
      have h5 : 1 ≤ 5 / 4 * Y / n := by linarith [show 5 / 4 * Y / n = 5 / 4 * (Y / n) by ring]
      rw [max_eq_left (sub_nonneg.mpr h2), max_eq_left (sub_nonneg.mpr h7),
        max_eq_left (sub_nonneg.mpr h5), max_eq_left (sub_nonneg.mpr h1)]
      have heq0 : (2 * Y / n - 1 - (7 / 4 * Y / n - 1)) - (5 / 4 * Y / n - 1 - (Y / n - 1)) = 0 := by
        field_simp; ring
      rw [heq0, mul_zero]
  have hsum_le :
      ∑ n ∈ Finset.Icc 1 N, splitResidueClass K Q n *
          ((max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
            (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0)) ≤
        (1 / 4 : ℝ) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, splitResidueClass K Q n := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (if n ∈ Finset.Ioc ⌊Y⌋₊ N then (1 / 4 : ℝ) * splitResidueClass K Q n else 0) :=
          Finset.sum_le_sum hterm_le
      _ = ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, (1 / 4 : ℝ) * splitResidueClass K Q n := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsplit]
      _ = (1 / 4 : ℝ) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, splitResidueClass K Q n := by
          rw [Finset.mul_sum]
  linarith

/-- Numerical lower bound for the dyadic logarithmic difference:
`1 / 4 ≤ 4 * (2 * log 2 - (7/4) * log(7/4) - (5/4) * log(5/4)) = log(2^32 / (7^7 * 5^5))`. -/
lemma log_dyadic_diff_ge :
    (1 / 4 : ℝ) ≤ 4 * (2 * Real.log 2 - 7 / 4 * Real.log (7 / 4) - 5 / 4 * Real.log (5 / 4)) := by
  have hlog74 : Real.log (7 / 4) = Real.log 7 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog54 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hid : 4 * (2 * Real.log 2 - 7 / 4 * Real.log (7 / 4) - 5 / 4 * Real.log (5 / 4)) =
      Real.log ((2 : ℝ) ^ 32 / ((7 : ℝ) ^ 7 * (5 : ℝ) ^ 5)) := by
    rw [hlog74, hlog54, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num; ring
  rw [hid]
  have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ 32 / ((7 : ℝ) ^ 7 * (5 : ℝ) ^ 5) := by norm_num
  calc (1 / 4 : ℝ) = 1 - (4 / 3 : ℝ)⁻¹ := by norm_num
    _ ≤ Real.log (4 / 3) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ Real.log ((2 : ℝ) ^ 32 / ((7 : ℝ) ^ 7 * (5 : ℝ) ^ 5)) :=
        Real.log_le_log (by norm_num) h43

variable (K : Type) [Field K] [NumberField K]

theorem splitResidueClass_eq_native (q n : ℕ) :
    splitResidueClass K q n = if (n : ZMod q) = 1 then numberFieldMangoldt K n / Module.finrank ℚ K else 0 := by
  simp only [splitResidueClass, ideal_norm_sum_eq_native_all]

theorem splitResidueClass_prime [IsGalois ℚ K] (q p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr K) :
    splitResidueClass K q p =
      if rationalPrimeSplitsCompletely K p ∧ p ≡ 1 [MOD q] then Real.log p else 0 := by
  have h := numberFieldMangoldt_primePower K hp (k := 1) Nat.zero_lt_one
  rw [pow_one, residueDegreeMass_one_eq_splitDegree K hp hd] at h
  have hc : ((p : ZMod q) = 1) ↔ p ≡ 1 [MOD q] := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 q)
  have hdeg : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [splitResidueClass_eq_native, h]
  by_cases hs : rationalPrimeSplitsCompletely K p <;> by_cases hm : p ≡ 1 [MOD q] <;> simp [hc, hs, hm, hdeg]

theorem splitResidueClass_le_vonMangoldt (q n : ℕ) : splitResidueClass K q n ≤ ArithmeticFunction.vonMangoldt n := by
  rw [splitResidueClass_eq_native]
  split
  · apply (div_le_iff₀ (show (0 : ℝ) < Module.finrank ℚ K by exact_mod_cast Module.finrank_pos)).mpr
    simpa only [mul_comm] using (numberFieldMangoldt_rational_majorant K n).2
  · exact ArithmeticFunction.vonMangoldt_nonneg

def dyadicSplitPrimes (q : ℕ) (Y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter fun p ↦ p.Prime ∧ rationalPrimeSplitsCompletely K p ∧ p ≡ 1 [MOD q]

def nonprimeMass (q : ℕ) (Y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2*Y⌋₊, if n.Prime then 0 else splitResidueClass K q n

def splitReading (q : ℕ) (x : ℝ) : ℝ :=
  (TauCeti.rieszSum (fun n ↦ (splitResidueClass K q n : ℂ)) x).re

theorem split_mass_eq_prime_log_mass_add_tail [IsGalois ℚ K] (q : ℕ) {Y : ℝ}
    (hdisc : ((discr K).natAbs + 1 : ℝ) ≤ Y) :
    ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2*Y⌋₊, splitResidueClass K q n =
      (∑ p ∈ dyadicSplitPrimes K q Y, Real.log p) + nonprimeMass K q Y := by
  classical
  rw [dyadicSplitPrimes, sum_filter, nonprimeMass, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hpr : p.Prime
  · have hy : Y < p := (Nat.floor_lt' hpr.ne_zero).mp (mem_Ioc.mp hp).1
    have hd : ¬ (p : ℤ) ∣ discr K := by
      intro h
      have : p ≤ (discr K).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) (Int.natCast_dvd.mp h)
      have hh : ((discr K).natAbs : ℝ) < p := by linarith
      exact (not_le_of_gt (show (discr K).natAbs < p by exact_mod_cast hh)) this
    simp only [hpr, ite_true, add_zero, true_and, splitResidueClass_prime K q p hpr hd]
  · simp [hpr]

theorem four_readings_le_dyadic_split_count [IsGalois ℚ K] (q : ℕ) [NeZero q] {Y : ℝ}
    (hY : 2 ≤ Y) (hdisc : ((discr K).natAbs + 1 : ℝ) ≤ Y) :
    4 * ((splitReading K q (2*Y) - splitReading K q (7/4*Y)) -
         (splitReading K q (5/4*Y) - splitReading K q Y)) - nonprimeMass K q Y ≤
      ((dyadicSplitPrimes K q Y).card : ℝ) * (2 * Real.log Y) := by
  have hy : 0 < Y := by linarith
  have h := rieszSum_splitResidueClass_dyadic_lower (K := K) q hy
  rw [split_mass_eq_prime_log_mass_add_tail K q hdisc] at h
  apply (sub_le_iff_le_add.mpr h).trans
  calc (∑ p ∈ dyadicSplitPrimes K q Y, Real.log p) ≤ ∑ _p ∈ dyadicSplitPrimes K q Y, 2 * Real.log Y := by
         refine sum_le_sum fun p hp ↦ ?_
         obtain ⟨hcell,hp',_⟩ := mem_filter.mp hp
         have hp_le : (p : ℝ) ≤ 2*Y := (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hcell).2
         have hlog := Real.log_le_log (Nat.cast_pos.mpr hp'.pos) hp_le
         rw [Real.log_mul (by norm_num) hy.ne'] at hlog
         linarith [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hY]
       _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Four times the difference between two increments over intervals of length Y/4. -/
def fourCut (f : ℝ → ℝ) (Y : ℝ) : ℝ :=
  4 * ((f (2*Y) - f (7/4*Y)) - (f (5/4*Y) - f Y))

/-- Every affine contribution cancels, including the holomorphic linear term from Perron. -/
theorem fourCut_add_affine (f : ℝ → ℝ) (H J Y : ℝ) :
    fourCut (fun x ↦ f x + H*x + J) Y = fourCut f Y := by
  unfold fourCut
  ring

/-- Four separate complex Perron bounds imply the four real readings used for counting. -/
theorem real_readings_of_complex_perron (q : ℕ) {Y κ E : ℝ} (H : ℂ)
    (h : ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
      ‖TauCeti.rieszSum (fun n ↦ (splitResidueClass K q n : ℂ)) x -
        ((κ:ℂ)*(x:ℂ)*((Real.log x:ℂ)-1) + H*(x:ℂ))‖ ≤ E*x) :
    ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
      |splitReading K q x - (κ*x*(Real.log x-1)+H.re*x)| ≤ E*x := by
  intro x hx
  have bound := (Complex.abs_re_le_norm _).trans (h x hx)
  simpa [splitReading, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im] using bound

/-- The current four-point analytic hypothesis supplies the one-sided combined error. -/
theorem fourCut_error_of_readings (q : ℕ) {Y κ H E : ℝ} (hY : 0 ≤ Y) (he : 24*E ≤ κ/8)
    (h : ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
      |splitReading K q x - (κ*x*(Real.log x-1)+H*x)| ≤ E*x) :
    -(κ*Y/8) ≤ fourCut (fun x ↦ splitReading K q x - κ*x*(Real.log x-1)) Y := by
  have h2 := (abs_le.mp (h (2*Y) (by simp))).1
  have h7 := (abs_le.mp (h (7/4*Y) (by simp))).2
  have h5 := (abs_le.mp (h (5/4*Y) (by simp))).2
  have h1 := (abs_le.mp (h Y (by simp))).1
  unfold fourCut
  linarith only [h2,h7,h5,h1,mul_le_mul_of_nonneg_right he hY]

/-- The count needs only a one-sided bound on the combined four-cut error. -/
theorem dyadic_split_count_of_combined_error [IsGalois ℚ K] (q : ℕ) [NeZero q]
    {Y κ : ℝ} (hY : 2 ≤ Y) (hd : ((discr K).natAbs + 1 : ℝ) ≤ Y) (hk : 0 ≤ κ)
    (hc : -(κ*Y/8) ≤ fourCut (fun x ↦ splitReading K q x - κ*x*(Real.log x-1)) Y)
    (htail : nonprimeMass K q Y ≤ κ*Y/16) :
    κ/32 * (Y/Real.log Y) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) := by
  have hy : 0 < Y := by linarith
  have hmain : fourCut (fun x ↦ κ*x*(Real.log x-1)) Y =
      (4*(2*Real.log 2-7/4*Real.log (7/4)-5/4*Real.log (5/4)))*(κ*Y) := by
    dsimp only [fourCut]
    rw [Real.log_mul (by norm_num) hy.ne', Real.log_mul (by norm_num) hy.ne',
      Real.log_mul (by norm_num) hy.ne']
    ring
  have lower := mul_le_mul_of_nonneg_right log_dyadic_diff_ge (mul_nonneg hk hy.le)
  have hcount := four_readings_le_dyadic_split_count K q hY hd
  have hl : 0 < Real.log Y := Real.log_pos (by linarith)
  rw [show κ/32 * (Y / Real.log Y) = (κ*Y/32) / Real.log Y by ring, div_le_iff₀ hl]
  unfold fourCut at hmain hc
  linarith only [hcount,hmain,lower,hc,htail]
theorem dyadic_split_count_of_four_readings [IsGalois ℚ K] (q : ℕ) [NeZero q] {Y κ H E : ℝ}
    (hY : 2 ≤ Y) (hdisc : ((discr K).natAbs + 1 : ℝ) ≤ Y)
    (hk : 0 ≤ κ) (hE : 24 * E ≤ κ/8)
    (hread : ∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
      |splitReading K q x - (κ * x * (Real.log x - 1) + H*x)| ≤ E*x)
    (htail : nonprimeMass K q Y ≤ κ*Y/16) :
    κ / 32 * (Y / Real.log Y) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) := by
  exact dyadic_split_count_of_combined_error K q hY hdisc hk
    (fourCut_error_of_readings K q (by linarith) hE hread) htail

/-- A field- and modulus-independent cost for removing all higher prime powers. -/
def higherPowerConstant : ℝ :=
  ∑' n : ℕ, ‖(if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ (3/4 : ℝ)‖

theorem nonprimeMass_le_three_quarters (q : ℕ) {Y : ℝ} (hY_pos : 0 < Y) :
    nonprimeMass K q Y ≤ higherPowerConstant * (2*Y)^(3/4 : ℝ) := by
  let b (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hC_np : HasSum (fun n : ℕ ↦ ‖b n / (n : ℝ) ^ (3/4 : ℝ)‖) higherPowerConstant :=
    (ArithmeticFunction.vonMangoldt.summable_nonprime_div_rpow (by norm_num : (1/2:ℝ) < 3/4)).norm.hasSum
  unfold nonprimeMass
  have hpt : ∀ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      (if n.Prime then 0 else splitResidueClass K q n) ≤
        ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖ * (2 * Y) ^ (3 / 4 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by
      have hn1 : ⌊Y⌋₊ < n := (Finset.mem_Ioc.mp hn).1
      have hYn : Y < n := (Nat.floor_lt' (by omega)).mp hn1
      linarith only [hY_pos, hYn]
    have hn_le : (n : ℝ) ≤ 2 * Y :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2
    by_cases hpr : n.Prime
    · simp only [hpr, ↓reduceIte]; positivity
    · simp only [hpr, ↓reduceIte, b, Real.norm_eq_abs, abs_div]
      have h_le_Λ : splitResidueClass K q n ≤ vonMangoldt n :=
        splitResidueClass_le_vonMangoldt K q n
      have hnr : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * Y) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hn_pos.le hn_le (by norm_num)
      calc splitResidueClass K q n ≤ vonMangoldt n := h_le_Λ
        _ = (vonMangoldt n / (n : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) := by
            have : (n : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            field_simp [this]
        _ = (|vonMangoldt n| / |(n : ℝ) ^ (3 / 4 : ℝ)|) * (n : ℝ) ^ (3 / 4 : ℝ) := by
            rw [abs_of_nonneg vonMangoldt_nonneg,
              abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
        _ ≤ (|vonMangoldt n| / |(n : ℝ) ^ (3 / 4 : ℝ)|) * (2 * Y) ^ (3 / 4 : ℝ) := by gcongr
  calc ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          (if n.Prime then 0 else splitResidueClass K q n)
      ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖ * (2 * Y) ^ (3 / 4 : ℝ) := Finset.sum_le_sum hpt
    _ = (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖) *
          (2 * Y) ^ (3 / 4 : ℝ) := by rw [Finset.sum_mul]
    _ ≤ (∑' n : ℕ, ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖) * (2 * Y) ^ (3 / 4 : ℝ) := by
        gcongr
        exact hC_np.summable.sum_le_tsum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) fun _ _ ↦ norm_nonneg _
    _ = higherPowerConstant * (2 * Y) ^ (3 / 4 : ℝ) := by rw [hC_np.tsum_eq]


/-- For any fixed positive main coefficient the higher prime powers eventually use at most
one sixteenth of its dyadic mass, uniformly in the modulus. -/
theorem eventually_nonprimeMass_le {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ q : ℕ, nonprimeMass K q Y ≤ κ*Y/16 := by
  have limit := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ),
    limit.eventually_ge_atTop (16*higherPowerConstant*(2:ℝ)^(3/4:ℝ)/κ)] with Y hY hl
  intro q
  have hy : 0 < Y := by linarith
  have hbound := (div_le_iff₀ hk).mp hl
  have hpow : Y^(1/4:ℝ)*Y^(3/4:ℝ) = Y := by rw [← Real.rpow_add hy]; norm_num
  calc nonprimeMass K q Y ≤ higherPowerConstant*(2*Y)^(3/4:ℝ) := nonprimeMass_le_three_quarters K q hy
    _ ≤ κ/16*(Y^(1/4:ℝ)*Y^(3/4:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hy.le]
      nlinarith only [mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hy.le (3/4:ℝ))]
    _ = κ*Y/16 := by rw [hpow]; ring

/-- Above a field-dependent cutoff, the four real readings are the only analytic input
to this split count for fixed κ. H may depend on the field, modulus and window. -/
theorem eventually_split_count_of_four_readings [IsGalois ℚ K] {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ (q : ℕ) [NeZero q] (H E : ℝ), 24 * E ≤ κ/8 →
      (∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
        |splitReading K q x - (κ*x*(Real.log x-1)+H*x)| ≤ E*x) →
      κ/32 * (Y/Real.log Y) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ),
    Filter.eventually_ge_atTop (((discr K).natAbs : ℝ)+1), eventually_nonprimeMass_le K hk] with Y hY hd ht
  intro q _ H E he hread
  exact dyadic_split_count_of_four_readings K q hY hd hk.le he hread (ht q)

open Filter in
private lemma eventually_nonprime_rpow_le (K : Type) [Field K] [NumberField K]
    (d_K : ℕ) (C_np A_pos : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      100 ≤ Y ∧ ((NumberField.discr K).natAbs + 1 : ℝ) ≤ Y ∧
      16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ Nat.ceil A_pos ≤
        Y ^ (1 / 4 : ℝ) := by
  have h_t : ∀ᶠ Y : ℝ in atTop,
      16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ Nat.ceil A_pos ≤
        Real.exp (Real.log Y / 4) := by
    have h_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧
        (16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ)) * t ^ Nat.ceil A_pos ≤
          Real.exp (1 / 4 * t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        (tendsto_exp_mul_div_rpow_atTop ((Nat.ceil A_pos : ℕ) : ℝ) (1 / 4) (by norm_num)).eventually_gt_atTop
          (16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ))] with t ht1 hgt
      have hp : (0 : ℝ) < t ^ ((Nat.ceil A_pos : ℕ) : ℝ) := Real.rpow_pos_of_pos (by linarith only [ht1]) _
      rw [lt_div_iff₀ hp, Real.rpow_natCast] at hgt
      exact ⟨ht1, hgt.le⟩
    filter_upwards [Real.tendsto_log_atTop.eventually h_ev] with Y hY
    simpa only [show (1 / 4 : ℝ) * Real.log Y = Real.log Y / 4 by ring] using hY.2
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    eventually_ge_atTop ((NumberField.discr K).natAbs + 1 : ℝ), h_t]
    with Y hY100 hYdiscr ht
  refine ⟨hY100, hYdiscr, ?_⟩
  have hY_pos : 0 < Y := by linarith only [hY100]
  have hpow_eq : Y ^ (1 / 4 : ℝ) = Real.exp (Real.log Y / 4) := by
    rw [Real.rpow_def_of_pos hY_pos]; congr 1; ring
  rwa [hpow_eq]


/-- Uniform in all positive moduli below a fixed logarithmic power. The window cutoff is
chosen before the modulus and its main coefficient. -/
theorem eventually_split_count_log_levels_of_combined_error [IsGalois ℚ K] (A_pos : ℝ) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ (q : ℕ) [NeZero q] (κ : ℝ),
      (q : ℝ) ≤ (Real.log Y)^A_pos →
      1 / ((Module.finrank ℚ K : ℝ) * q) ≤ κ →
      -(κ*Y/8) ≤ fourCut (fun x ↦ splitReading K q x - κ*x*(Real.log x-1)) Y →
      κ/32 * (Y/Real.log Y) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) ∧
      1/(32*(Module.finrank ℚ K : ℝ)) * (Y/(q*Real.log Y)) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) := by
  let d_K := Module.finrank ℚ K
  let C_np := higherPowerConstant
  have hd_pos : (0:ℝ) < d_K := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hC_np_nn : 0 ≤ C_np := tsum_nonneg fun _ ↦ norm_nonneg _
  filter_upwards [eventually_nonprime_rpow_le K d_K C_np A_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with Y hlarge hlogY_ge1
  obtain ⟨hY100,hd,hnp_ev⟩ := hlarge
  intro q _ κ hq hmain hc
  have hY_pos : 0 < Y := by linarith only [hY100]
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hκ_ge : 1 / ((d_K:ℝ) * (Real.log Y)^A_pos) ≤ κ :=
    (one_div_le_one_div_of_le (mul_pos hd_pos hq_pos) (mul_le_mul_of_nonneg_left hq hd_pos.le)).trans hmain
  have hk : 0 ≤ κ := le_trans (by positivity : (0:ℝ) ≤ 1/((d_K:ℝ)*q)) hmain
  have hsum_le := nonprimeMass_le_three_quarters K q hY_pos
  have htail : nonprimeMass K q Y ≤ κ*Y/16 := by
    have hY_rpow : (2 * Y) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) :=
      Real.mul_rpow (by norm_num) hY_pos.le
    have hY_split : Y = Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    have hlogY_Ap_ceil : (Real.log Y) ^ A_pos ≤ (Real.log Y) ^ Nat.ceil A_pos := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogY_ge1 (Nat.le_ceil A_pos)
    have hmain_16 : 16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ A_pos ≤ Y ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left hlogY_Ap_ceil (by positivity)).trans hnp_ev
    have hnp_16 : C_np * (2 * Y) ^ (3 / 4 : ℝ) ≤ (1 / ((d_K : ℝ) * (Real.log Y) ^ A_pos)) * Y / 16 := by
      rw [le_div_iff₀ (by norm_num), hY_rpow]
      calc (C_np * ((2 : ℝ) ^ (3 / 4 : ℝ) * Y ^ (3 / 4 : ℝ))) * 16
          = (16 * C_np * (2 : ℝ) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) := by ring
        _ ≤ (Y ^ (1 / 4 : ℝ) / ((d_K : ℝ) * (Real.log Y) ^ A_pos)) * Y ^ (3 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [le_div_iff₀ (by positivity)]
            linarith only [hmain_16]
        _ = (Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) / ((d_K : ℝ) * (Real.log Y) ^ A_pos) := by ring
        _ = 1 / ((d_K : ℝ) * (Real.log Y) ^ A_pos) * Y := by rw [← hY_split]; ring
    exact hsum_le.trans (hnp_16.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκ_ge hY_pos.le) (by norm_num)))
  have hcount := dyadic_split_count_of_combined_error K q (by linarith only [hY100]) hd hk hc htail
  refine ⟨hcount, le_trans ?_ hcount⟩
  have hlog_pos : 0 < Real.log Y := by linarith only [hlogY_ge1]
  calc 1/(32*(Module.finrank ℚ K : ℝ)) * (Y/(q*Real.log Y))
        = (1/((Module.finrank ℚ K : ℝ)*q))/32 * (Y/Real.log Y) := by
          rw [show Module.finrank ℚ K = d_K from rfl]
          field_simp [hd_pos.ne', hq_pos.ne', hlog_pos.ne']
    _ ≤ κ/32 * (Y/Real.log Y) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hmain (by norm_num)) (div_nonneg hY_pos.le hlog_pos.le)

/-- Uniform in all positive moduli below a fixed logarithmic power. The window cutoff is
chosen before the modulus and its main coefficient. -/
theorem eventually_split_count_log_levels [IsGalois ℚ K] (A_pos : ℝ) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ (q : ℕ) [NeZero q] (κ H E : ℝ),
      (q : ℝ) ≤ (Real.log Y)^A_pos →
      1 / ((Module.finrank ℚ K : ℝ) * q) ≤ κ →
      24 * E ≤ κ/8 →
      (∀ x ∈ ({Y, 5/4*Y, 7/4*Y, 2*Y} : Finset ℝ),
        |splitReading K q x - (κ*x*(Real.log x-1)+H*x)| ≤ E*x) →
      κ/32 * (Y/Real.log Y) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) ∧
      1/(32*(Module.finrank ℚ K : ℝ)) * (Y/(q*Real.log Y)) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) := by
  filter_upwards [eventually_split_count_log_levels_of_combined_error K A_pos,
    Filter.eventually_ge_atTop (0:ℝ)] with Y hY hpos
  intro q _ κ H E hq hk hE hread
  exact hY q κ hq hk (fourCut_error_of_readings K q hpos hE hread)

end
end FieldTarget.LiuStepFive

#print axioms FieldTarget.LiuStepFive.splitResidueClass_nonneg
#print axioms FieldTarget.LiuStepFive.rieszSum_splitResidueClass_dyadic_lower
#print axioms FieldTarget.LiuStepFive.log_dyadic_diff_ge
#print axioms FieldTarget.LiuStepFive.splitResidueClass_eq_native
#print axioms FieldTarget.LiuStepFive.splitResidueClass_prime
#print axioms FieldTarget.LiuStepFive.splitResidueClass_le_vonMangoldt
#print axioms FieldTarget.LiuStepFive.split_mass_eq_prime_log_mass_add_tail
#print axioms FieldTarget.LiuStepFive.four_readings_le_dyadic_split_count
#print axioms FieldTarget.LiuStepFive.dyadic_split_count_of_four_readings
#print axioms FieldTarget.LiuStepFive.nonprimeMass_le_three_quarters
#print axioms FieldTarget.LiuStepFive.eventually_nonprimeMass_le
#print axioms FieldTarget.LiuStepFive.eventually_split_count_of_four_readings
#print axioms FieldTarget.LiuStepFive.eventually_split_count_log_levels
#print axioms FieldTarget.LiuStepFive.fourCut_add_affine
#print axioms FieldTarget.LiuStepFive.real_readings_of_complex_perron
#print axioms FieldTarget.LiuStepFive.fourCut_error_of_readings
#print axioms FieldTarget.LiuStepFive.dyadic_split_count_of_combined_error
#print axioms FieldTarget.LiuStepFive.eventually_split_count_log_levels_of_combined_error
