import AbelPrimeShell

/-! A sparse mesh for the compact field test. Only the prime-only reading at
integer squares enters the final hypothesis. -/
noncomputable section
namespace FieldTarget.Abel
open ArtinPrimitiveRootsConjecture ArithmeticFunction Filter Asymptotics Finset

variable (K : Type*) [Field K] [NumberField K]

def closedTent (X : ℝ) (n : ℕ) :=
  max 0 (min ((n : ℝ)⁻¹ - X⁻¹) (2*X⁻¹ - (n : ℝ)⁻¹/2))

lemma closedTent_eq {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n) (hnX : (n : ℝ) ≤ X) :
    closedTent X n = tent X n := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have h := inv_anti₀ hn0 hnX
  unfold closedTent tent
  split
  · rename_i hl
    have hi := inv_anti₀ (half_pos hX) hl.le
    rw [inv_div, div_eq_mul_inv] at hi
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  rename_i hl
  have hi := inv_anti₀ hn0 (le_of_not_gt hl)
  rw [inv_div, div_eq_mul_inv] at hi
  rw [min_eq_right (by linarith)]
  split
  · rename_i hq
    have hq' := inv_anti₀ (by positivity : 0 < X/4) hq.le
    rw [inv_div, div_eq_mul_inv] at hq'
    rw [max_eq_right (by linarith)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rename_i hq
  have hq' := inv_anti₀ hn0 (le_of_not_gt hq)
  rw [inv_div, div_eq_mul_inv] at hq'
  exact max_eq_left (by linarith)

lemma closedTent_gap {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (n : ℕ) :
    |closedTent X n - closedTent Y n| ≤ 2*(X⁻¹-Y⁻¹) := by
  unfold closedTent
  have h := inv_anti₀ hX hXY
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
  all_goals rw [abs_le]; constructor <;> linarith

private lemma prime_extend {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    primeShell K X =
      (∑ n ∈ Icc 1 ⌊Y⌋₊ with n.Prime, numberFieldMangoldt K n * closedTent X n) -
        Real.log 2 / 2 := by
  unfold primeShell
  congr 1
  calc
    _ = ∑ n ∈ Icc 1 ⌊X⌋₊ with n.Prime, numberFieldMangoldt K n * closedTent X n := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
      rw [closedTent_eq hX h₁ ((Nat.le_floor_iff hX.le).mp h₂)]
    _ = _ := by
      apply sum_subset (filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_mono hXY)))
      intro n hn hnot
      obtain ⟨hm,hp⟩ := mem_filter.mp hn
      have hlt : X < n := lt_of_not_ge fun h =>
        hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm).1,Nat.le_floor h⟩,hp⟩)
      have hz := min_le_left ((n : ℝ)⁻¹-X⁻¹) (2*X⁻¹ - (n : ℝ)⁻¹/2)
      rw [closedTent, max_eq_left (hz.trans (sub_nonpos.mpr (inv_anti₀ hX hlt.le))), mul_zero]

def meshCost : ℝ := 2 * Module.finrank ℚ K * (Real.log 4 + 4)

lemma meshCost_nonneg : 0 ≤ meshCost K := by
  unfold meshCost
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

theorem prime_gap {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    |primeShell K X - primeShell K Y| ≤ meshCost K * (Y-X) / X := by
  have hy := hX.trans_le hXY
  rw [prime_extend K hX hXY, prime_extend K hy le_rfl, sub_sub_sub_cancel_right,
    ← sum_sub_distrib]
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hg : 0 ≤ 2*(X⁻¹-Y⁻¹) := mul_nonneg (by norm_num) (sub_nonneg.mpr (inv_anti₀ hX hXY))
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊ with n.Prime, (d * vonMangoldt n) * (2*(X⁻¹-Y⁻¹)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (coeff_bounds K n).1]
      exact mul_le_mul (coeff_majorant K n) (closedTent_gap hX hXY n) (abs_nonneg _)
        ((coeff_bounds K n).1.trans (coeff_majorant K n))
    _ ≤ d * (Chebyshev.psi Y) * (2*(X⁻¹-Y⁻¹)) := by
      rw [← sum_mul, ← mul_sum]
      apply mul_le_mul_of_nonneg_right _ hg
      apply mul_le_mul_of_nonneg_left _ hd
      unfold Chebyshev.psi
      exact sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hn).1))
        (fun n _ _ => vonMangoldt_nonneg)
    _ ≤ d * ((Real.log 4 + 4) * Y) * (2*(X⁻¹-Y⁻¹)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Chebyshev.psi_le_const_mul_self hy.le) hd) hg
    _ = _ := by
      unfold meshCost d
      field_simp

#print axioms prime_gap


theorem prime_of_square {θ : ℝ} (hl : 1/2 ≤ θ) (hu : θ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ k : ℕ in atTop, |primeShell K ((k : ℝ)^2)| ≤ B * ((k : ℝ)^2)^(θ-1)) :
    primeShell K =O[atTop] (· ^ (θ - 1) : ℝ → ℝ) := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 h
  refine isBigO_iff.mpr ⟨3 * meshCost K + B, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((k₀ : ℝ)^2)] with X hX hx
  have hx0 := zero_lt_one.trans_le hX
  let k := ⌊Real.sqrt X⌋₊ + 1
  let Y := (k : ℝ)^2
  have hk : k₀ ≤ k := by
    apply Nat.le_succ_of_le
    apply Nat.le_floor
    exact (Real.le_sqrt (Nat.cast_nonneg _) hx0.le).mpr hx
  have hu' : Real.sqrt X < (k : ℝ) := by
    unfold k
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hxy : X ≤ Y := by
    rw [← Real.sq_sqrt hx0.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hu'.le 2
  have hstep : Y - X ≤ 3 * Real.sqrt X := by
    have hk' : (k : ℝ) ≤ Real.sqrt X + 1 := by
      unfold k
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (Real.sqrt_nonneg X)) _
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2
    have h1 : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
    unfold Y
    nlinarith [Real.sq_sqrt hx0.le]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), add_mul]
  have hab := norm_le_norm_sub_add (primeShell K X) (primeShell K Y)
  simp only [Real.norm_eq_abs] at hab
  refine hab.trans (add_le_add ?_ ?_)
  · refine (prime_gap K hx0 hxy).trans ?_
    have hcost := meshCost_nonneg K
    have hp : Real.sqrt X ≤ X^θ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX hl
    rw [Real.rpow_sub_one hx0.ne', ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx0.le
    rw [mul_comm 3, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hstep.trans (by linarith)) hcost
  · exact (hk₀ k hk).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)) hB)

/-- The only arithmetic hypothesis is a prime sum sampled at integer squares. -/
theorem rh_of_prime_square
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ B ≥ (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      |primeShell K ((k : ℝ)^2)| ≤ B * ((k : ℝ)^2)^((1/2 + ε) - 1)) :
    DedekindZetaRH K := by
  apply rh_of_primeShell K
  intro ε hε
  let η := min ε (1/2)
  have he : 0 < η := lt_min hε (by norm_num)
  have hu : η ≤ 1/2 := min_le_right _ _
  obtain ⟨B,hB,hb⟩ := h η he hu
  exact (prime_of_square K (by linarith) (by linarith) hB hb).trans
    (isBigO_iff.mpr ⟨1, by
      filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 := zero_le_one.trans hx
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [show η ≤ ε from min_le_left _ _])⟩)

theorem zero_forces_prime_square_excess {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {θ : ℝ} (hl : 1/2 ≤ θ) {w : ℂ} (hw : θ < w.re) (h₁ : w.re < 1)
    (hz : Z w = 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ᶠ k : ℕ in atTop, B * ((k : ℝ)^2)^(θ-1) < |primeShell K ((k : ℝ)^2)| := by
  intro h
  have hp := prime_of_square K hl (hw.trans h₁).le hB (h.mono fun _ hh => le_of_not_gt hh)
  exact zero_free_of_shell K hZ (shell_of_prime K hl hp) hw (by linarith) h₁ hz

#print axioms zero_forces_prime_square_excess
#print axioms prime_of_square
#print axioms rh_of_prime_square

end FieldTarget.Abel
