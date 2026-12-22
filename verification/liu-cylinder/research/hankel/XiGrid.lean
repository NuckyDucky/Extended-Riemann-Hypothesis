import XiWindow
noncomputable section
namespace XiTail
open Real MeasureTheory Set

def gridSum (P : ℝ → ℝ) (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico n (n^2), max (P ((n:ℝ)*k)) 0 * exp (-θ * log ((n:ℝ)*k)) / k

def GridVariation (Z P : ℝ → ℝ) (C θ : ℝ) (n : ℕ) : Prop :=
  ∀ k ∈ Finset.Ico n (n^2), ∀ y ∈ Set.Icc ((n:ℝ)*k) ((n:ℝ)*k+n),
    Z y ≤ P ((n:ℝ)*k) + C*y^θ

theorem grid (Z P : ℝ → ℝ) (hZ : Continuous Z) {C θ : ℝ} (hc : 0 ≤ C)
    (ht : 0 ≤ θ) {n : ℕ} (hn : 2 ≤ n) (h : GridVariation Z P C θ n) :
    (∫ u in Icc (2*log n) (3*log n), max (Z (exp u)) 0 * exp (-θ*u)) ≤
      gridSum P θ n + C*log n := by
  let a (k : ℕ) := log ((n:ℝ)*k)
  let f (u : ℝ) := max (Z (exp u)) 0 * exp (-θ*u)
  have hf : Continuous f :=
    ((hZ.comp Real.continuous_exp).max continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : a n = 2*log n := by
    unfold a
    rw [log_mul hn'.ne' hn'.ne']
    ring
  have h2 : a (n^2) = 3*log n := by
    unfold a
    rw [Nat.cast_pow, log_mul hn'.ne' (by positivity), log_pow]
    norm_num
    ring
  have hnn : n ≤ n^2 := by nlinarith
  have step : (∫ u in a n..a (n^2), f u - C) ≤ gridSum P θ n := by
    have hfc : Continuous (fun u => f u - C) := hf.sub continuous_const
    rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := a) (μ := volume) hnn
      (fun _ _ => hfc.intervalIntegrable _ _)]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : 0 < (k:ℝ) := by
      have := (Finset.mem_Ico.mp hk).1
      exact_mod_cast (show 0 < k by omega)
    have hak : a (k+1) = log ((n:ℝ)*k+n) := by simp [a,mul_add]
    have hab : a k ≤ a (k+1) := by
      rw [hak]
      exact log_le_log (mul_pos hn' hk') (by linarith)
    have hlen : a (k+1) - a k ≤ 1/(k:ℝ) := by
      rw [hak]
      unfold a
      rw [← log_div (by positivity) (by positivity)]
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans
      exact le_of_eq (by field_simp; ring)
    let M := max (P ((n:ℝ)*k)) 0 * exp (-θ*a k)
    calc
      _ ≤ ∫ _u in a k..a (k+1), M := by
        refine intervalIntegral.integral_mono_on hab
          (hfc.intervalIntegrable _ _) intervalIntegrable_const ?_
        intro u hu
        have hy : exp u ∈ Icc ((n:ℝ)*k) ((n:ℝ)*k+n) := by
          refine ⟨(Real.log_le_iff_le_exp (by positivity)).mp hu.1, ?_⟩
          exact (Real.le_log_iff_exp_le (by positivity)).mp (hak ▸ hu.2)
        have hm : max (Z (exp u)) 0 ≤ max (P ((n:ℝ)*k)) 0 + C*(exp u)^θ :=
          max_le ((h k hk _ hy).trans (add_le_add_left (le_max_left _ _) _))
            (by positivity)
        have he : exp (-θ*u) ≤ exp (-θ*a k) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu.1 (by linarith))
        change max (Z (exp u)) 0 * exp (-θ*u) - C ≤ M
        apply sub_le_iff_le_add.mpr
        apply (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans
        rw [add_mul, mul_assoc C, Real.rpow_def_of_pos (exp_pos _), log_exp,
          ← exp_add, show u*θ + -θ*u = 0 by ring, exp_zero, mul_one]
        exact add_le_add_left (mul_le_mul_of_nonneg_left he (le_max_right _ _)) _
      _ ≤ M / k := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        apply (mul_le_mul_of_nonneg_right hlen (show 0 ≤ M by unfold M; positivity)).trans
        exact le_of_eq (by ring)
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, h1, h2, intervalIntegral.integral_of_le
      (show 2*log n ≤ 3*log n by linarith)] at step
  rw [integral_Icc_eq_integral_Ioc]
  change (∫ u in Ioc (2*log n) (3*log n), f u) ≤ _
  linarith

#print axioms grid

theorem gridWindows (Z P : ℝ → ℝ) (hZ : Continuous Z)
    (hv : ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n → GridVariation Z P C θ n)
    (hs : ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∀ η : ℝ, 0 < η → ∀ N : ℕ,
      ∃ n ≥ max N 2, gridSum P θ n ≤ (n:ℝ)^η) :
    ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∀ η : ℝ, 0 < η → ∀ B : ℝ,
      ∃ U ≥ B, (∫ u in Icc U (3*U/2), max (Z (exp u)) 0 * exp (-θ*u)) ≤ exp (η*U) := by
  intro θ ht ht' η he B
  obtain ⟨C,hc,hh⟩ := hv θ ht ht'
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (max (B/2) (C/η/η)))
  obtain ⟨n,hn,hg⟩ := hs θ ht ht' η he N
  obtain ⟨hnN,hn2⟩ := max_le_iff.mp hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := (Real.le_log_iff_exp_le hp).mpr
    (hN.le.trans (show (N:ℝ) ≤ n by exact_mod_cast hnN))
  obtain ⟨hb,hl'⟩ := max_le_iff.mp hl
  refine ⟨2*log n, by linarith, ?_⟩
  rw [show 3*(2*log n)/2 = 3*log n by ring]
  apply (grid Z P hZ hc (by linarith : 0 ≤ θ) hn2 (hh n hn2)).trans
  apply (add_le_add_left hg _).trans
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have htC : C/η ≤ η*log n := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hl'
  have heC : C ≤ exp (η*log n)*η :=
    (div_le_iff₀ he).mp (htC.trans (by linarith [Real.add_one_le_exp (η*log n)]))
  rw [Real.rpow_def_of_pos hp, mul_comm (log n) η,
    show η*(2*log n) = η*log n + η*log n by ring, exp_add]
  nlinarith [mul_le_mul_of_nonneg_right heC hlog,
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (η*log n)) (exp_pos (η*log n)).le]

#print axioms gridWindows
end XiTail
