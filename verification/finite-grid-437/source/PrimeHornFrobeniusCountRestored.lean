import PrimeHornMarkerQuadrature
import PrimeHornFrobeniusCountBound
import CylinderPrimePairArithmetic
import Mathlib.Algebra.BigOperators.Module

/-! The actual signed prime weights decoded from the path are a difference
of two Frobenius counts. Transfer a power error for those counts to the
marker sum and to the join of the exact block volumes. -/
namespace PrimeHorn

open FieldTarget Finset MeasureTheory Set DyadicPrimeWindow
open SuperZetaResearch.LiuComparison
open private leftScoreNet_eq_integral paintedBlockNet_eq_integral from PrimeHornMarkerQuadrature
open private exactTrace_eq_pulses from PrimeHornSexticWindow
open private primePulse_integrableOn from PrimeHornWindowBounds

noncomputable section

private theorem pos_neg_parts (t : ℝ) :
    max t 0 + max (-t) 0 = |t| ∧ max t 0 - max (-t) 0 = t := by
  by_cases ht : 0 ≤ t
  · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), abs_of_nonneg ht]
  · have hh := le_of_not_ge ht
    simp [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), abs_of_nonpos hh]

theorem joinCost_eq_variation {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    joinCost s d = ((∑ j ∈ s, |d j|) - |∑ j ∈ s, d j|) / 2 := by
  let P := ∑ j ∈ s, max (d j) 0
  let N := ∑ j ∈ s, max (-d j) 0
  have hSum : P + N = ∑ j ∈ s, |d j| := by
    dsimp [P, N]
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ => (pos_neg_parts (d j)).1
  have hDiff : P - N = ∑ j ∈ s, d j := by
    dsimp [P, N]
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ => (pos_neg_parts (d j)).2
  change min P N = _
  rw [← hSum, ← hDiff]
  rcases le_total P N with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring


private abbrev S3 := Equiv.Perm (Fin 3)

theorem trace_class_sizes :
    ((univ : Finset S3).filter (fun g => s3StandardTrace g = 2)).card = 1 ∧
    ((univ : Finset S3).filter (fun g => s3StandardTrace g = -1)).card = 2 := by
  decide +kernel

theorem trace_identifies_green_and_cycle (g : S3) :
    (s3StandardTrace g = 2 ↔ g = 1) ∧
    (s3StandardTrace g = -1 ↔ g ≠ 1 ∧ g^3 = 1) := by
  have h : ∀ g : S3, (s3StandardTrace g = 2 ↔ g = 1) ∧
      (s3StandardTrace g = -1 ↔ g ≠ 1 ∧ g^3 = 1) := by decide +kernel
  exact h g

private theorem standardTrace_values (g : S3) :
    s3StandardTrace g = -1 ∨ s3StandardTrace g = 0 ∨ s3StandardTrace g = 2 := by
  have h : ∀ g : S3, s3StandardTrace g = -1 ∨ s3StandardTrace g = 0 ∨
      s3StandardTrace g = 2 := by decide +kernel
  exact h g

theorem signedPrimeCoefficient_sum_eq (places : PlaceChoices) (m : ℕ) :
    (∑ p ∈ range (m+1), signedPrimeCoefficient places p) =
      (traceCount places (-1) m : ℝ) - 2 * traceCount places 2 m := by
  have h (p : ℕ) : signedPrimeCoefficient places p =
      (if (p.Prime ∧ p ≠ 23) ∧ decodedPrimeTrace places p = -1 then 1 else 0) -
      2 * (if (p.Prime ∧ p ≠ 23) ∧ decodedPrimeTrace places p = 2 then 1 else 0) := by
    by_cases hp : p.Prime ∧ p ≠ 23
    · rcases standardTrace_values (readStep (paintedPath (sexticStep places) p)
        (paintedPath (sexticStep places) (p+1))) with ha | ha | ha <;>
        norm_num [signedPrimeCoefficient, decodedPrimeTrace, hp, ha]
    · simp [signedPrimeCoefficient, hp]
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, traceCount, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- This is the external effective Chebotarev estimate for the two
classes used by the signed path. The ordinary counting main term is
shared. Formulating the estimate without a choice of lower endpoint
of Li makes the cancellation independent of that convention. -/
def HasFrobeniusCountError (places : PlaceChoices) (β : ℝ) : Prop :=
  ∃ A ≥ (0 : ℝ), ∃ main : ℕ → ℝ, ∀ m : ℕ,
    |(traceCount places (-1) m : ℝ) - main m / 3| ≤ A * (m : ℝ)^β ∧
    |(traceCount places 2 m : ℝ) - main m / 6| ≤ A * (m : ℝ)^β

theorem signedPrimePrefix_count_bound {places : PlaceChoices} {β : ℝ}
    (h : HasFrobeniusCountError places β) :
    ∃ A ≥ (0 : ℝ), ∀ m : ℕ,
      |∑ p ∈ range (m+1), signedPrimeCoefficient places p| ≤ A * (m : ℝ)^β := by
  obtain ⟨A,hA,F,hF⟩ := h
  refine ⟨3*A, by positivity, fun m => ?_⟩
  rw [signedPrimeCoefficient_sum_eq]
  have hEq : (traceCount places (-1) m : ℝ) - 2 * traceCount places 2 m =
      ((traceCount places (-1) m : ℝ) - F m / 3) -
        2 * ((traceCount places 2 m : ℝ) - F m / 6) := by ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith [(hF m).1, (hF m).2]

private theorem nat_log_step_nonneg (n : ℕ) :
    0 ≤ Real.log ((n+1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  by_cases h : n = 0
  · simp [h]
  · apply sub_nonneg.mpr
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
    exact_mod_cast Nat.le_succ n

/-- Insert the log weights by Abel summation, after the main count
terms have canceled. -/
theorem signedPrimePrefix_log_bound (places : PlaceChoices) {A β : ℝ}
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (h : ∀ m : ℕ,
      |∑ p ∈ range (m+1), signedPrimeCoefficient places p| ≤ A * (m : ℝ)^β)
    (m : ℕ) :
    |∑ p ∈ range (m+1), discriminant23PrimeLogWeight p| ≤
      2*A*(m : ℝ)^β * Real.log (m : ℝ) := by
  let c := signedPrimeCoefficient places
  let f (n : ℕ) := Real.log (n : ℝ)
  have hc (n : ℕ) : f n * c n = discriminant23PrimeLogWeight n := by
    rw [mul_comm]
    exact signedPrimeCoefficient_mul_log places n
  have hAbel := Finset.sum_range_by_parts f c (m+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul, hc] at hAbel
  have hA' (i : ℕ) (hi : i < m) :
      |∑ p ∈ range (i+1), c p| ≤ A * (m : ℝ)^β := by
    exact (h i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg _) (by exact_mod_cast hi.le) hβ) hA)
  have hTel (n : ℕ) : (∑ i ∈ range n, (f (i+1)-f i)) = f n := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [sum_range_succ, ih]
      ring
  have hCorr :
      |∑ i ∈ range m, (f (i+1)-f i) * ∑ p ∈ range (i+1), c p| ≤
        (A * (m : ℝ)^β) * f m := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← hTel m, Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hs : 0 ≤ f (i+1)-f i := nat_log_step_nonneg i
    rw [abs_mul, abs_of_nonneg hs, mul_comm (f (i+1)-f i)]
    exact mul_le_mul_of_nonneg_right (hA' i (mem_range.mp hi)) hs
  rw [hAbel]
  calc
    _ ≤ |f m * ∑ i ∈ range (m+1), c i| +
        |∑ i ∈ range m, (f (i+1)-f i) * ∑ p ∈ range (i+1), c p| := abs_sub _ _
    _ ≤ f m * (A * (m : ℝ)^β) + (A * (m : ℝ)^β) * f m := by
      rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg m)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h m) (Real.log_natCast_nonneg m)) hCorr
    _ = _ := by dsimp [f]; ring

/-- The actual signed prime-box reading gains a half power from its
normalization. The prime weights have already canceled their common
counting main term. -/
theorem exactTraceReading_le_of_class_counts (places : PlaceChoices) {β : ℝ}
    (hβ : 1/2 ≤ β) (hCount : HasFrobeniusCountError places β) :
    ∃ A ≥ (0 : ℝ), ∀ u ≥ (0 : ℝ),
      |exactTraceReading u| ≤ A * u * Real.exp ((β-1/2)*u) := by
  obtain ⟨A,hA,h⟩ := signedPrimePrefix_count_bound hCount
  refine ⟨4*A, by positivity, fun u hu => ?_⟩
  let x := Real.exp u
  let m := ⌈x⌉₊ - 1
  have hβ0 : 0 ≤ β := by linarith
  have hx : 1 ≤ x := by dsimp [x]; simpa using Real.exp_le_exp.mpr hu
  have hm : (m : ℝ) ≤ x := by
    by_cases hz : m = 0
    · simp only [hz,Nat.cast_zero]; positivity
    · have hn : m < ⌈x⌉₊ := by dsimp [m] at *; omega
      exact (Nat.lt_ceil.mp hn).le
  have hPrefix (k : ℕ) (hk : k ≤ m) :
      |∑ p ∈ range (k+1), discriminant23PrimeLogWeight p| ≤ 2*A*x^β*u := by
    have hxk : (k : ℝ) ≤ x := (Nat.cast_le.mpr hk).trans hm
    have hLog : Real.log (k : ℝ) ≤ u := by
      by_cases hzero : k = 0
      · simpa [hzero] using hu
      · simpa only [x,Real.log_exp] using Real.log_le_log
          (by exact_mod_cast Nat.pos_of_ne_zero hzero) hxk
    exact (signedPrimePrefix_log_bound places hA hβ0 h k).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) hxk hβ0)
        (by positivity))
      hLog (Real.log_natCast_nonneg k) (by positivity))
  rw [exactTraceReading_eq]
  change |window discriminant23PrimeLogWeight x * Real.exp (-(1/2 : ℝ)*u)| ≤ _
  rw [dyadicWindow_eq_prefix_difference _ (Real.exp_pos u), abs_mul,
    abs_of_nonneg (Real.exp_pos _).le]
  change |(∑ p ∈ range (m+1), discriminant23PrimeLogWeight p) -
      ∑ p ∈ range (m/2+1), discriminant23PrimeLogWeight p| *
        Real.exp (-(1/2 : ℝ)*u) ≤ _
  calc
    _ ≤ (2*A*x^β*u + 2*A*x^β*u) * Real.exp (-(1/2 : ℝ)*u) :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hPrefix m le_rfl)
        (hPrefix (m/2) (Nat.div_le_self _ _)))) (Real.exp_pos _).le
    _ = 4*A*u * (x^β * Real.exp (-(1/2 : ℝ)*u)) := by ring
    _ = _ := by rw [show x^β = Real.exp (u*β) from (Real.exp_mul u β).symm,
      ← Real.exp_add, show u*β + -(1/2 : ℝ)*u = (β-1/2)*u by ring]

private theorem abs_integral_le_width_mul {g : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hg : IntegrableOn g (Ioc a b))
    (h : ∀ u ∈ Ioc a b, |g u| ≤ K) :
    |∫ u in Ioc a b, g u| ≤ (b-a)*K := by
  have hAbs : IntegrableOn (fun u => |g u|) (Ioc a b) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hg.norm
  have hK : IntegrableOn (fun _ : ℝ => K) (Ioc a b) :=
    (continuous_const.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  calc
    _ ≤ ∫ u in Ioc a b, |g u| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (μ := volume.restrict (Ioc a b)) g)
    _ ≤ ∫ _u in Ioc a b, K := setIntegral_mono_on hAbs hK measurableSet_Ioc h
    _ = _ := by simp [Measure.real, Real.volume_Ioc, sub_nonneg.mpr hab]

private theorem joinCost_le_of_uniform_integral_bound (t : ℕ → ℝ) (m : ℕ)
    (d : ℕ → ℝ) {K : ℝ}
    (h : ∀ i ∈ range m, |d i| ≤ (t (i+1)-t i)*K) :
    joinCost (range m) d ≤ (t m-t 0)*K/2 := by
  have hTel (k : ℕ) : (∑ i ∈ range k, (t (i+1)-t i)*K) = (t k-t 0)*K := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  have hSum := Finset.sum_le_sum h
  rw [hTel] at hSum
  rw [joinCost_eq_variation]
  linarith [abs_nonneg (∑ i ∈ range m, d i)]

/-- A bound for the actual marker sum and the true join on any partition;
in particular, the partition can use just the consecutive green markers
and the window endpoints. No mesh or sign-change recurrence is required. -/
theorem marker_and_painted_joins_le_of_class_counts (places : PlaceChoices) {β : ℝ}
    (hβ : 1/2 ≤ β) (hCount : HasFrobeniusCountError places β) :
    ∃ A ≥ (0 : ℝ), ∀ (t : ℕ → ℝ) (m N : ℕ), Monotone t → 0 ≤ t 0 →
      Real.exp (t m) < (N : ℝ) →
      let budget := A * t m * (t m-t 0) * Real.exp ((β-1/2)*t m)
      joinCost (range m) (fun i => leftScoreNet places N (t i) (t (i+1))) ≤ budget ∧
      joinCost (range m) (fun i => paintedBlockNet (paintedPath (sexticStep places))
        N (t i) (t (i+1))) ≤ budget := by
  obtain ⟨A,hA,hRead⟩ := exactTraceReading_le_of_class_counts places hβ hCount
  refine ⟨A/2, by positivity, fun t m N ht h₀ hN => ?_⟩
  let K := A * t m * Real.exp ((β-1/2)*t m)
  have hDom (u : ℝ) (hu : 0 ≤ u) (hum : u ≤ t m) : |exactTraceReading u| ≤ K :=
    (hRead u hu).trans (mul_le_mul (mul_le_mul_of_nonneg_left hum hA)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hum (by linarith)))
      (Real.exp_pos _).le (mul_nonneg hA (hu.trans hum)))
  have hEq : (t m-t 0)*K/2 = A/2*t m*(t m-t 0)*Real.exp ((β-1/2)*t m) := by
    dsimp [K]
    ring
  constructor
  · rw [← hEq]
    apply joinCost_le_of_uniform_integral_bound
    intro i hi
    let a := t i
    let b := t (i+1)
    have ham := ht (mem_range.mp hi).le
    have ha := h₀.trans (ht (Nat.zero_le i))
    have hab : a ≤ b := ht i.le_succ
    have hNa : Real.exp a < (N : ℝ) := (Real.exp_le_exp.mpr ham).trans_lt hN
    have hAt (u : ℝ) (hu : u ∈ Ioc a b) :
        |shellSum true places N a * Real.exp (-(1/2 : ℝ)*u)| ≤ K := by
      refine (show |shellSum true places N a * Real.exp (-(1/2 : ℝ)*u)| ≤
          |exactTraceReading a| from ?_).trans (hDom a ha ham)
      have hR := shellSum_reading true places hNa
      change exactTraceReading a = shellSum true places N a * Real.exp (-(1/2 : ℝ)*a) at hR
      rw [hR, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.1])) (abs_nonneg _)
    rw [leftScoreNet_eq_integral]
    exact abs_integral_le_width_mul hab
      ((show Continuous (fun u => shellSum true places N a * Real.exp (-(1/2 : ℝ)*u))
        by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hAt
  · rw [← hEq]
    apply joinCost_le_of_uniform_integral_bound
    intro i hi
    have ham := ht (Nat.succ_le_of_lt (mem_range.mp hi))
    have hNi := (Real.exp_le_exp.mpr ham).trans_lt hN
    have hiInt : IntegrableOn exactTraceReading (Ioc (t i) (t (i+1))) := by
      refine (integrable_finsetSum (range N) (fun p _ => primePulse_integrableOn (t i) (t (i+1))
        (Real.log p) (Real.log (2 * (p : ℝ))) (discriminant23PrimeLogWeight p))).congr ?_
      exact (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun u hu => (exactTrace_eq_pulses hu.2 hNi).symm)
    rw [paintedBlockNet_eq_integral places hNi]
    exact abs_integral_le_width_mul (ht i.le_succ) hiInt fun u hu =>
      hDom u (h₀.trans ((ht (Nat.zero_le i)).trans hu.1.le)) (hu.2.trans ham)

/-- For every exponent above the normalized counting exponent, choose
one fixed relative log width. The bound then holds on all sufficiently
late windows of that width. -/
theorem marker_and_painted_joins_eventually_le_exp (places : PlaceChoices) {β κ : ℝ}
    (hβ : 1/2 ≤ β) (hκ : β-1/2 < κ) (hCount : HasFrobeniusCountError places β) :
    ∃ δ > (0 : ℝ), ∃ U₀ : ℝ, ∀ U ≥ U₀,
      ∀ (t : ℕ → ℝ) (m N : ℕ), Monotone t → t 0 = U → t m = (1+δ)*U →
        Real.exp (t m) < (N : ℝ) →
        joinCost (range m) (fun i => leftScoreNet places N (t i) (t (i+1))) ≤ Real.exp (κ*U) ∧
        joinCost (range m) (fun i => paintedBlockNet (paintedPath (sexticStep places)) N
          (t i) (t (i+1))) ≤ Real.exp (κ*U) := by
  let r := β-1/2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let δ := (κ-r)/(2*(r+1))
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos (sub_pos.mpr hκ) (by positivity)
  let z := (β-1/2)*(1+δ)
  have hz : z < κ := by
    have he : δ*(2*(r+1)) = κ-r := by
      dsimp [δ]; field_simp
    change r*(1+δ) < κ
    nlinarith only [he, hδ, mul_nonneg hδ.le hr]
  obtain ⟨A,hA,hJ⟩ := marker_and_painted_joins_le_of_class_counts places hβ hCount
  let B := A*(1+δ)*δ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have he := (isLittleO_pow_exp_pos_mul_atTop 2 (sub_pos.mpr hz)).bound (inv_pos.mpr hB)
  obtain ⟨V,hV⟩ := Filter.eventually_atTop.mp he
  refine ⟨δ,hδ,max V 0,fun U hU t m N ht hs hf hN => ?_⟩
  have hU₀ : 0 ≤ U := (le_max_right _ _).trans hU
  have hBound := hV U ((le_max_left _ _).trans hU)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg U), abs_of_pos (Real.exp_pos _)] at hBound
  have hPow : B*U^2 ≤ Real.exp ((κ-z)*U) := by
    calc
      _ ≤ B*(B⁻¹*Real.exp ((κ-z)*U)) := mul_le_mul_of_nonneg_left hBound hB.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  have hBudget : A*t m*(t m-t 0)*Real.exp ((β-1/2)*t m) ≤ Real.exp (κ*U) := by
    rw [hs,hf]
    have hForm : A*((1+δ)*U)*((1+δ)*U-U)*Real.exp ((β-1/2)*((1+δ)*U)) =
        (A*(1+δ)*δ)*U^2*Real.exp (z*U) := by
      rw [show (β-1/2)*((1+δ)*U) = z*U by dsimp [z]; ring]
      ring
    rw [hForm]
    calc
      _ ≤ (B*U^2)*Real.exp (z*U) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg U)) (Real.exp_pos _).le
      _ ≤ Real.exp ((κ-z)*U)*Real.exp (z*U) := mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, show (κ-z)*U+z*U=κ*U by ring]
  obtain ⟨hM,hJ'⟩ := hJ t m N ht (by rw [hs]; exact hU₀) hN
  exact ⟨hM.trans hBudget,hJ'.trans hBudget⟩

/-- A counting estimate at every exponent above seven eighths supplies
the marker and join budgets for the corresponding range of \(\kappa\).
The effective Chebotarev input is an explicit hypothesis. -/
theorem marker_and_painted_joins_above_three_eighths (places : PlaceChoices)
    (hCount : ∀ β : ℝ, 7/8 < β → β < 1 → HasFrobeniusCountError places β)
    {κ : ℝ} (hκ : 3/8 < κ) (hκ₁ : κ < 1/2) :
    ∃ δ > (0 : ℝ), ∃ U₀ : ℝ, ∀ U ≥ U₀,
      ∀ (t : ℕ → ℝ) (m N : ℕ), Monotone t → t 0 = U → t m = (1+δ)*U →
        Real.exp (t m) < (N : ℝ) →
        joinCost (range m) (fun i => leftScoreNet places N (t i) (t (i+1))) ≤ Real.exp (κ*U) ∧
        joinCost (range m) (fun i => paintedBlockNet (paintedPath (sexticStep places))
          N (t i) (t (i+1))) ≤ Real.exp (κ*U) := by
  let β := (7/8 + (1/2+κ))/2
  have hβ : 7/8 < β := by dsimp [β]; linarith
  have hβ₁ : β < 1 := by dsimp [β]; linarith
  have hβκ : β-1/2 < κ := by dsimp [β]; linarith
  exact marker_and_painted_joins_eventually_le_exp places (by linarith) hβκ (hCount β hβ hβ₁)

end
end PrimeHorn

#print axioms PrimeHorn.trace_class_sizes
#print axioms PrimeHorn.trace_identifies_green_and_cycle
#print axioms PrimeHorn.decodedPrimeTrace_eq_Frobenius
#print axioms PrimeHorn.signedPrimeCoefficient_sum_eq
#print axioms PrimeHorn.signedPrimePrefix_count_bound
#print axioms PrimeHorn.signedPrimePrefix_log_bound
#print axioms PrimeHorn.exactTraceReading_le_of_class_counts
#print axioms PrimeHorn.marker_and_painted_joins_le_of_class_counts
#print axioms PrimeHorn.marker_and_painted_joins_eventually_le_exp
#print axioms PrimeHorn.marker_and_painted_joins_above_three_eighths
