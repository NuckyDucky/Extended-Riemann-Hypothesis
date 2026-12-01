import SexticTraceLogWindow

/-! Recover the original weighted three-cycle mass by summing the certified
dyadic logarithms. The error is one-sided at every cutoff. -/

namespace SuperZetaResearch.LiuComparison

open Nat Finset RampPrimeWindow ArtinPrimitiveRootsConjecture FieldTarget NumberField
open SuperZetaResearch.Discriminant23SplitMass
open scoped Classical

noncomputable section

private def threeCyclePrimes (M : ℕ) : Finset ℕ :=
  (primesLE M).filter (fun p => sexticPrimeCodeCount p = 0)

def threeCyclePrefix (M : ℕ) : ℝ := ∑ p ∈ threeCyclePrimes M, Real.log p

private theorem prefix_partition (M : ℕ) :
    threeCyclePrefix M = (∑ p ∈ threeCycleBand M, Real.log p) + threeCyclePrefix (M / 2) := by
  have upper : (threeCyclePrimes M).filter (fun p => M < 2*p) = threeCycleBand M := by
    ext p
    simp only [threeCyclePrimes, threeCycleBand, mem_filter]
    tauto
  have lower : (threeCyclePrimes M).filter (fun p => ¬M < 2*p) = threeCyclePrimes (M/2) := by
    ext p
    simp only [threeCyclePrimes, mem_filter, mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,hc⟩,hw⟩
      exact ⟨⟨by omega,hp⟩,hc⟩
    · rintro ⟨⟨hp,hprime⟩,hc⟩
      exact ⟨⟨⟨by omega,hprime⟩,hc⟩,by omega⟩
  unfold threeCyclePrefix
  rw [← upper, ← lower, sum_filter_add_sum_filter_not]

/-- Below 529 use the exact finite prefix. Above it, halve the cutoff and add
the logarithm of the common integer for the discarded shell. -/
def traceLogPrefix (M : ℕ) : ℝ :=
  if _h : 529 ≤ M then Real.log (sexticTraceGcd M) + traceLogPrefix (M / 2)
  else threeCyclePrefix M
termination_by M
decreasing_by omega

private def scale (M : ℕ) : ℝ := Real.sqrt M * Real.log M

def dyadicFactor : ℝ := 1 / (1 - Real.sqrt (1/2))

private theorem log_nat_nonneg (M : ℕ) : 0 ≤ Real.log M := by
  cases M with
  | zero => simp
  | succ M => exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ M+1 by omega))

private theorem scale_mono : Monotone scale := by
  intro m n h
  by_cases hm : m = 0
  · subst m
    simpa [scale] using mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (log_nat_nonneg n)
  exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast h))
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) (by exact_mod_cast h))
    (log_nat_nonneg _) (Real.sqrt_nonneg _)

private theorem contraction : 0 < 1 - Real.sqrt (1/2 : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ))
  nlinarith [Real.sqrt_nonneg (1/2 : ℝ)]

private theorem factor_pos : 0 < dyadicFactor := one_div_pos.mpr contraction

private theorem scale_half {M : ℕ} (hm : 529 ≤ M) :
    scale (M/2) ≤ Real.sqrt (1/2 : ℝ) * scale M := by
  have hd : (↑(M/2) : ℝ) * 2 ≤ (M:ℝ) := by exact_mod_cast Nat.div_mul_le_self M 2
  have hs : Real.sqrt (↑(M/2) : ℝ) ≤ Real.sqrt (1/2 : ℝ) * Real.sqrt M := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hl := Real.log_le_log (show (0:ℝ) < ↑(M/2) by exact_mod_cast (show 0<M/2 by omega))
    (show (↑(M/2):ℝ) ≤ M by exact_mod_cast Nat.div_le_self M 2)
  simpa [scale,mul_assoc] using mul_le_mul hs hl (log_nat_nonneg _) (by positivity)

theorem traceLogPrefix_error (M : ℕ) :
    0 ≤ traceLogPrefix M - threeCyclePrefix M ∧
    traceLogPrefix M - threeCyclePrefix M ≤ dyadicFactor * (Real.sqrt M * Real.log M) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rw [traceLogPrefix]
    split
    next hm =>
      obtain ⟨hs0,hs1⟩ := sexticTraceGcd_log_window hm
      obtain ⟨hh0,hh1⟩ := ih (M/2) (by omega)
      have hsqrt : (↑M.sqrt : ℝ) ≤ Real.sqrt M := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact_mod_cast Nat.sqrt_le' M
      have hs2 := hs1.trans (mul_le_mul_of_nonneg_right hsqrt (log_nat_nonneg M))
      have hh2 := hh1.trans (mul_le_mul_of_nonneg_left (scale_half hm) factor_pos.le)
      have hf : (1 - Real.sqrt (1/2 : ℝ)) * dyadicFactor = 1 := by
        exact mul_one_div_cancel contraction.ne'
      have absorb : scale M + dyadicFactor * (Real.sqrt (1/2 : ℝ) * scale M) =
          dyadicFactor * scale M := by
        linear_combination -scale M * hf
      rw [prefix_partition M]
      constructor
      · linarith
      · change _ ≤ dyadicFactor * scale M
        rw [← absorb]
        change _ ≤ scale M at hs2
        linarith only [hs2,hh2]
    next =>
      rw [sub_self]
      exact ⟨le_rfl,mul_nonneg factor_pos.le (mul_nonneg (Real.sqrt_nonneg _) (log_nat_nonneg M))⟩

open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

private theorem cyclePrimes_eq_nonsplit (n : ℕ) :
    threeCyclePrimes n = relativeGoodNonsplitPrimes F23 L23 n := by
  classical
  ext p
  simp only [threeCyclePrimes, mem_filter, mem_primesLE, relativeGoodNonsplitPrimes,
    relativeGoodSplitPrimes, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hle,hp⟩,hz⟩
    have h23 : p ≠ 23 := by
      rintro rfl
      have hpos : 0 < sexticPrimeCodeCount 23 := by
        rw [sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
        decide +kernel
      exact hpos.ne' hz
    have h := discriminant23CubicRootCount_eq_split_indicators hp h23
    rw [← sexticPrimeCodeCount_eq_rootCount hp,hz] at h
    have hd := discriminant23_not_dvd_discr hp h23
    have hg : relativeGoodPrime F23 L23 p := ⟨hp,hd⟩
    by_cases hF : rationalPrimeSplitsCompletely F23 p <;>
      by_cases hL : rationalPrimeSplitsCompletely L23 p <;> simp_all
  · rintro ⟨⟨hle,hg,hF⟩,hL⟩
    have h23 : p≠23 := by
      rintro rfl
      apply hg.2.1
      rw [discriminant23_quadratic_discriminant]
      norm_num
    have h := discriminant23CubicRootCount_eq_split_indicators hg.1 h23
    rw [← sexticPrimeCodeCount_eq_rootCount hg.1] at h
    exact ⟨⟨hle,hg.1⟩,by simpa [hF,hL] using h⟩

private theorem cyclePrimes_eq_range (n : ℕ) :
    threeCyclePrimes n = (range (n+1)).filter (fun p => p.Prime ∧ sexticPrimeCodeCount p=0) := by
  ext p
  simp only [threeCyclePrimes, mem_filter, mem_primesLE, mem_range, Nat.lt_succ_iff]
  tauto

private def cycleFlag (p : ℕ) : ℝ :=
  if p.Prime ∧ sexticPrimeCodeCount p=0 then 1 else 0

open scoped ArithmeticFunction.vonMangoldt

private theorem prefix_vonMangoldt (n : ℕ) :
    (∑ p ∈ range (n+1), Λ p * cycleFlag p) = threeCyclePrefix n := by
  rw [threeCyclePrefix,cyclePrimes_eq_range,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p.Prime ∧ sexticPrimeCodeCount p=0
  · simp [cycleFlag,h,ArithmeticFunction.vonMangoldt_apply_prime h.1]
  · simp [cycleFlag,h]

/-- Abel summation uses the actual two-cutoff weights of the field criterion. -/
def tracePrefixAverage (H : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ range (⌊2*x⌋₊+1),
    (twoCutoffIndexWeight x n-twoCutoffIndexWeight x (n+1))*H n

theorem threeCyclePrefix_average {x : ℝ} (hx : 0≤x) :
    tracePrefixAverage threeCyclePrefix x = classBasePrimeMass x - classCompleteSplitMass x := by
  classical
  have hr : twoCutoffRamp cycleFlag x = tracePrefixAverage threeCyclePrefix x := by
    rw [twoCutoffRamp_eq_prefix_average cycleFlag hx]
    simp only [prefix_vonMangoldt,tracePrefixAverage]
  have hs : twoCutoffRamp cycleFlag x = twoCutoffPrimeMass (threeCyclePrimes ⌊2*x⌋₊) x := by
    rw [twoCutoffRamp_eq_sum cycleFlag hx,twoCutoffPrimeMass,cyclePrimes_eq_range,sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime ∧ sexticPrimeCodeCount p=0
    · simp [cycleFlag,h,ArithmeticFunction.vonMangoldt_apply_prime h.1,mul_comm]
    · simp [cycleFlag,h]
  have hp := sum_filter_add_sum_filter_not (relativeGoodSplitPrimes F23 L23 ⌊2*x⌋₊)
    (fun p => rationalPrimeSplitsCompletely L23 p) (fun p => twoCutoffWeight (x/p)*Real.log p)
  rw [← hr,hs,cyclePrimes_eq_nonsplit]
  unfold classBasePrimeMass classCompleteSplitMass twoCutoffPrimeMass relativeGoodNonsplitPrimes
  linarith only [hp]

open private twoCutoffIndexWeight_terminal sum_weight_differences from TwoCutoffRamp

theorem traceAverage_error {x : ℝ} (hx : 1≤x) :
    let M := ⌊2*x⌋₊
    let gap := tracePrefixAverage traceLogPrefix x - (classBasePrimeMass x - classCompleteSplitMass x)
    0 ≤ gap ∧ gap ≤ (dyadicFactor * (Real.sqrt M * Real.log M)) / 2 := by
  dsimp only
  rw [← threeCyclePrefix_average (by linarith : 0≤x)]
  let M := ⌊2*x⌋₊
  let w := twoCutoffIndexWeight x
  let d := fun n => w n - w (n+1)
  have hd (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (twoCutoffIndexWeight_antitone (by linarith : 0≤x) (Nat.le_succ n))
  have hw : ∑ n ∈ range (M+1), d n = 1/2 := by
    rw [show (∑ n ∈ range (M+1), d n) = w 0 - w (M+1) from sum_weight_differences w (M+1)]
    have hz : w 0 = 1/2 := twoCutoffIndexWeight_of_le hx (by simpa only [Nat.cast_zero] using (zero_le_one.trans hx))
    rw [hz,show w (M+1)=0 from twoCutoffIndexWeight_terminal x,sub_zero]
  unfold tracePrefixAverage
  simp only [← sum_sub_distrib, ← mul_sub]
  constructor
  · exact sum_nonneg (fun n _ => mul_nonneg (hd n) (traceLogPrefix_error n).1)
  · calc
      _ ≤ ∑ n ∈ range (M+1),d n * (dyadicFactor * scale M) := by
        apply sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_left ((traceLogPrefix_error n).2.trans
          (mul_le_mul_of_nonneg_left (scale_mono (Nat.le_of_lt_succ (mem_range.mp hn))) factor_pos.le)) (hd n)
      _ = _ := by rw [← sum_mul,hw]; unfold scale; ring

/-- A one-sided bound on the explicit weighted gcd readings supplies the
existing complete-split mass hypothesis, on the same full cofinal windows. -/
def CofinalTraceAverageUpper : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ>0, ∃ C>0, ∀ U₀ : ℝ, ∃ U≥U₀,
    ∀ u ∈ Set.Icc U ((1+δ)*U),
      tracePrefixAverage traceLogPrefix (Real.exp u) ≤
        (2/3)*classBasePrimeMass (Real.exp u) + C*Real.exp ((1/2+ε)*u)

private theorem completeSplitMassLower_of_traceAverage (hBound : CofinalTraceAverageUpper) :
    CofinalCompleteSplitMassLower := by
  intro ε hε
  obtain ⟨δ,hδ,C,hC,hwin⟩ := hBound ε hε
  refine ⟨δ,hδ,C,hC,fun U₀ => ?_⟩
  obtain ⟨U,hU,hall⟩ := hwin (max U₀ 0)
  refine ⟨U,(le_max_left _ _).trans hU,fun u hu => ?_⟩
  have hu0 : 0≤u := (le_max_right _ _).trans (hU.trans hu.1)
  have h := (traceAverage_error (Real.one_le_exp_iff.mpr hu0)).1
  linarith only [h,hall u hu]

private theorem traceAverage_allowance {ε u : ℝ} (hε : 0<ε) (hu : 0≤u) :
    tracePrefixAverage traceLogPrefix (Real.exp u) -
      (classBasePrimeMass (Real.exp u) - classCompleteSplitMass (Real.exp u)) ≤
      dyadicFactor * (1/ε+1) * Real.exp ((1/2+ε)*u) := by
  let M := ⌊2*Real.exp u⌋₊
  have he := Real.one_le_exp_iff.mpr hu
  have hp : (0:ℝ) < M := by
    exact_mod_cast (Nat.floor_pos.mpr (show 1≤2*Real.exp u by linarith) : 0<M)
  have hM : (M:ℝ) ≤ 2*Real.exp u := Nat.floor_le (by positivity)
  have hpow : Real.exp (u/2)^2 = Real.exp u := by
    rw [sq,← Real.exp_add,show u/2+u/2=u by ring]
  have hs : Real.sqrt M ≤ 2*Real.exp (u/2) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [hpow,Real.exp_pos u]⟩
  have hlog := Real.log_le_log hp hM
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos u).ne',Real.log_exp] at hlog
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hlin : u ≤ (1/ε)*Real.exp (ε*u) := by
    rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ hε]
    linarith only [Real.add_one_le_exp (ε*u)]
  have hplus := Real.one_le_exp_iff.mpr (mul_nonneg hε.le hu)
  have hl : Real.log M ≤ (1/ε+1)*Real.exp (ε*u) := by
    rw [add_mul,one_mul]
    linarith only [hlog,hl2,hlin,hplus]
  have hm := mul_le_mul hs hl (log_nat_nonneg M) (by positivity)
  calc
    _ ≤ dyadicFactor * (Real.sqrt M * Real.log M) / 2 := (traceAverage_error he).2
    _ ≤ dyadicFactor * ((2*Real.exp (u/2))*((1/ε+1)*Real.exp (ε*u))) / 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm factor_pos.le) (by norm_num)
    _ = _ := by rw [show (1/2+ε)*u=u/2+ε*u by ring,Real.exp_add]; ring

/-- The gcd test asks for exactly the previous cofinal prime bound. Its
square-root times logarithm error is absorbable for each positive epsilon. -/
theorem cofinalTraceAverage_iff_completeSplitMass :
    CofinalTraceAverageUpper ↔ CofinalCompleteSplitMassLower := by
  refine ⟨completeSplitMassLower_of_traceAverage,?_⟩
  intro hMass ε hε
  obtain ⟨δ,hδ,C,hC,hwin⟩ := hMass ε hε
  have ha : 0 < dyadicFactor * (1/ε+1) := mul_pos factor_pos (by positivity)
  refine ⟨δ,hδ,C+dyadicFactor*(1/ε+1),by positivity,fun U₀ => ?_⟩
  obtain ⟨U,hU,hall⟩ := hwin (max U₀ 0)
  refine ⟨U,(le_max_left _ _).trans hU,fun u hu => ?_⟩
  have hu0 := (le_max_right _ _).trans (hU.trans hu.1)
  rw [add_mul]
  linarith only [traceAverage_allowance hε hu0,hall u hu]

theorem sexticRH_of_mod23_and_traceAverage
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hBound : CofinalTraceAverageUpper) : DedekindZetaRH L23 :=
  discriminant23RH_of_mod23_and_completeSplitMassLower hD (cofinalTraceAverage_iff_completeSplitMass.mp hBound)

#print axioms traceLogPrefix_error
#print axioms threeCyclePrefix_average
#print axioms traceAverage_error
#print axioms cofinalTraceAverage_iff_completeSplitMass
#print axioms sexticRH_of_mod23_and_traceAverage

end
end SuperZetaResearch.LiuComparison
