import GaussianDirichletVerticalGrowth
import RationalPrimePowers
import RationalShortPerron

namespace CylinderBand.Mellin

open AlpogeSuperZeta ArithmeticFunction Complex DirichletCharacter SuperZetaResearch.RationalShortPerron
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

def dirichletTwist (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  χ (n : ZMod N) * (vonMangoldt n : ℂ)

def pairedTwist (χ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  dirichletTwist (1 : DirichletCharacter ℂ N) + (if χ = 1 then 0 else dirichletTwist χ)

def pairedPrimeCoefficients (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  ⟨RationalPrimePowers.primeCoefficients (pairedTwist χ),
    Set.indicator_of_notMem (show 0 ∉ {n : ℕ | n.Prime} from Nat.not_prime_zero) _⟩

def pairedRegular (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  -logDeriv (regularDirichlet (1 : DirichletCharacter ℂ N)) z +
    (if χ = 1 then 0 else -logDeriv (regularDirichlet χ) z) -
    RationalPrimePowers.correction (pairedTwist χ) z

theorem dirichletTwist_series (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    LSeries (dirichletTwist χ) z = -logDeriv (LFunction χ) z := by
  rw [logDeriv_apply, ← neg_div, deriv_LFunction_eq_deriv_LSeries χ hz, LFunction_eq_LSeries χ hz]
  exact LSeries_twist_vonMangoldt_eq χ hz

theorem pairedTwist_supported (χ : DirichletCharacter ℂ N) (n : ℕ) (hn : ¬ IsPrimePow n) :
    pairedTwist χ n = 0 := by
  by_cases hχ : χ = 1 <;> simp [pairedTwist, dirichletTwist, hχ, vonMangoldt_eq_zero_iff.mpr hn]

omit [NeZero N] in
theorem dirichletTwist_primePower_norm (χ : DirichletCharacter ℂ N) (p : ℕ) (hp : p.Prime)
    (k : ℕ) (hk : 2 ≤ k) : ‖dirichletTwist χ (p^k)‖ ≤ Real.log p := by
  rw [dirichletTwist, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
  have hlog := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ) ≤ p)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one ((p^k : ℕ) : ZMod N)) hlog

theorem pairedTwist_primePower_norm (χ : DirichletCharacter ℂ N) (p : ℕ) (hp : p.Prime)
    (k : ℕ) (hk : 2 ≤ k) : ‖pairedTwist χ (p^k)‖ ≤ 2 * Real.log p := by
  by_cases hχ : χ = 1
  · simp only [pairedTwist, ite_eq_left hχ, add_zero]
    have h := dirichletTwist_primePower_norm (1 : DirichletCharacter ℂ N) p hp k hk
    linarith only [h, norm_nonneg (dirichletTwist (1 : DirichletCharacter ℂ N) (p^k))]
  · simp only [pairedTwist, ite_eq_right hχ, Pi.add_apply]
    exact (norm_add_le _ _).trans (by
      linarith only [dirichletTwist_primePower_norm (1 : DirichletCharacter ℂ N) p hp k hk,
        dirichletTwist_primePower_norm χ p hp k hk])

theorem pairedTwist_hasSum (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (pairedTwist χ) z
      (-logDeriv (regularDirichlet (1 : DirichletCharacter ℂ N)) z +
        (if χ = 1 then 0 else -logDeriv (regularDirichlet χ) z) + 1 / (z - 1)) := by
  have h₀ : LSeriesSummable (dirichletTwist (1 : DirichletCharacter ℂ N)) z :=
    LSeriesSummable_twist_vonMangoldt _ hz
  have hχs : LSeriesSummable (dirichletTwist χ) z := LSeriesSummable_twist_vonMangoldt _ hz
  by_cases hχ : χ = 1
  · simp only [pairedTwist, ite_eq_left hχ, add_zero]
    have h := h₀.LSeriesHasSum
    rw [dirichletTwist_series _ hz, dirichlet_neg_logDeriv_eq_regular _ hz, ite_eq_left rfl] at h
    simpa only [one_div] using h
  · simp only [pairedTwist, ite_eq_right hχ]
    have h := (h₀.add hχs).LSeriesHasSum
    rw [LSeries_add h₀ hχs, dirichletTwist_series _ hz, dirichletTwist_series _ hz,
      dirichlet_neg_logDeriv_eq_regular _ hz, dirichlet_neg_logDeriv_eq_regular _ hz,
      ite_eq_left rfl, ite_eq_right hχ, add_zero] at h
    convert h using 1
    rw [one_div]
    ring

theorem pairedPrime_hasSum (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (pairedPrimeCoefficients χ) z (pairedRegular χ z + 1 / (z - 1)) := by
  have hp := RationalPrimePowers.prime_hasSum_sub_correction (C := 2)
    (by norm_num) (pairedTwist_primePower_norm χ) (pairedTwist_supported χ)
    (by linarith : 1/2 < z.re) (pairedTwist_hasSum χ hz)
  change LSeriesHasSum (RationalPrimePowers.primeCoefficients (pairedTwist χ)) z _
  convert hp using 1
  unfold pairedRegular
  ring

theorem pairedCorrection_bound (χ : DirichletCharacter ℂ N) {a : ℝ} (ha : 1/2 < a) :
    ∃ B ≥ 0, ∀ z : ℂ, a ≤ z.re → ‖RationalPrimePowers.correction (pairedTwist χ) z‖ ≤ B := by
  let b := RationalPrimePowers.higherCoefficients (pairedTwist χ)
  have hSum {z : ℂ} (hz : 1/2 < z.re) : Summable (fun n => ‖LSeries.term b z n‖) :=
    RationalPrimePowers.correction_summable_norm (C := 2) (by norm_num)
      (pairedTwist_primePower_norm χ) hz
  have haSum := hSum (z := (a : ℂ)) (by simpa only [ofReal_re] using ha)
  refine ⟨∑' n, ‖LSeries.term b (a : ℂ) n‖, tsum_nonneg fun n => norm_nonneg _, fun z hz => ?_⟩
  have hzSum := hSum (ha.trans_le hz)
  change ‖∑' n, LSeries.term b z n‖ ≤ _
  refine (norm_tsum_le_tsum_norm hzSum).trans (hzSum.tsum_le_tsum ?_ haSum)
  intro n
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero, norm_zero, le_refl]
  simp only [LSeries.norm_term_eq, ite_eq_right hn, ofReal_re]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact div_le_div_of_nonneg_left (norm_nonneg _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _) (Real.rpow_le_rpow_of_exponent_le hn₁ hz)

theorem pairedPrime_analytic (hDir : DirichletLZerosOnLine) (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1/2 < z.re) : AnalyticAt ℂ (pairedRegular χ) z := by
  have hChar (ψ : DirichletCharacter ℂ N) :
      AnalyticAt ℂ (fun w => -logDeriv (regularDirichlet ψ) w) z := by
    have hA := (regularDirichlet_differentiable ψ).analyticAt z
    exact (hA.deriv.div hA (regularDirichlet_ne_zero hDir ψ hz)).neg
  have hc := RationalPrimePowers.correction_analyticOnNhd (C := 2) (by norm_num)
    (pairedTwist_primePower_norm χ) z hz
  by_cases hχ : χ = 1
  · have he : pairedRegular χ = (fun w => -logDeriv (regularDirichlet (1 : DirichletCharacter ℂ N)) w) -
        RationalPrimePowers.correction (pairedTwist χ) := by
      funext w
      simp [pairedRegular, hχ]
    rw [he]
    exact (hChar 1).sub hc
  · have he : pairedRegular χ = ((fun w => -logDeriv (regularDirichlet (1 : DirichletCharacter ℂ N)) w) +
        (fun w => -logDeriv (regularDirichlet χ) w)) - RationalPrimePowers.correction (pairedTwist χ) := by
      funext w
      simp [pairedRegular, hχ]
    rw [he]
    exact ((hChar 1).add (hChar χ)).sub hc

theorem pairedPrime_logBound (hDir : DirichletLZerosOnLine) (χ : DirichletCharacter ℂ N)
    {a : ℝ} (ha : 1/2 < a) (ha₁ : a ≤ 1) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ 3/2 →
      ‖pairedRegular χ z‖ ≤ C * (1 + Real.log (1 + |z.im|)) := by
  obtain ⟨A, hA, hLog⟩ := rationalDirichlet_logDeriv_critical_strip hDir N ha ha₁
  obtain ⟨B, hB, hCorrection⟩ := pairedCorrection_bound χ ha
  refine ⟨2*A+B, by positivity, fun z hl hr => ?_⟩
  let G := 1 + Real.log (1 + |z.im|)
  have hG : 1 ≤ G := by
    dsimp only [G]
    linarith only [Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg z.im))]
  have hR : z.re ≤ 4-a := by linarith only [hr, ha₁]
  have h₀ : ‖-logDeriv (regularDirichlet (1 : DirichletCharacter ℂ N)) z‖ ≤ A*G := by
    rw [norm_neg]
    exact hLog _ z hl hR
  have hχ : ‖(if χ = 1 then 0 else -logDeriv (regularDirichlet χ) z)‖ ≤ A*G := by
    split
    · rw [norm_zero]
      exact mul_nonneg hA.le (zero_le_one.trans hG)
    · rw [norm_neg]
      exact hLog χ z hl hR
  unfold pairedRegular
  calc
    _ ≤ (‖-logDeriv (regularDirichlet (1 : DirichletCharacter ℂ N)) z‖ +
          ‖(if χ = 1 then 0 else -logDeriv (regularDirichlet χ) z)‖) +
          ‖RationalPrimePowers.correction (pairedTwist χ) z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ A*G + A*G + B := add_le_add (add_le_add h₀ hχ) (hCorrection z hl)
    _ ≤ (2*A+B)*G := by nlinarith only [mul_le_mul_of_nonneg_left hG hB]

theorem pairedPrime_pole (hDir : DirichletLZerosOnLine) (χ : DirichletCharacter ℂ N) :
    PerronPole (pairedPrimeCoefficients χ) (pairedRegular χ) :=
  ⟨fun _ hz => (pairedPrime_hasSum χ hz).LSeriesSummable,
    fun _ hz => (pairedPrime_hasSum χ hz).LSeries_eq,
    fun _ hz => pairedPrime_analytic hDir χ hz,
    fun _ ha ha₁ => pairedPrime_logBound hDir χ ha ha₁⟩

def strictPrimePrefix (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, χ (n : ZMod N) * (Real.log n : ℂ)

theorem pairedStrictPrefix_eq (χ : DirichletCharacter ℂ N) (x : ℝ) :
    rationalStrictPrefix (pairedPrimeCoefficients χ) x =
      strictPrimePrefix (1 : DirichletCharacter ℂ N) x +
        (if χ = 1 then 0 else strictPrimePrefix χ x) := by
  have hprime : rationalStrictPrefix (pairedPrimeCoefficients χ) x =
      ∑ n ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, pairedTwist χ n := by
    rw [rationalStrictPrefix, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    change RationalPrimePowers.primeCoefficients (pairedTwist χ) n = _
    by_cases hn : n.Prime
    · rw [ite_eq_left hn]
      exact Set.indicator_of_mem hn _
    · rw [ite_eq_right hn]
      exact Set.indicator_of_notMem hn _
  rw [hprime]
  by_cases hχ : χ = 1
  · simp only [pairedTwist, ite_eq_left hχ, add_zero, dirichletTwist]
    unfold strictPrimePrefix
    exact Finset.sum_congr rfl fun n hn => by rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
  · simp only [pairedTwist, ite_eq_right hχ, Pi.add_apply, Finset.sum_add_distrib, dirichletTwist]
    unfold strictPrimePrefix
    congr 1
    all_goals
      exact Finset.sum_congr rfl fun n hn => by rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]

/-- A common sharp prefix estimate for every character at each fixed modulus. -/
theorem dirichlet_prime_prefix_main_term (hDir : DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 1/2 < t) (ht₁ : t < 1) :
    ∃ C ≥ 0, ∀ x ≥ (2 : ℝ),
      ‖(∑ n ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, χ (n : ZMod N) * (Real.log n : ℂ)) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤ C*x^t := by
  change ∃ C ≥ 0, ∀ x ≥ (2 : ℝ),
    ‖strictPrimePrefix χ x - (if χ = 1 then (x : ℂ) else 0)‖ ≤ C*x^t
  obtain ⟨A, hA, hPrincipal⟩ :=
    strictPrefix_main_term (pairedPrime_pole hDir (1 : DirichletCharacter ℂ N)) ht ht₁
  have h₀ (x : ℝ) (hx : 2 ≤ x) :
      ‖strictPrimePrefix (1 : DirichletCharacter ℂ N) x - (x : ℂ)‖ ≤ A*x^t := by
    simpa only [pairedStrictPrefix_eq, ite_eq_left rfl, ite_true, add_zero] using hPrincipal x hx
  by_cases hχ : χ = 1
  · subst χ
    exact ⟨A, hA, fun x hx => by simpa only [ite_eq_left rfl, ite_true] using h₀ x hx⟩
  · obtain ⟨B, hB, hPair⟩ := strictPrefix_main_term (pairedPrime_pole hDir χ) ht ht₁
    refine ⟨B+A, add_nonneg hB hA, fun x hx => ?_⟩
    have hb :
        ‖strictPrimePrefix (1 : DirichletCharacter ℂ N) x + strictPrimePrefix χ x - (x : ℂ)‖
          ≤ B*x^t := by
      simpa only [pairedStrictPrefix_eq, ite_eq_right hχ] using hPair x hx
    rw [ite_eq_right hχ, sub_zero, show strictPrimePrefix χ x =
      (strictPrimePrefix (1 : DirichletCharacter ℂ N) x + strictPrimePrefix χ x - (x : ℂ)) -
        (strictPrimePrefix (1 : DirichletCharacter ℂ N) x - (x : ℂ)) by ring]
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hb (h₀ x hx))

end
end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.dirichletTwist_series
#print axioms CylinderBand.Mellin.pairedTwist_supported
#print axioms CylinderBand.Mellin.dirichletTwist_primePower_norm
#print axioms CylinderBand.Mellin.pairedTwist_primePower_norm
#print axioms CylinderBand.Mellin.pairedTwist_hasSum
#print axioms CylinderBand.Mellin.pairedPrime_hasSum
#print axioms CylinderBand.Mellin.pairedCorrection_bound
#print axioms CylinderBand.Mellin.pairedPrime_analytic
#print axioms CylinderBand.Mellin.pairedPrime_logBound
#print axioms CylinderBand.Mellin.pairedPrime_pole
#print axioms CylinderBand.Mellin.pairedStrictPrefix_eq
#print axioms CylinderBand.Mellin.dirichlet_prime_prefix_main_term
