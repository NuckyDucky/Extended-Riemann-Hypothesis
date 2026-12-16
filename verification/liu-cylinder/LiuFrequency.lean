import MinimalCompositumClosedWindows

/-! The two-frequency test on the project's actual closed prime cells.
Our half-open log window uses log n < u ≤ log (2n). -/
noncomputable section
namespace FieldTarget.LiuFrequency
open DyadicPrimeWindow MinimalCompositum MeasureTheory Finset
open scoped Classical
open private completelySplitPrimesInCell from DedekindRelativeNonsplitArea

def coefficient (p : ℕ) : ℝ :=
  if p.Prime ∧ rationalPrimeSplitsCompletely CommutatorField p then
    (if rationalPrimeSplitsCompletely Upper p then -16 else 8) * Real.log p
  else 0

theorem cell (m : ℕ) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m =
      ∑ p ∈ cellIndices m, coefficient p := by
  have h8 : Module.finrank ℚ CommutatorField = 8 :=
    commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  rw [relativeNonsplitPrimeCellScore,relativeNonsplitPrimeCellMass,h8,upper_finrank]
  simp only [completelySplitPrimesInCell,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold coefficient
  by_cases hp : p.Prime <;> by_cases hB : rationalPrimeSplitsCompletely CommutatorField p <;>
    by_cases hL : rationalPrimeSplitsCompletely Upper p <;>
      norm_num [hp,hB,hL]
  ring

def g : ℝ → ℝ := logWindow coefficient (1/2)

theorem area {U V : ℝ} (hU : 0 ≤ U) (hV : U ≤ V) :
    closedPrimeArea U V = ∫ u in Set.Icc U V, max (g u) 0 := by
  rw [← positiveArea_eq_closedPrimeArea,funext cell]
  exact positiveAreaCellSum_eq_integral coefficient (by norm_num) hU hV

theorem finite {U V : ℝ} (hU : 0 ≤ U) :
    IntegrableOn g (Set.Icc U V) := by
  let s := range (⌊Real.exp V⌋₊ + 1)
  let M := ∑ n ∈ s, |coefficient n|
  have hM : Continuous (fun _ : ℝ => M) := continuous_const
  refine Integrable.mono' hM.integrableOn_Icc
    (logWindow_measurable coefficient (1/2)).aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Icc).2
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [Real.norm_eq_abs,g,logWindow,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hU.trans hu.1)))).trans ?_
  rw [window_eq_sum coefficient (Real.exp_nonneg _)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  exact (filter_subset _ _).trans (range_mono
    (Nat.succ_le_succ (Nat.floor_mono (Real.exp_le_exp.mpr hu.2))))

def diagonal (U V : ℝ) := ∫ u in Set.Icc U V, g u
def probe (U V : ℝ) (f : ℝ → ℂ) := ∫ u in Set.Icc U V, (g u : ℂ) * f u

theorem twice {U V : ℝ} (hU : 0 ≤ U) (hV : U ≤ V) :
    diagonal U V + (∫ u in Set.Icc U V, |g u|) = 2 * closedPrimeArea U V := by
  have hi : IntegrableOn g (Set.Icc U V) := finite hU
  rw [diagonal,area hU hV,← integral_add hi hi.abs,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  change g u + |g u| = 2 * max (g u) 0
  rcases le_total (g u) 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h]; ring
  · rw [max_eq_left h,abs_of_nonneg h]; ring

theorem bound {U V : ℝ} (hU : 0 ≤ U) (hV : U ≤ V) (f : ℝ → ℂ) (hf : ∀ u, ‖f u‖ = 1) :
    diagonal U V + ‖probe U V f‖ ≤ 2 * closedPrimeArea U V := by
  rw [← twice hU hV]
  apply add_le_add le_rfl
  unfold probe
  apply (norm_integral_le_integral_norm _).trans
  simp [hf,Complex.norm_real,Real.norm_eq_abs]

def rotate (γ u : ℝ) : ℂ := Complex.exp (-(γ*u : ℝ) * Complex.I)

theorem frequency {U V : ℝ} (hU : 0 ≤ U) (hV : U ≤ V) (γ : ℝ) :
    diagonal U V + ‖probe U V (rotate γ)‖ ≤ 2 * closedPrimeArea U V :=
  bound hU hV _ (fun u => by simp [rotate,Complex.norm_exp])

/-- Allowing an observed sign per cell attains the bound exactly. -/
def aligned (u : ℝ) : ℂ := if 0 ≤ g u then 1 else -1

theorem sharp {U V : ℝ} (hU : 0 ≤ U) (hV : U ≤ V) :
    diagonal U V + ‖probe U V aligned‖ = 2 * closedPrimeArea U V := by
  have he : (fun u => (g u : ℂ) * aligned u) = fun u => (↑|g u| : ℂ) := by
    funext u
    unfold aligned
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  rw [probe,he,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun u => abs_nonneg _))]
  exact twice hU hV

/-- One window must work for all probes. For the converse just the sign probe suffices. -/
def Test : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
    ∀ f : ℝ → ℂ, (∀ u, ‖f u‖ = 1) →
    diagonal U ((1+δ)*U) + ‖probe U ((1+δ)*U) f‖ ≤ 2 * Real.exp (κ*U)

theorem criterion : Test ↔ cofinalPrimeAreaExponent = 0 := by
  rw [← cofinalRelativeNonsplitArea_iff_exponent_zero]
  constructor
  · intro ht κ hk hk'
    obtain ⟨δ,hd,h⟩ := ht κ hk hk'
    refine ⟨δ,hd,fun U₀ => ?_⟩
    obtain ⟨U,hlo,hu,hf⟩ := h U₀
    refine ⟨U,hlo,hu,?_⟩
    have hs := hf aligned (fun u => by unfold aligned; split <;> simp)
    rw [sharp hu (by nlinarith [mul_nonneg hd.le hu])] at hs
    rw [positiveArea_eq_closedPrimeArea]
    linarith
  · intro ha κ hk hk'
    obtain ⟨δ,hd,h⟩ := ha κ hk hk'
    refine ⟨δ,hd,fun U₀ => ?_⟩
    obtain ⟨U,hlo,hu,hb⟩ := h U₀
    rw [positiveArea_eq_closedPrimeArea] at hb
    refine ⟨U,hlo,hu,fun f hf => ?_⟩
    exact (bound hu (by nlinarith [mul_nonneg hd.le hu]) f hf).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))

end FieldTarget.LiuFrequency
#print axioms FieldTarget.LiuFrequency.criterion
#print axioms FieldTarget.LiuFrequency.frequency
#print axioms FieldTarget.LiuFrequency.sharp
