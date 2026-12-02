import PrimeHornPrefixEnvelope

/-! Quantifiers and one-sided certificates for the discriminant −23 cylinder. -/
namespace PrimeHorn.PrefixEnvelope

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget Finset MeasureTheory Set
open SuperZetaResearch.LiuComparison
open private true_weight modeled_true_weight from PrimeHornPrefixEnvelope
open private logWindow_eq_pulses from PrimeHornSexticWindow
open private primePulse_integrableOn positivePart_integrableOn from PrimeHornWindowBounds
open scoped Classical

noncomputable section

/-- The log-window width may depend on the exponent, and must work past any start. -/
def AtBudget (A : ℝ → ℝ → ℝ) (κ : ℝ) : Prop :=
  ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, A δ U ≤ Real.exp (κ * U)

def AllBudgets (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → AtBudget A κ

private theorem atBudget_mono {A : ℝ → ℝ → ℝ} {κ κ' : ℝ}
    (h : AtBudget A κ) (hκ : κ ≤ κ') : AtBudget A κ' := by
  obtain ⟨δ, hδ, good⟩ := h
  refine ⟨δ, hδ, fun t => ?_⟩
  obtain ⟨U, hU, hA⟩ := good (max t 0)
  exact ⟨U, (le_max_left _ _).trans hU, hA.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ ((le_max_right _ _).trans hU)))⟩

private theorem atBudget_min {A B : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : AtBudget (fun δ U => min (A δ U) (B δ U)) κ) :
    AtBudget A κ ∨ AtBudget B κ := by
  obtain ⟨δ, hδ, good⟩ := h
  by_cases hA : ∀ t : ℝ, ∃ U ≥ t, A δ U ≤ Real.exp (κ * U)
  · exact Or.inl ⟨δ, hδ, hA⟩
  obtain ⟨tA, htA⟩ := not_forall.mp hA
  refine Or.inr ⟨δ, hδ, fun t => ?_⟩
  obtain ⟨U, hU, hmin⟩ := good (max t tA)
  refine ⟨U, (le_max_left _ _).trans hU, (min_le_iff.mp hmin).resolve_left ?_⟩
  exact fun ha => htA ⟨U, (le_max_right _ _).trans hU, ha⟩

private theorem atBudget_min_of_side {A B : ℝ → ℝ → ℝ} {κ : ℝ}
    (h : AtBudget A κ ∨ AtBudget B κ) : AtBudget (fun δ U => min (A δ U) (B δ U)) κ := by
  rcases h with h | h <;> obtain ⟨δ, hδ, good⟩ := h <;>
    refine ⟨δ, hδ, fun t => ?_⟩ <;> obtain ⟨U, hU, hb⟩ := good t
  · exact ⟨U, hU, (min_le_left _ _).trans hb⟩
  · exact ⟨U, hU, (min_le_right _ _).trans hb⟩

/-- A single side works for all exponents, allowing different cofinal windows. -/
theorem allBudgets_min_iff (A B : ℝ → ℝ → ℝ) :
    AllBudgets (fun δ U => min (A δ U) (B δ U)) ↔ AllBudgets A ∨ AllBudgets B := by
  constructor
  · intro h
    by_cases hA : AllBudgets A
    · exact Or.inl hA
    right
    by_contra hB
    simp only [AllBudgets, not_forall] at hA hB
    obtain ⟨a, ha, ha', hbadA⟩ := hA
    obtain ⟨b, hb, _, hbadB⟩ := hB
    have small := h (min a b) (lt_min ha hb) ((min_le_left _ _).trans_lt ha')
    rcases atBudget_min small with h | h
    · exact hbadA (atBudget_mono h (min_le_left _ _))
    · exact hbadB (atBudget_mono h (min_le_right _ _))
  · intro h κ hk hk'
    exact atBudget_min_of_side (h.imp (fun ha => ha κ hk hk') (fun hb => hb κ hk hk'))

theorem allBudgets_iff_arbitrarily_small (A : ℝ → ℝ → ℝ) :
    AllBudgets A ↔ ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ κ ≤ ε ∧ AtBudget A κ := by
  constructor
  · intro h ε hε
    have hp : 0 < min ε (1/4 : ℝ) := lt_min hε (by norm_num)
    exact ⟨_, hp, min_le_left _ _, h _ hp ((min_le_right _ _).trans_lt (by norm_num))⟩
  · intro h ε hε _
    obtain ⟨κ, _, hκ, hb⟩ := h ε hε
    exact atBudget_mono hb hκ

def positiveVolume := windowPositiveArea exactTraceReading 0
def negativeVolume := windowPositiveArea (fun u => -exactTraceReading u) 0

theorem sextic_cofinal_iff_one_fixed_side :
    CofinalExactTraceArea ↔ AllBudgets positiveVolume ∨ AllBudgets negativeVolume :=
  allBudgets_min_iff _ _

/-- A single exponent already excludes the class-factor zeros to its right.
This implication takes no hypothesis about the quadratic base or Dirichlet zeros. -/
theorem classFold_ne_zero_of_one_sided_budget {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1)
    (h : AtBudget positiveVolume κ ∨ AtBudget negativeVolume κ)
    {w : ℂ} (hw : 1/2 + κ < w.re) : discriminant23CharacterFold w ≠ 0 := by
  obtain ⟨δ, hδ, good⟩ : AtBudget exactTraceSmallerArea κ := atBudget_min_of_side h
  apply discriminant23_classFold_ne_zero_of_cofinal_prime_area hκ hκ' hδ _ hw
  intro t
  obtain ⟨U, hU, hsmall⟩ := good t
  exact ⟨U, hU, (exactTraceSmallerArea_eq δ U) ▸ hsmall⟩

/-- Two sets of weights which differ only through m have identical readings at
every cutoff strictly past 2m. A prime at the left endpoint is still active. -/
theorem logWindow_forgets_prefix (w v : ℕ → ℝ) (m : ℕ) (a u : ℝ)
    (h : ∀ p, m < p → w p = v p) (hu : 2 * (m : ℝ) < Real.exp u) :
    logWindow w a u = logWindow v a u := by
  unfold logWindow
  rw [window_eq_sum w (Real.exp_pos u).le, window_eq_sum v (Real.exp_pos u).le]
  apply congrArg (· * Real.exp (-a * u))
  apply Finset.sum_congr rfl
  intro p hp
  have hl := (mem_filter.mp hp).2.1
  apply h
  exact_mod_cast (show (m : ℝ) < (p : ℝ) by linarith)

private theorem logReading_integrable (weight : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (logWindow weight (1/2)) (Ioc a b) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp b)
  have hi : IntegrableOn (fun u => ∑ p ∈ range N, primePulse (Real.log p)
      (Real.log (2 * (p : ℝ))) (weight p) u) (Ioc a b) :=
    integrable_finsetSum _ fun p _ => primePulse_integrableOn a b _ _ _
  apply hi.congr_fun _ measurableSet_Ioc
  intro u hu
  exact (logWindow_eq_pulses weight ((Real.exp_le_exp.mpr hu.2).trans_lt hN)).symm

private theorem area_mono {g h : ℝ → ℝ} (δ U : ℝ) (hg : Measurable g) (hh : Measurable h)
    (ig : IntegrableOn g (Ioc U ((1+δ)*U))) (ih : IntegrableOn h (Ioc U ((1+δ)*U)))
    (hle : ∀ u, g u ≤ h u) :
    windowPositiveArea g 0 δ U ≤ windowPositiveArea h 0 δ U := by
  simp only [windowPositiveArea, neg_zero, zero_mul, Real.exp_zero, mul_one,
    integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_on (positivePart_integrableOn hg ig) (positivePart_integrableOn hh ih)
    measurableSet_Ioc (fun u _ => max_le_max (hle u) le_rfl)

/-- The prefix m is supplied before the windows are chosen. Beyond m the chosen
side can use any finite certified subset, treating every other eligible prime adversely. -/
def envelopeReading (greenSide : Bool) (m : ℕ) (s : Finset ℕ) : ℝ → ℝ :=
  if greenSide then logWindow (weightUsing m (fun p => p ∈ s)) (1/2)
  else fun u => -logWindow (weightUsing m (fun p => p ∉ s)) (1/2) u

def validMarks (greenSide : Bool) (s : Finset ℕ) : Prop :=
  if greenSide then ∀ p ∈ s, Green p else ∀ p ∈ s, ¬ Green p

/-- Raw log mass in the current prime box, restricted to eligible primes with tag P. -/
def eligibleMass (P : ℕ → Prop) (x : ℝ) : ℝ :=
  window (fun p => if Eligible p ∧ P p then Real.log p else 0) x

/-- Green certificates are measured against one copy of the eligible mass,
and cycle certificates against two. Either earns three times its log mass. -/
theorem marked_reading_eq_deficit (side : Bool) (m : ℕ) (s : Finset ℕ) (u : ℝ) :
    envelopeReading side m s u =
      ((if side then 1 else 2) * eligibleMass (fun _ => True) (Real.exp u) -
        3 * eligibleMass (fun p => if p ≤ m then (if side then Green p else ¬ Green p)
          else p ∈ s) (Real.exp u)) * Real.exp (-(1/2 : ℝ)*u) := by
  let w := weightUsing m (fun p => if side then p ∈ s else p ∉ s)
  have hread : envelopeReading side m s u =
      ((if side then (1 : ℝ) else -1) * window w (Real.exp u)) * Real.exp (-(1/2 : ℝ)*u) := by
    cases side <;> simp [envelopeReading, w, logWindow]
  rw [hread]
  apply congrArg (· * Real.exp (-(1/2 : ℝ)*u))
  unfold eligibleMass
  simp only [window_eq_sum _ (Real.exp_pos u).le, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [w]
  simp only [weightUsing, true_weight p, and_true]
  cases side <;> by_cases hp : p ≤ m <;> by_cases he : Eligible p <;>
    by_cases hg : Green p <;> by_cases hm : p ∈ s <;> simp [hp, he, hg, hm] <;> ring

theorem chosen_side_volume_le (greenSide : Bool) (m : ℕ) (s : Finset ℕ)
    (hs : validMarks greenSide s) (δ U : ℝ) :
    (if greenSide then positiveVolume else negativeVolume) δ U ≤
      windowPositiveArea (envelopeReading greenSide m s) 0 δ U := by
  have hEq := funext exactTraceReading_eq
  cases greenSide
  · change windowPositiveArea (fun u => -exactTraceReading u) 0 δ U ≤
      windowPositiveArea (fun u => -logWindow (weightUsing m (fun p => p ∉ s)) (1/2) u) 0 δ U
    have hle (u : ℝ) := neg_le_neg
      (sextic_envelope_bounds m ∅ s (by simp) hs u).1
    rw [hEq] at hle ⊢
    exact area_mono δ U (logWindow_measurable _ _).neg (logWindow_measurable _ _).neg
      (logReading_integrable ..).neg (logReading_integrable ..).neg hle
  · change windowPositiveArea exactTraceReading 0 δ U ≤
      windowPositiveArea (logWindow (weightUsing m (fun p => p ∈ s)) (1/2)) 0 δ U
    have hle (u : ℝ) := (sextic_envelope_bounds m s ∅ hs (by simp) u).2
    rw [hEq] at hle ⊢
    exact area_mono δ U (logWindow_measurable _ _) (logWindow_measurable _ _)
      (logReading_integrable ..) (logReading_integrable ..) hle

def CofinalMarkedBudget (greenSide : Bool) (m : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, ∃ s : Finset ℕ,
    validMarks greenSide s ∧
    windowPositiveArea (envelopeReading greenSide m s) 0 δ U ≤ Real.exp (κ * U)

/-- On a bounded window the full finite set of true marks of one kind gives
the exact oriented reading. This existential construction uses the actual classes. -/
private theorem complete_finite_marks (side : Bool) (m : ℕ) (b : ℝ) :
    ∃ s : Finset ℕ, validMarks side s ∧ ∀ u ≤ b, envelopeReading side m s u =
      if side then exactTraceReading u else -exactTraceReading u := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp b)
  have agree (f : ℕ → Prop) (hf : ∀ p < N, f p ↔ Green p) {u : ℝ} (hu : u ≤ b) :
      logWindow (weightUsing m f) (1/2) u = exactTraceReading u := by
    have hn := (Real.exp_le_exp.mpr hu).trans_lt hN
    rw [exactTraceReading_eq, ← modeled_true_weight m, logWindow_eq_pulses _ hn,
      logWindow_eq_pulses _ hn]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [weightUsing, hf p (mem_range.mp hp)]
  cases side
  · let s := (range N).filter (fun p => ¬ Green p)
    refine ⟨s, fun p hp => (mem_filter.mp hp).2, fun u hu => ?_⟩
    change -logWindow (weightUsing m (fun p => p ∉ s)) (1/2) u = -exactTraceReading u
    exact congrArg Neg.neg (agree _ (fun p hp => by simp [s, hp]) hu)
  · let s := (range N).filter Green
    refine ⟨s, fun p hp => (mem_filter.mp hp).2, fun u hu => ?_⟩
    exact agree _ (fun p hp => by simp [s, hp]) hu

theorem markedBudget_iff_side (side : Bool) (m : ℕ) :
    CofinalMarkedBudget side m ↔ AllBudgets (if side then positiveVolume else negativeVolume) := by
  constructor
  · intro h κ hκ hκ'
    obtain ⟨δ, hδ, good⟩ := h κ hκ hκ'
    refine ⟨δ, hδ, fun t => ?_⟩
    obtain ⟨U, hU, s, hvalid, hsize⟩ := good t
    exact ⟨U, hU, (chosen_side_volume_le side m s hvalid δ U).trans hsize⟩
  · intro h κ hκ hκ'
    obtain ⟨δ, hδ, good⟩ := h κ hκ hκ'
    refine ⟨δ, hδ, fun t => ?_⟩
    obtain ⟨U, hU, hsize⟩ := good t
    obtain ⟨s, hs, heq⟩ := complete_finite_marks side m ((1+δ)*U)
    refine ⟨U, hU, s, hs, ?_⟩
    have heqArea : windowPositiveArea (envelopeReading side m s) 0 δ U =
        windowPositiveArea (fun u => if side then exactTraceReading u else -exactTraceReading u)
          0 δ U := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      change max (envelopeReading side m s u) 0 * _ =
        max (if side then exactTraceReading u else -exactTraceReading u) 0 * _
      rw [heq u hu.2]
    rw [heqArea]
    cases side <;> exact hsize

/-- For any fixed prefix, one class of finite certificates is exactly sufficient
as a reformulation of the sextic area premise. The late bound itself is an input. -/
theorem sextic_cofinal_iff_one_class_of_marks (m : ℕ) :
    CofinalExactTraceArea ↔ CofinalMarkedBudget true m ∨ CofinalMarkedBudget false m := by
  rw [markedBudget_iff_side, markedBudget_iff_side]
  exact sextic_cofinal_iff_one_fixed_side

theorem cofinalArea_of_one_marked_side (side : Bool) (m : ℕ)
    (h : CofinalMarkedBudget side m) : CofinalExactTraceArea := by
  have hs := (markedBudget_iff_side side m).mp h
  apply sextic_cofinal_iff_one_fixed_side.mpr
  cases side
  · exact Or.inr hs
  · exact Or.inl hs

theorem sexticRH_of_base_and_one_marked_side
    (hBase : DedekindZetaRH (discriminant23QuadraticSubfield : Type))
    (side : Bool) (m : ℕ) (h : CofinalMarkedBudget side m) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply discriminant23_dedekindRH_of_cofinal_prime_areas hBase
  simpa only [CofinalExactTraceArea, exactTraceSmallerArea_eq] using
    cofinalArea_of_one_marked_side side m h

theorem sexticRH_of_mod23_and_one_marked_side
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (side : Bool) (m : ℕ) (h : CofinalMarkedBudget side m) :
    DedekindZetaRH Discriminant23GaloisField :=
  sexticRH_of_mod23_and_exactTraceArea hD (cofinalArea_of_one_marked_side side m h)

end
end PrimeHorn.PrefixEnvelope

#print axioms PrimeHorn.PrefixEnvelope.allBudgets_min_iff
#print axioms PrimeHorn.PrefixEnvelope.allBudgets_iff_arbitrarily_small
#print axioms PrimeHorn.PrefixEnvelope.sextic_cofinal_iff_one_fixed_side
#print axioms PrimeHorn.PrefixEnvelope.classFold_ne_zero_of_one_sided_budget
#print axioms PrimeHorn.PrefixEnvelope.logWindow_forgets_prefix
#print axioms PrimeHorn.PrefixEnvelope.marked_reading_eq_deficit
#print axioms PrimeHorn.PrefixEnvelope.chosen_side_volume_le
#print axioms PrimeHorn.PrefixEnvelope.markedBudget_iff_side
#print axioms PrimeHorn.PrefixEnvelope.sextic_cofinal_iff_one_class_of_marks
#print axioms PrimeHorn.PrefixEnvelope.cofinalArea_of_one_marked_side
#print axioms PrimeHorn.PrefixEnvelope.sexticRH_of_base_and_one_marked_side
#print axioms PrimeHorn.PrefixEnvelope.sexticRH_of_mod23_and_one_marked_side
