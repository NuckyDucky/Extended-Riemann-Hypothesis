import SuperZeta.CylinderWindowStability
import SexticCylinderRotation
import PrimeHornOrderedPath
import PrimeHornCrossings

namespace PrimeHorn.SexticRotation
noncomputable section
open Set MeasureTheory Filter FieldTarget SuperZeta.CylinderWindowStability
open SuperZetaResearch.LiuComparison SuperZetaResearch.Discriminant23SplitMass
open ArtinPrimitiveRootsConjecture
open private exactTrace_eq_pulses from PrimeHornSexticWindow
open private standardTrace_abs_le_two from PrimeHornCrossings

/-- The recorded coefficient is 0, -2 log p, or log p. This also covers
all the integers at which the prime-only series has coefficient zero. -/
theorem actual_weight_bound (p : ℕ) :
    |discriminant23PrimeLogWeight p| ≤ 2*Real.log p := by
  have hl : 0 ≤ Real.log p := by
    cases p with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  let places : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  rw [← sextic_path_weight places p, pathLogWeight]
  split
  · rw [abs_mul, abs_neg, abs_of_nonneg hl, ← Int.cast_abs]
    apply mul_le_mul_of_nonneg_right _ hl
    exact_mod_cast standardTrace_abs_le_two _
  · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hl

private def included (V : ℝ) := Finset.range (⌊Real.exp V⌋₊+1)

/-- Every prime capable of contributing through the upper endpoint is
included. Each individual pulse is clipped by the actual integration window. -/
def markedVolume (m : ℕ → ℝ) (δ U : ℝ) : ℝ :=
  let V := (1+δ)*U
  smaller (score (included V) (fun p => discriminant23PrimeLogWeight p*m p)) U V

theorem actual_volume_eq (δ U : ℝ) :
    smaller (score (included ((1+δ)*U)) discriminant23PrimeLogWeight) U ((1+δ)*U) =
    sexticSmallerDiskVolume δ U := by
  let V := (1+δ)*U
  have hN : Real.exp V < ((⌊Real.exp V⌋₊+1:ℕ):ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have same (u : ℝ) (hu : u ≤ V) :
      score (included V) discriminant23PrimeLogWeight u = exactTraceReading u := by
    rw [score_eq_pulses]
    exact (exactTrace_eq_pulses hu hN).symm
  have hn : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  rw [smaller, sexticSmallerDiskVolume, signed_disk_volume_eq sextic_reading_measurable,
    signed_disk_volume_eq hn, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro u hu
  · exact congrArg (fun z : ℝ => max z 0) (same u hu.2)
  · exact congrArg (fun z : ℝ => max (-z) 0) (same u hu.2)

/-- The spire pin proves this mark condition for the real part of the relative
rotation of the nearest recovered root. No prime-counting assumption appears. -/
theorem actual_marked_volume_error (h : ℝ) (m : ℕ → ℝ)
    (hm : ∀ p : ℕ, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)))
    (δ U : ℝ) (hδ : 0 ≤ δ) (hU : 0 ≤ U) (hl : 4*Real.pi ≤ Real.exp U) :
    |markedVolume m δ U - sexticSmallerDiskVolume δ U| ≤
      32*Real.pi*|h| * (U+2)*Real.exp (-(1/2:ℝ)*U) := by
  rw [← actual_volume_eq]
  exact window_stability _ _ m h U _ (fun p _ => actual_weight_bound p) (fun p _ => hm p)
    hl (by nlinarith [mul_nonneg hδ hU])

def CofinalMarkedVolumes (m : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    markedVolume m δ U ≤ Real.exp (κ*U)

private theorem cofinal_transfer (F G : ℝ → ℝ → ℝ)
    (H : ∃ u₁ : ℝ, ∀ U ≥ u₁, ∀ δ > 0, G δ U ≤ F δ U + 1)
    (hf : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ u₀ : ℝ, ∃ U ≥ u₀, F δ U ≤ Real.exp (κ*U)) :
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ u₀ : ℝ, ∃ U ≥ u₀, G δ U ≤ Real.exp (κ*U) := by
  obtain ⟨u₁,hh⟩ := H
  intro κ hk hk'
  have hk2 : 0 < κ/2 := by linarith
  obtain ⟨δ,hδ,showU⟩ := hf (κ/2) hk2 (by linarith)
  refine ⟨δ,hδ,fun t => ?_⟩
  obtain ⟨U,hU,hfU⟩ := showU (max (max t u₁) (1/(κ/2)))
  have H₁ := (le_max_left (max t u₁) _).trans hU
  have H₂ := (le_max_right (max t u₁) _).trans hU
  have hg := hh U ((le_max_right t u₁).trans H₁) δ hδ
  have hbig : 1 ≤ κ/2*U := by simpa [mul_comm] using (div_le_iff₀ hk2).mp H₂
  have he : 2 ≤ Real.exp (κ/2*U) := by linarith [Real.add_one_le_exp (κ/2*U)]
  refine ⟨U,(le_max_left t u₁).trans H₁,?_⟩
  calc G δ U ≤ Real.exp (κ/2*U)+1 := by linarith
       _ ≤ Real.exp (κ/2*U)*Real.exp (κ/2*U) := by nlinarith [sq_nonneg (Real.exp (κ/2*U)-1)]
       _ = Real.exp (κ*U) := by rw [← Real.exp_add]; congr 1; ring

theorem cofinal_marked_iff (h : ℝ) (m : ℕ → ℝ)
    (hm : ∀ p : ℕ, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi))) :
    CofinalMarkedVolumes m ↔ CofinalSexticVolumes := by
  have h₁ := (error_tends_to_zero h).eventually_lt_const (by norm_num : (0:ℝ)<1)
  have h₂ := Real.tendsto_exp_atTop.eventually_ge_atTop (4*Real.pi)
  obtain ⟨t, ht⟩ := eventually_atTop.1 ((h₁.and h₂).and (eventually_ge_atTop (0:ℝ)))
  have near (U : ℝ) (hU : t ≤ U) (δ : ℝ) (hδ : 0 < δ) :
      |markedVolume m δ U - sexticSmallerDiskVolume δ U| ≤ 1 := by
    obtain ⟨⟨small,large⟩,pos⟩ := ht U hU
    exact (actual_marked_volume_error h m hm δ U hδ.le pos large).trans small.le
  constructor
  · apply cofinal_transfer (markedVolume m) sexticSmallerDiskVolume
    exact ⟨t,fun U hU δ hd => by linarith [(abs_le.mp (near U hU δ hd)).1]⟩
  · apply cofinal_transfer sexticSmallerDiskVolume (markedVolume m)
    exact ⟨t,fun U hU δ hd => by linarith [(abs_le.mp (near U hU δ hd)).2]⟩

/-- The only counting input is the cofinal bound for the marked volumes;
the rational Dirichlet input comes from its linked proof on this pin. -/
theorem sexticRH_of_marked_volumes (h : ℝ) (m : ℕ → ℝ)
    (hm : ∀ p : ℕ, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)))
    (budget : CofinalMarkedVolumes m) : DedekindZetaRH Discriminant23GaloisField :=
  sextic_rh_of_cofinal_volumes ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
    ((cofinal_marked_iff h m hm).mp budget)

/-- If the sextic critical-line statement fails, a single positive exponent
works for every relative window width. Beyond a width-dependent starting
point, the prime volume computed with the marks exceeds the exponential bound. -/
theorem eventual_marked_excess_of_rh_failure (h : ℝ) (m : ℕ → ℝ)
    (hm : ∀ p : ℕ, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)))
    (hoff : ¬ DedekindZetaRH Discriminant23GaloisField) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > 0, ∃ U₀ : ℝ, ∀ U ≥ U₀,
      Real.exp (κ*U) < markedVolume m δ U := by
  classical
  have hbudget : ¬ CofinalMarkedVolumes m :=
    fun budget => hoff (sexticRH_of_marked_volumes h m hm budget)
  unfold CofinalMarkedVolumes at hbudget
  push Not at hbudget
  exact hbudget

end
end PrimeHorn.SexticRotation
#print axioms PrimeHorn.SexticRotation.actual_weight_bound
#print axioms PrimeHorn.SexticRotation.actual_volume_eq
#print axioms PrimeHorn.SexticRotation.actual_marked_volume_error
#print axioms PrimeHorn.SexticRotation.cofinal_marked_iff
#print axioms PrimeHorn.SexticRotation.sexticRH_of_marked_volumes
#print axioms PrimeHorn.SexticRotation.eventual_marked_excess_of_rh_failure
