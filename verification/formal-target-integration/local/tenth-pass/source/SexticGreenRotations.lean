import SuperZeta.CylinderAdaptiveProjection
import PrimeHornAllRanks
import SexticRootWindow
import SexticRootWindowAnalyticBridge
import CompactDirichletFieldLink

namespace PrimeHorn.SexticRotation
noncomputable section
open Filter Finset FieldTarget SuperZeta.CylinderPhase SuperZeta.CylinderWindowStability
open SuperZetaResearch.LiuComparison
open ArtinPrimitiveRootsConjecture
open scoped Classical

/-- The mark before the first green uses index zero. After a green at p
the mark uses p until the next actual completely split prime. -/
def lastGreen (P : PlaceChoices) (p : ℕ) : ℕ :=
  ((range (p+1)).filter (AllRanks.greenStep P)).sup id

theorem lastGreen_le (P : PlaceChoices) (p : ℕ) : lastGreen P p ≤ p := by
  apply Finset.sup_le
  intro n hn
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)

theorem green_resets_shift (P : PlaceChoices) {p : ℕ} (hp : AllRanks.greenStep P p) :
    lastGreen P p = p := by
  apply le_antisymm (lastGreen_le P p)
  exact Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr p.lt_succ_self,hp⟩)

theorem non_green_keeps_shift (P : PlaceChoices) (p : ℕ) (hn : ¬ AllRanks.greenStep P (p+1)) :
    lastGreen P (p+1) = lastGreen P p := by
  unfold lastGreen
  rw [range_add_one, filter_insert, ite_eq_right hn]

/-- v is the log radius. The spectral pin supplies v(p) from the Mellin
readings and proves the radius inequality in adaptive_root_marks. -/
def blockMarks (P : PlaceChoices) (v : ℕ → ℝ) (h : ℕ → ℝ) (p : ℕ) :=
  projection (Real.log p) (h (lastGreen P p)) (v p)

theorem block_marks_bound (P : PlaceChoices) (v h : ℕ → ℝ)
    (hv : ∀ p : ℕ, Real.pi < (p:ℝ) → |v p - Real.log p| ≤ Real.pi/((p:ℝ)-Real.pi))
    (hh : ∀ g : ℕ, (h g)^2 ≤ g) (p : ℕ) (hp : Real.pi < (p:ℝ)) :
    |blockMarks P v h p - 1| ≤ (2*|2*Real.pi|)*(Real.pi/((p:ℝ)-Real.pi)) := by
  apply projection_adaptive_bound hp _ (hv p hp)
  exact (hh _).trans (Nat.cast_le.mpr (lastGreen_le P p))

theorem green_rotation_window_error (P : PlaceChoices) (v h : ℕ → ℝ)
    (hv : ∀ p : ℕ, Real.pi < (p:ℝ) → |v p - Real.log p| ≤ Real.pi/((p:ℝ)-Real.pi))
    (hh : ∀ g : ℕ, (h g)^2 ≤ g) (δ U : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U)
    (hl : 4*Real.pi ≤ Real.exp U) :
    |markedVolume (blockMarks P v h) δ U - sexticSmallerDiskVolume δ U| ≤
      64*Real.pi^2*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  convert actual_marked_volume_error (2*Real.pi) _ (block_marks_bound P v h hv hh)
    δ U hd hU hl using 1
  rw [abs_of_pos (by positivity : 0 < 2*Real.pi)]
  ring

/-- A different shift schedule can be selected after each candidate window
is known. The positive relative width is still chosen before its lower end. -/
def CofinalChoiceOfGreenRotations (P : PlaceChoices) (v : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    ∃ h : ℕ → ℝ, (∀ g : ℕ, (h g)^2 ≤ g) ∧
      markedVolume (blockMarks P v h) δ U ≤ Real.exp (κ*U)

theorem adaptive_green_iff (P : PlaceChoices) (v : ℕ → ℝ)
    (hv : ∀ p : ℕ, Real.pi < (p:ℝ) → |v p - Real.log p| ≤ Real.pi/((p:ℝ)-Real.pi)) :
    CofinalChoiceOfGreenRotations P v ↔ CofinalSexticVolumes := by
  constructor
  · intro good κ hk hk'
    have hk2 : 0 < κ/2 := by linarith
    obtain ⟨δ,hd,chooseWindow⟩ := good (κ/2) hk2 (by linarith)
    have h₁ := (error_tends_to_zero (2*Real.pi)).eventually_lt_const (by norm_num : (0:ℝ)<1)
    have h₂ := Real.tendsto_exp_atTop.eventually_ge_atTop (4*Real.pi)
    obtain ⟨start,hs⟩ := eventually_atTop.1 ((h₁.and h₂).and (eventually_ge_atTop (0:ℝ)))
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hu,h,cap,small⟩ := chooseWindow (max (max t start) (1/(κ/2)))
    have low := (le_max_left (max t start) _).trans hu
    obtain ⟨⟨err,bigX⟩,hU⟩ := hs U ((le_max_right t start).trans low)
    have band := (actual_marked_volume_error (2*Real.pi) _ (block_marks_bound P v h hv cap)
      δ U hd.le hU bigX).trans err.le
    have big : 1 ≤ κ/2*U := by
      simpa [mul_comm] using (div_le_iff₀ hk2).mp ((le_max_right (max t start) _).trans hu)
    have two : 2 ≤ Real.exp (κ/2*U) := by linarith [Real.add_one_le_exp (κ/2*U)]
    refine ⟨U,(le_max_left t start).trans low,?_⟩
    calc _ ≤ Real.exp (κ/2*U)+1 := by linarith [(abs_le.mp band).1]
         _ ≤ Real.exp (κ/2*U)*Real.exp (κ/2*U) := by nlinarith [sq_nonneg (Real.exp (κ/2*U)-1)]
         _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · intro budget
    let h : ℕ → ℝ := fun g => if g=0 then 0 else 1
    have cap (g : ℕ) : (h g)^2 ≤ g := by
      cases g <;> simp [h]
    have fixed := (cofinal_marked_iff (2*Real.pi) _ (block_marks_bound P v h hv cap)).2 budget
    intro κ hk hk'
    obtain ⟨δ,hd,good⟩ := fixed κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hu,small⟩ := good t
    exact ⟨U,hu,h,cap,small⟩

/-- One threshold works simultaneously against every permitted block schedule. -/
theorem zero_forces_all_green_rotations (P : PlaceChoices) (v : ℕ → ℝ)
    (hv : ∀ p : ℕ, Real.pi < (p:ℝ) → |v p - Real.log p| ≤ Real.pi/((p:ℝ)-Real.pi))
    (hoff : ¬ DedekindZetaRH Discriminant23GaloisField) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > 0, ∃ t : ℝ, ∀ U ≥ t, ∀ h : ℕ → ℝ,
      (∀ g : ℕ, (h g)^2 ≤ g) →
      Real.exp (κ*U) < markedVolume (blockMarks P v h) δ U := by
  classical
  have noBudget : ¬ CofinalChoiceOfGreenRotations P v := fun budget => hoff
    (sextic_rh_of_cofinal_volumes ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
      ((adaptive_green_iff P v hv).1 budget))
  unfold CofinalChoiceOfGreenRotations at noBudget
  push Not at noBudget
  exact noBudget

end
end PrimeHorn.SexticRotation

#print axioms PrimeHorn.SexticRotation.lastGreen_le
#print axioms PrimeHorn.SexticRotation.green_resets_shift
#print axioms PrimeHorn.SexticRotation.non_green_keeps_shift
#print axioms PrimeHorn.SexticRotation.block_marks_bound
#print axioms PrimeHorn.SexticRotation.green_rotation_window_error
#print axioms PrimeHorn.SexticRotation.adaptive_green_iff
#print axioms PrimeHorn.SexticRotation.zero_forces_all_green_rotations
