import CylinderMotionReconstruction
import CylinderPaintedPrimeWindows

/-! Return the field-independent coefficient reconstruction to the actual
integer cutoff convention of the original cylinder. At an odd prime
entry, no prime can leave the window at the same address. -/
namespace PrimeHorn.InnerPaint
open Finset PrimeHorn.Flip829
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

def motionShell (m : ℕ) : Finset ℕ :=
  (range (m+1)).filter (fun p => p.Prime ∧ m < 2*p)

theorem odd_entry {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) :
    motionShell p = insert p (motionShell (p-1)) := by
  ext n
  by_cases he : n = p
  · subst n
    simp [motionShell,hp,show p < 2*p by omega]
  · simp only [motionShell,Finset.mem_filter,Finset.mem_range,Finset.mem_insert,
      he,false_or]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨by omega,h2,by omega⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨by omega,h2,by omega⟩

theorem entry_not_in_old {p : ℕ} (hp : p.Prime) :
    p ∉ motionShell (p-1) := by
  have hpos := hp.pos
  simp [motionShell,show ¬ p < p-1+1 by omega]

def motionChannel (m : ℕ) (f : Move → ℤ) : ℝ :=
  weightedMass (motionShell m) (fun p => Real.log p) f

theorem motionChannel_jump {p : ℕ} (hp : p.Prime) (ho : p%2=1)
    (f : Move → ℤ) :
    motionChannel p f-motionChannel (p-1) f =
      Real.log p*(f (cubicMove p):ℝ) := by
  unfold motionChannel weightedMass
  rw [odd_entry hp ho,Finset.sum_insert (entry_not_in_old hp)]
  ring

theorem window_motion_identity (m : ℕ) :
    motionChannel m Move.coefficient =
      motionChannel m moveCommon + motionChannel m moveVariation/2 -
        2*motionChannel m eligibleMass :=
  weighted_motion_reconstruction _ _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem entry_classes :
    cubicMove 827 = .swap ∧ cubicMove 829 = .fixed ∧ cubicMove 839 = .swap := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- The common and variation masses do not jump at the split prime, while
the ordinary prime mass and signed score do. These are the actual shell
increments, not an interpolation or a fitted reading. -/
theorem green829_moment :
    motionChannel 829 moveCommon-motionChannel 828 moveCommon = 0 ∧
    motionChannel 829 moveVariation-motionChannel 828 moveVariation = 0 ∧
    motionChannel 829 eligibleMass-motionChannel 828 eligibleMass = Real.log 829 ∧
    motionChannel 829 Move.coefficient-motionChannel 828 Move.coefficient =
      -2*Real.log 829 := by
  have h (f : Move → ℤ) := motionChannel_jump (p := 829) (by decide) (by decide) f
  simp only [show (829:ℕ)-1=828 by decide,entry_classes.2.1] at h
  refine ⟨?_,?_,?_,?_⟩
  · rw [h,show moveCommon .fixed = 0 by decide +kernel]
    simp
  · rw [h,show moveVariation .fixed = 0 by decide +kernel]
    simp
  · rw [h,show eligibleMass .fixed = 1 by decide +kernel]
    simp
  · rw [h,show Move.coefficient .fixed = -2 by decide +kernel]
    push_cast
    ring

/-- Compare the reconstructed jump directly with the existing exact
integer-product sign certificate (strict real cutoffs 829 and 830). -/
theorem original_score_jump_829 : scalarScore 829-scalarScore 828 = -2*Real.log 829 := by
  unfold scalarScore productAt
  change Real.log ((∏ p ∈ activeTurns 829,p : ℕ):ℝ) -
    2*Real.log ((∏ p ∈ activeFixed 829,p : ℕ):ℝ) -
    (Real.log ((∏ p ∈ activeTurns 828,p : ℕ):ℝ) -
      2*Real.log ((∏ p ∈ activeFixed 828,p : ℕ):ℝ)) = _
  rw [active_829.1,active_829.2.1,Finset.prod_insert active_829.2.2,Nat.cast_mul]
  have h := product_comparisons (⟨7,by decide⟩ : Fin 32)
  dsimp only at h
  have hF : 0 < (∏ p ∈ activeFixed 828,p : ℕ) := by
    simpa only [productAt,activeFixed,active] using h.1
  rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hF.ne')]
  ring

theorem reconstructed_green_sign_transition :
    motionChannel 829 Move.coefficient-motionChannel 828 Move.coefficient =
      scalarScore 829-scalarScore 828 ∧
    0 < scalarScore 828 ∧ scalarScore 829 < 0 := by
  refine ⟨green829_moment.2.2.2.trans original_score_jump_829.symm,?_,?_⟩
  · exact (scalar_signs 828 (by decide) (by decide)).1 (by decide)
  · exact (scalar_signs 829 (by decide) (by decide)).2 (by decide)

theorem swap827_moment :
    motionChannel 827 moveVariation-motionChannel 826 moveVariation = 4*Real.log 827 ∧
    motionChannel 827 Move.coefficient-motionChannel 826 Move.coefficient = 0 := by
  have h (f : Move → ℤ) := motionChannel_jump (p := 827) (by decide) (by decide) f
  simp only [show (827:ℕ)-1=826 by decide,entry_classes.1] at h
  constructor
  · rw [h]
    rw [show moveVariation .swap = 4 by decide +kernel]
    push_cast
    ring
  · rw [h]
    norm_num [Move.coefficient]

theorem swap839_moment :
    motionChannel 839 moveVariation-motionChannel 838 moveVariation = 4*Real.log 839 ∧
    motionChannel 839 Move.coefficient-motionChannel 838 Move.coefficient = 0 := by
  have h (f : Move → ℤ) := motionChannel_jump (p := 839) (by decide) (by decide) f
  simp only [show (839:ℕ)-1=838 by decide,entry_classes.2.2] at h
  constructor
  · rw [h]
    rw [show moveVariation .swap = 4 by decide +kernel]
    push_cast
    ring
  · rw [h]
    norm_num [Move.coefficient]

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.odd_entry
#print axioms PrimeHorn.InnerPaint.entry_not_in_old
#print axioms PrimeHorn.InnerPaint.motionChannel_jump
#print axioms PrimeHorn.InnerPaint.window_motion_identity
#print axioms PrimeHorn.InnerPaint.entry_classes
#print axioms PrimeHorn.InnerPaint.green829_moment
#print axioms PrimeHorn.InnerPaint.original_score_jump_829
#print axioms PrimeHorn.InnerPaint.reconstructed_green_sign_transition
#print axioms PrimeHorn.InnerPaint.swap827_moment
#print axioms PrimeHorn.InnerPaint.swap839_moment
