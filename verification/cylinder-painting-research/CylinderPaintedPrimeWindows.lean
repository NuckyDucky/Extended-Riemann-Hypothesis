import CylinderCubeProbe
import CylinderSquareProbe
import CylinderCornerInteraction
import PrimeHornFlipData
import Mathlib.Tactic

/-! Both probes read the same arithmetic input. Sum the original three-corner
interaction over the checked finite shell. Compare every coordinate, rather
than treating a rotation of an already-projected scalar as new information. -/
namespace PrimeHorn.InnerPaint
open scoped Quaternion BigOperators
open Finset PrimeHorn.Flip829
noncomputable section

def active (s : Finset ℕ) (m : ℕ) : Finset ℕ :=
  s.filter (fun p => p ≤ m ∧ m < 2*p)

def activeTurns (m : ℕ) := active turns m
def activeFixed (m : ℕ) := active fixedRoots m

def scalarScore (m : ℕ) : ℝ :=
  Real.log (productAt turns m : ℝ) -
    2*Real.log (productAt fixedRoots m : ℝ)

/-- This sum retains the actual ordered three-cycle direction. -/
def signedDirection (m : ℕ) : ℝ :=
  ∑ p ∈ activeTurns m, (if cubicMove p = .turn then (1:ℝ) else -1)*Real.log p

/-- Component form of the original normal-line interaction, with H rather
than 3H. The third coordinate is not inferred from the scalar score. -/
def window (m : ℕ) : ℍ[ℝ] :=
  ⟨scalarScore m,signedDirection m,signedDirection m,-signedDirection m⟩

theorem scalar_signs (m : ℕ) (ha : 821 ≤ m) (hb : m ≤ 852) :
    (m < 829 → 0 < scalarScore m) ∧ (829 ≤ m → scalarScore m < 0) := by
  have h := product_comparisons ⟨m-821,by omega⟩
  dsimp only at h
  rw [show 821+(m-821)=m by omega] at h
  obtain ⟨hf,ht,hh⟩ := h
  constructor
  · intro hm
    rw [ite_eq_left hm] at hh
    have he := Real.log_lt_log (Nat.cast_pos.mpr (pow_pos hf 2)) (Nat.cast_lt.mpr hh)
    rw [Nat.cast_pow,Real.log_pow] at he
    unfold scalarScore
    norm_num at he
    linarith
  · intro hm
    rw [ite_eq_right (not_lt.mpr hm)] at hh
    have he := Real.log_lt_log (Nat.cast_pos.mpr ht) (Nat.cast_lt.mpr hh)
    rw [Nat.cast_pow,Real.log_pow] at he
    unfold scalarScore
    norm_num at he
    linarith

theorem active_829 :
    activeTurns 829 = activeTurns 828 ∧
    activeFixed 829 = insert 829 (activeFixed 828) ∧
    829 ∉ activeFixed 828 := by decide +kernel

theorem direction_unchanged_829 : signedDirection 829 = signedDirection 828 := by
  unfold signedDirection
  rw [active_829.1]

/-- The two probes retain different projections of the oriented inner sum. -/
theorem cube_window (m : ℕ) :
    paint CubicProbe.root (window m) =
      ⟨scalarScore m,signedDirection m,
        (1-Real.sqrt 3)*signedDirection m/2,
        -(1+Real.sqrt 3)*signedDirection m/2⟩ := by
  rw [window,CubicProbe.conjugate_coordinates]
  apply Quaternion.ext <;> simp <;> ring

theorem square_window (m : ℕ) :
    paint SquareProbe.root (window m) =
      ⟨scalarScore m,signedDirection m,-signedDirection m,-signedDirection m⟩ := by
  rw [window,SquareProbe.conjugate_coordinates]

theorem complementary_same_scalar_opposite :
    (window 828).imI = (window 829).imI ∧
    (window 828).imJ = (window 829).imJ ∧
    (window 828).imK = (window 829).imK ∧
    0 < (window 828).re ∧ (window 829).re < 0 := by
  have h := direction_unchanged_829
  exact ⟨h.symm,h.symm,congrArg Neg.neg h.symm,
    (scalar_signs 828 (by decide) (by decide)).1 (by decide),
    (scalar_signs 829 (by decide) (by decide)).2 (by decide)⟩

/-- The common axis-only projection cannot identify opposite signs, even
if postprocessed by arbitrary paint-dependent tests. -/
theorem no_inner_only_score_reader (f : ℝ → ℝ → ℝ → ℝ) :
    ¬ (f (window 828).imI (window 828).imJ (window 828).imK = (window 828).re ∧
       f (window 829).imI (window 829).imJ (window 829).imK = (window 829).re) := by
  rintro ⟨ha,hb⟩
  obtain ⟨hI,hJ,hK,hpos,hneg⟩ := complementary_same_scalar_opposite
  rw [hI,hJ,hK,hb] at ha
  linarith

/-- The retained scalar sign is moved to i by three cube-root or two
square-root multiplications. Both operations use the same original input. -/
theorem ordered_probe_signs :
    (CubicProbe.root^3*window 828).imI < 0 ∧
    0 < (CubicProbe.root^3*window 829).imI ∧
    (SquareProbe.root^2*window 828).imI < 0 ∧
    0 < (SquareProbe.root^2*window 829).imI := by
  have h := complementary_same_scalar_opposite
  rw [CubicProbe.ordered_three,CubicProbe.ordered_three,
    SquareProbe.ordered_two,SquareProbe.ordered_two]
  exact ⟨neg_neg_of_pos h.2.2.2.1,neg_pos.mpr h.2.2.2.2,
    neg_neg_of_pos h.2.2.2.1,neg_pos.mpr h.2.2.2.2⟩

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.scalar_signs
#print axioms PrimeHorn.InnerPaint.active_829
#print axioms PrimeHorn.InnerPaint.direction_unchanged_829
#print axioms PrimeHorn.InnerPaint.cube_window
#print axioms PrimeHorn.InnerPaint.square_window
#print axioms PrimeHorn.InnerPaint.complementary_same_scalar_opposite
#print axioms PrimeHorn.InnerPaint.no_inner_only_score_reader
#print axioms PrimeHorn.InnerPaint.ordered_probe_signs
