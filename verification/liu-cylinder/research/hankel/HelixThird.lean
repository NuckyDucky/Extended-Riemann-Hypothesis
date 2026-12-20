import HelixShape
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! The turn on the cylinder is the nonprincipal Dirichlet character modulo three. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census

def third : DirichletCharacter ℂ 3 where
  toFun a := (chi a.val : ℂ)
  map_one' := by
    let _ : Fact (1 < 3) := ⟨by decide⟩
    rw [ZMod.val_one,show chi 1 = 1 by decide,Int.cast_one]
  map_mul' a b := by rw [ZMod.val_mul,chi_mod,chi_mul,Int.cast_mul]
  map_nonunit' a h := by
    have hz : a = 0 := by
      by_contra ha
      exact h (isUnit_iff_ne_zero.mpr ha)
    rw [hz,ZMod.val_zero,show chi 0 = 0 by decide,Int.cast_zero]

theorem third_apply (n : ℕ) : third n = (chi n : ℂ) := by
  change (chi (n : ZMod 3).val : ℂ) = _
  rw [ZMod.val_natCast,chi_mod]

theorem third_nonprincipal : third ≠ 1 := by
  intro h
  have he := third_apply 2
  have hu : IsUnit ((2:ℕ) : ZMod 3) := isUnit_iff_ne_zero.mpr (by decide)
  rw [h,MulChar.one_apply hu,show chi 2 = -1 by decide] at he
  norm_num at he

theorem third_sum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => (chi n : ℂ)) s (third.LFunction s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries third hs]
  have h : (fun n : ℕ => (chi n : ℂ)) = (fun n : ℕ => third n) :=
    funext fun n => (third_apply n).symm
  rw [h]
  exact (third.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum

#print axioms third_apply
#print axioms third_nonprincipal
#print axioms third_sum
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
