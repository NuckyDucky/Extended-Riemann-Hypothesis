import DottieTimed
import DottieFresh
import CylinderTripletFrames

noncomputable section
namespace FieldTarget.Spire.Wind.Fresh
open CylinderTripletFrames
def realRotor (v : Quaternion ℚ) : H := ⟨v.re,v.imI,v.imJ,v.imK⟩

theorem original_turn : rotor 1 = realRotor turnRotor ∧
    rotor (-1) = (⟨0,-1,0,0⟩ : H) * realRotor turnRotor := by
  rw [turnRotor_eq]
  constructor <;> apply Quaternion.ext <;> norm_num [rotor,realRotor]

theorem original_transport (ρ x y z : ℝ) (hρ : 0 < ρ) (hc : ρ^3 = quarter^2) :
    axisFrame ρ (-quarter*z) x (-quarter*y) =
      ρ • (realRotor turnRotor * axisFrame ρ x y z * star (realRotor turnRotor)) := by
  simpa only [original_turn.1, one_mul, neg_mul] using
    (axis_turn (s:=1) (Or.inl rfl) ρ x y z hρ hc)

theorem old_denominator (ρ t : ℝ) (hc : ρ^3 = quarter^2) :
    (weightedEulerMatrix ρ ρ ρ t).det = 1 - quarter^2 * t^3 := by
  rw [weighted_cycle_denominator,← hc]
  ring
end FieldTarget.Spire.Wind.Fresh

namespace FieldTarget.DottieMemory
open Polynomial Complex SuperZeta.Dottie
/-- Newest first. One additional zero-turn return before the same history
calibrates its length. Both readings use the very same block and paint. -/
def calibrated (d g : ℝ) (l : List (ℤ × ℤ)) :=
  (trace d g l,trace d g (l ++ [(0,0)]))

theorem scale_reading (d g : ℝ) (l : List (ℤ × ℤ)) :
    normReading d g (l ++ [(0,0)]) - normReading d g l =
    (g:ℂ)^l.length * addMark d (0,0) := by
  induction l with
  | nil => simp [normReading]
  | cons v l ih =>
    rw [List.cons_append,normReading,normReading,List.length_cons,pow_succ]
    linear_combination (g:ℂ)*ih

theorem unknown_length {d g : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (hg : Transcendental ℤ g) : Function.Injective (calibrated d g) := by
  intro l r e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have readEq (x y : List (ℤ × ℤ)) (h : trace d g x = trace d g y) :
      normReading d g x = normReading d g y := by
    rw [trace_eq hd he,trace_eq hd he] at h
    exact mul_left_cancel₀ (Complex.exp_ne_zero (upperLog d)) (congrArg TrivSqZeroExt.snd h)
  have h := scale_reading d g l
  rw [readEq _ _ a,readEq _ _ b,scale_reading] at h
  have nz : addMark d (0,0) ≠ 0 := by
    intro h0
    have hx := congrArg Complex.im h0
    simp [addMark,upperLog,sheet] at hx
    exact hd.1.ne' hx
  have ep : g^r.length = g^l.length := by exact_mod_cast mul_right_cancel₀ nz h
  have eq : (X : Polynomial ℤ)^r.length = X^l.length := by
    apply sub_eq_zero.mp
    apply transcendental_iff.mp hg
    simp [ep]
  have hl := congrArg natDegree eq
  simp only [natDegree_X_pow] at hl
  exact timed hd he hg l r hl.symm a

theorem all_returns {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    Function.Injective (calibrated d (liouvilleNumber 10)) :=
  unknown_length hd he (transcendental_liouvilleNumber (m:=10) (by decide))

end FieldTarget.DottieMemory
end
#print axioms FieldTarget.Spire.Wind.Fresh.original_turn
#print axioms FieldTarget.Spire.Wind.Fresh.original_transport
#print axioms FieldTarget.Spire.Wind.Fresh.old_denominator
#print axioms FieldTarget.DottieMemory.all_returns
