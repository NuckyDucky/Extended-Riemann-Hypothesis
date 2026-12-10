import InnerMotionS3
import CylinderCornerLocal

/-! The same readout on the original executable move table, including
the zero mass of the ramified move. -/
namespace PrimeHorn.InnerPaint
open Finset

theorem original_marks : InnerMotion.marks = marks := rfl

def moveCommon (g : Move) : ℤ :=
  |(cornerInteraction g 0).imJ+(cornerInteraction g 1).imJ+
    (cornerInteraction g 2).imJ|

def moveVariation (g : Move) : ℤ :=
  |(cornerInteraction g 0).imJ-(cornerInteraction g 1).imJ|+
  |(cornerInteraction g 0).imJ-(cornerInteraction g 2).imJ|+
  |(cornerInteraction g 1).imJ-(cornerInteraction g 2).imJ|

def eligibleMass (g : Move) : ℤ := if g = .ramified then 0 else 1
def moveSign (g : Move) : ℤ :=
  match g with
  | .ramified => 0
  | .swap => -1
  | _ => 1

theorem move_reconstruction (g : Move) :
    2*g.coefficient = 2*moveCommon g+moveVariation g-4*eligibleMass g := by
  cases g <;> decide +kernel

theorem move_variation_sign (g : Move) :
    moveVariation g-2*eligibleMass g = -2*moveSign g := by
  cases g <;> decide +kernel

theorem move_common_class (g : Move) :
    moveCommon g = (if g = .turn ∨ g = .reverseTurn then 3 else 0) := by
  cases g <;> decide +kernel

theorem move_centered_reconstruction (g : Move) :
    g.coefficient = moveCommon g-eligibleMass g-moveSign g := by
  linarith only [move_reconstruction g,move_variation_sign g]

noncomputable section

def weightedMass (S : Finset ℕ) (w : ℕ → ℝ) (f : Move → ℤ) : ℝ :=
  ∑ p ∈ S, w p*(f (cubicMove p):ℝ)

theorem weighted_centered_reconstruction (S : Finset ℕ) (w : ℕ → ℝ) :
    weightedMass S w Move.coefficient =
      weightedMass S w moveCommon-weightedMass S w eligibleMass-
        weightedMass S w moveSign := by
  unfold weightedMass
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have h : ((cubicMove p).coefficient : ℝ) =
      (moveCommon (cubicMove p):ℝ)-(eligibleMass (cubicMove p):ℝ)-
        (moveSign (cubicMove p):ℝ) := by
    exact_mod_cast move_centered_reconstruction (cubicMove p)
  rw [h]
  ring

theorem weighted_motion_reconstruction (S : Finset ℕ) (w : ℕ → ℝ) :
    weightedMass S w Move.coefficient =
      weightedMass S w moveCommon+weightedMass S w moveVariation/2-
        2*weightedMass S w eligibleMass := by
  have h : 2*weightedMass S w Move.coefficient =
      2*weightedMass S w moveCommon+weightedMass S w moveVariation-
        4*weightedMass S w eligibleMass := by
    unfold weightedMass
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have he : 2*((cubicMove p).coefficient:ℝ) =
        2*(moveCommon (cubicMove p):ℝ)+(moveVariation (cubicMove p):ℝ)-
          4*(eligibleMass (cubicMove p):ℝ) := by
      exact_mod_cast move_reconstruction (cubicMove p)
    calc
      _ = w p*(2*((cubicMove p).coefficient:ℝ)) := by ring
      _ = _ := by rw [he]; ring
  linarith only [h]

theorem weighted_quadratic_channel (S : Finset ℕ) (w : ℕ → ℝ) :
    weightedMass S w moveVariation-2*weightedMass S w eligibleMass =
      -2*weightedMass S w moveSign := by
  unfold weightedMass
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have h : (moveVariation (cubicMove p):ℝ)-2*(eligibleMass (cubicMove p):ℝ) =
      -2*(moveSign (cubicMove p):ℝ) := by
    exact_mod_cast move_variation_sign (cubicMove p)
  calc
    _ = w p*((moveVariation (cubicMove p):ℝ)-2*(eligibleMass (cubicMove p):ℝ)) := by ring
    _ = _ := by rw [h]; ring

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.original_marks
#print axioms PrimeHorn.InnerPaint.move_reconstruction
#print axioms PrimeHorn.InnerPaint.move_variation_sign
#print axioms PrimeHorn.InnerPaint.move_common_class
#print axioms PrimeHorn.InnerPaint.move_centered_reconstruction
#print axioms PrimeHorn.InnerPaint.weighted_centered_reconstruction
#print axioms PrimeHorn.InnerPaint.weighted_motion_reconstruction
#print axioms PrimeHorn.InnerPaint.weighted_quadratic_channel
