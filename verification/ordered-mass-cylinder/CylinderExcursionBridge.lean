import CylinderCrossingBand
import SexticCountExcursions

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass
noncomputable section

/-- Reuse the original finite count excursion bound, with the new
minimax crossing radius paying only for the fixed matching. No new
cofinal predicate or asymptotic assumption is introduced. -/
theorem residual_le_historical_excursions (P : PlaceChoices) (U δ : ℝ)
    (hU : 0 < U) (hd : 0 < δ) {N : ℕ}
    (hN : Real.exp ((1+δ)*U) < N)
    (hS : (windowCrossings N U ((1+δ)*U)).Nonempty) :
    let V := (1+δ)*U
    let S := windowCrossings N U V
    let s := crossingCenter S hS
    let r := crossingRadius S hS
    let F := Triples.windowCount P U V
    let K := ⌈Real.exp V⌉₊
    min (gross N positiveWeight U V) (gross N negativeWeight U V) -
      overlap (shiftedAllocation N s) U V ≤
      4*min (Triples.maxExcursion F 1 K) (Triples.maxExcursion F (-1) K)*
        (U+2)*Real.exp (-(1/2:ℝ)*U) +
      2*r*(Real.exp (-(1/2:ℝ)*U) - Real.exp (-(1/2:ℝ)*V)) := by
  have hab : U < (1+δ)*U := by nlinarith [mul_pos hd hU]
  have hm := window_matching_loss_bound P hU.le hab hN hS
  have ha := Triples.actual_volume_closed_form P U δ hd.le hU.le
  dsimp only at hm ha ⊢
  rw [AllRanks.area_eq_sextic_volume P hd hU.le] at hm
  linarith

end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.residual_le_historical_excursions
