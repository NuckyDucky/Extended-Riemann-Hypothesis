import HelixThinPowers

/-! The sharp margin and the exact split into the two outcomes, on actual grids. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem grid_one_vote {ps : List ℕ} (hi : independent ps) (hd : 3 ≤ ps.length)
    (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    |((pairedSet ps (3^k*m) (0 < ·)).ncard : ℤ) - (pairedSet ps (3^k*m) (· < 0)).ncard| = 1 ↔
    if ps.length = 3 then thin m else m = 1 := by
  rw [agreement_read hi (by positivity)]
  by_cases he : ps.length = 3
  · rw [ite_eq_left he,he,one_vote_three k hm h3]
  · obtain ⟨d,hd'⟩ : ∃ d, ps.length = d+4 := ⟨ps.length-4,by omega⟩
    rw [ite_eq_right he,hd',one_vote_higher d k hm h3]

theorem grid_two_powers {ps : List ℕ} (hi : independent ps) (hd : ps.length = d+3)
    (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) (ht : thin m) :
    2 * ((pairedSet ps (3^k*m) (0 < ·)).ncard : ℤ) =
      (d+5:ℤ) ^ m.primeFactors.card + (-(d+1:ℤ)) ^ m.primeFactors.card ∧
    2 * ((pairedSet ps (3^k*m) (· < 0)).ncard : ℤ) =
      (d+5:ℤ) ^ m.primeFactors.card - (-(d+1:ℤ)) ^ m.primeFactors.card := by
  have hs := paired_population hi k hm h3
  have hf := agreement_read (N:=3^k*m) hi (by positivity)
  rw [show ps.length+2 = (d+4)+1 by omega,thin_floor (d+4) hm ht] at hs
  rw [show agreement ps.length (3^k*m) = _ from
    (congrArg (fun e => agreement e (3^k*m)) hd).trans (thin_difference d k hm h3 ht)] at hf
  push_cast at hs
  rw [show (d:ℤ)+4+1 = d+5 by ring] at hs
  constructor <;> omega

#print axioms grid_one_vote
#print axioms grid_two_powers
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
