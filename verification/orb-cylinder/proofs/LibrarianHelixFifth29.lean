import HelixCorners
import EllipseForms
import EllipseInert
import HelixTracePopulation
import Mathlib.Tactic

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Fifth29

theorem turn31 : Balance 31 :=
  other_balance (x := -4) (y := 1)
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 31)) (by decide) (by decide) (by decide)

theorem axes : independent [31,13,2,3,29] := by
  have h : Balance 13 := other_balance (x := 2) (y := 1)
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)) (by decide) (by decide) (by decide)
  exact ⟨by decide, turn31, by decide, by decide, h, by decide, Corners.Census.axes_2_3_29⟩

private def level (a b c d : ℕ) : ℤ := 31*(13^a*(2^b*(3^c*29^d)))
private def count (a b c d : ℕ) : ℤ :=
  (4*(((a:ℤ)+1)*(((b:ℤ)+1)*(((c:ℤ)+1)*((d:ℤ)+1)))) -
    4*(Corners.wave a*(Corners.wave b*(Corners.wave c*Corners.wave d)))) / 3

private theorem value (a b c d : ℕ) : reps A (level a b c d) = count a b c d := by
  have hf : Corners.free [31,13,2,3,29] 1 := by
    intro p hp
    exact (Nat.prime_iff_prime_int.mp (Corners.member axes hp).1).not_dvd_one
  let e : Fin 5 → ℕ := ![1,a,b,c,d]
  obtain ⟨hd,hm⟩ := Corners.grid axes hf e
  have hd' : diff (level a b c d) =
      (-1)*(Corners.wave a*(Corners.wave b*(Corners.wave c*Corners.wave d)))*2 := by
    simpa [Corners.scale, e, Fin.prod_univ_succ, level, mul_assoc,
      diff, shell_one.1, shell_one.2, show Corners.wave 1 = -1 by decide] using hd
  have hm' : mass (level a b c d) =
      2*(((a:ℤ)+1)*(((b:ℤ)+1)*(((c:ℤ)+1)*((d:ℤ)+1))))*2 := by
    simpa [Corners.scale, e, Fin.prod_univ_succ, level, mul_assoc,
      mass, shell_one.1, shell_one.2, show (1:ℤ)+1 = 2 by decide] using hm
  unfold diff at hd'
  unfold mass at hm'
  unfold count
  omega

def totals (m : ℤ) : ℤ × ℤ :=
  (reps A (12*m) + reps A (4901*m), reps A (116*m) + reps A (507*m))

theorem at_186 : totals 186 = (48,44) := by
  exact Prod.ext ((congrArg₂ (· + ·) (value 0 3 2 0) (value 2 1 1 1)).trans (by decide +kernel))
    ((congrArg₂ (· + ·) (value 0 3 1 1) (value 2 1 2 0)).trans (by decide +kernel))

theorem at_11687 : totals 11687 = (48,44) := by
  exact Prod.ext ((congrArg₂ (· + ·) (value 1 2 1 1) (value 3 0 0 2)).trans (by decide +kernel))
    ((congrArg₂ (· + ·) (value 1 2 0 2) (value 3 0 1 1)).trans (by decide +kernel))

theorem at_1209 : totals 1209 = (44,48) := by
  exact Prod.ext ((congrArg₂ (· + ·) (value 1 2 2 0) (value 3 0 1 1)).trans (by decide +kernel))
    ((congrArg₂ (· + ·) (value 1 2 1 1) (value 3 0 2 0)).trans (by decide +kernel))

theorem at_1798 : totals 1798 = (44,48) := by
  exact Prod.ext ((congrArg₂ (· + ·) (value 0 3 1 1) (value 2 1 0 2)).trans (by decide +kernel))
    ((congrArg₂ (· + ·) (value 0 3 0 2) (value 2 1 1 1)).trans (by decide +kernel))

#print axioms turn31
#print axioms axes
#print axioms at_186
#print axioms at_11687
#print axioms at_1209
#print axioms at_1798
end FieldTarget.CylinderThesis.Ellipse.Fifth29
