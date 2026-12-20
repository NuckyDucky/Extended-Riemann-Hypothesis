import CylinderPair
import EllipsePaint

/-!
Specialize the two intervals to the actual discriminant -23 helix.
The connection with the cubic's splitting law is the classical class-field
calculation in the accompanying paper. Here the labels are the model's own.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Pair
open Real Finset Ellipse S3Windows

theorem first_mark {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) :
    byPaint (p:ℤ) = e ↔ 0 < diff (p:ℤ) := by
  have hm := multiplier_away hp 1
  simp only [pow_one] at hm
  rw [paint_level hp.pos hm]
  rcases prime_decomposition hp h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
    rw [h₁,diff,h₂,h₃] <;> decide

theorem one_channel {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) :
    (if 0 < diff (p:ℤ) then (4:ℤ) else 0) =
      max 0 (diff (p:ℤ)) ∧ max 0 (diff (p:ℤ)) = reps A (p:ℤ) := by
  rcases prime_decomposition hp h with ⟨_,h₂,h₃⟩ | ⟨_,h₂,h₃⟩ | ⟨_,h₂,h₃⟩ <;>
    rw [diff,h₂,h₃] <;> decide

theorem height_and_color (n : ℤ) :
    mass n + 2 * diff n = 3 * reps A n := by
  unfold mass diff
  ring

def fromColor (K p : ℕ) : ℝ :=
  if Nat.Prime p ∧ K < p then log p * (max 0 (diff (p:ℤ)) : ℤ) / 4 else 0

def fromPaint (K p : ℕ) : ℝ :=
  if Nat.Prime p ∧ K < p ∧ byPaint (p:ℤ) = e then log p else 0

theorem same_first_reading {K : ℕ} (hK : 23 ≤ K) : fromColor K = fromPaint K := by
  funext p
  unfold fromColor fromPaint
  by_cases hp : Nat.Prime p ∧ K < p
  · have hp23 : p ≠ 23 := by omega
    rw [ite_eq_left hp,← (one_channel hp.1 hp23).1]
    by_cases hd : 0 < diff (p:ℤ) <;> simp [hp.1,hp.2,first_mark hp.1 hp23,hd]
  · rw [ite_eq_right hp,ite_eq_right (fun h => hp ⟨h.1,h.2.1⟩)]

theorem from_helix {K : ℕ} (hK : 23 ≤ K) (X : ℝ) {β : ℝ} (hb : 0 ≤ β) :
    let s := Icc 24 ⌊X*exp β⌋₊
    let r := exp (-β)
    ordinate (fromPaint K) β X =
      depth (fromColor K) s (r*X) - (1+r) * depth (fromColor K) s X +
        r * depth (fromColor K) s (X/r) := by
  rw [← same_first_reading hK]
  exact cylinder_reading _ _ hb

#print axioms first_mark
#print axioms one_channel
#print axioms height_and_color
#print axioms same_first_reading
#print axioms from_helix
end FieldTarget.CylinderThesis.TurnPulse.Pair
