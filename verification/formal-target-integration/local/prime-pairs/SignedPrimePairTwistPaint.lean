import SignedPrimePairTower
import CylinderTripletFrames
import CylinderCubeProbe

/-! Quaternion test of the four twists on the minimal compositum.
Use the recorded i+j-k axis. Conjugation here rotates a given mark.
It does not assert equal masses for primes with different labels. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn MinimalCompositum Finset
open scoped Quaternion
noncomputable section

def I : ℍ[ℝ] := ⟨0,1,0,0⟩
def J : ℍ[ℝ] := ⟨0,0,1,0⟩
def K : ℍ[ℝ] := ⟨0,0,0,1⟩
def rootJ : ℍ[ℝ] := ⟨Real.sqrt 3 / 2,0,1/2,0⟩

def ij (q : ℍ[ℝ]) := I*q*J - J*q*I
def gap (a q : ℍ[ℝ]) := a*q-q*a

theorem ij_coordinates (q : ℍ[ℝ]) :
    ij q = ⟨2*q.imK,0,0,2*q.re⟩ := by
  apply Quaternion.ext <;> simp [ij,I,J] <;> ring

theorem ij_star (q : ℍ[ℝ]) :
    ij q + ij (star q) = ⟨0,0,0,4*q.re⟩ ∧
    ij q - ij (star q) = ⟨4*q.imK,0,0,0⟩ := by
  rw [ij_coordinates,ij_coordinates]
  constructor <;> apply Quaternion.ext <;> simp <;> ring

theorem rootJ_cube : rootJ ^ 3 = J := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs : rootJ ^ 2 = ⟨1/2,0,Real.sqrt 3/2,0⟩ := by
    rw [pow_two]
    apply Quaternion.ext <;> simp [rootJ] <;> nlinarith only [h]
  rw [show (3:ℕ) = 2+1 by decide, pow_succ,hs]
  apply Quaternion.ext <;> simp [rootJ,J] <;> nlinarith only [h]

theorem rootJ_gap (q : ℍ[ℝ]) : gap rootJ q = ⟨0,q.imK,0,-q.imI⟩ := by
  apply Quaternion.ext <;> simp [gap,rootJ] <;> ring

theorem minusI_gap (q : ℍ[ℝ]) : gap CubicProbe.root q = ⟨0,0,q.imK,-q.imJ⟩ := by
  apply Quaternion.ext <;> simp [gap,CubicProbe.root] <;> ring

def upperRead (q : ℍ[ℝ]) : ℝ :=
  ((ij q).imK - (ij q).re)/2 - (gap rootJ q).imK - (gap CubicProbe.root q).imK

theorem read_xyz (q : ℍ[ℝ]) : upperRead q = q.re + q.imI + q.imJ - q.imK := by
  rw [upperRead,ij_coordinates,rootJ_gap,minusI_gap]
  dsimp
  ring

/-- On units modulo 12 these are the signs of the mod 3, mod 4 and
product characters. The convention for the third imaginary axis is -k. -/
def twist (p : ℕ) (b : ℝ) : ℍ[ℝ] :=
  let x : ℝ := if p % 3 = 1 then 1 else -1
  let y : ℝ := if p % 4 = 1 then 1 else -1
  ⟨b,b*x,b*y,-b*x*y⟩

theorem twist_conjugates (b : ℝ) :
    twist 1 b = ⟨b,b,b,-b⟩ ∧
    twist 5 b = paint (rootJ^3) (twist 1 b) ∧
    twist 7 b = paint I (twist 1 b) ∧
    twist 11 b = paint K (twist 1 b) := by
  rw [rootJ_cube]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Quaternion.ext <;> norm_num [twist,paint,I,J,K]

theorem conjugate_sum (b : ℝ) :
    twist 1 b + twist 5 b + twist 7 b + twist 11 b = ⟨4*b,0,0,0⟩ := by
  apply Quaternion.ext <;> norm_num [twist]
  ring

theorem twist_filter (p : ℕ) (b : ℝ) :
    upperRead (twist p b) = if p%12 = 1 then 4*b else 0 := by
  rw [read_xyz]
  simp only [twist]
  split_ifs <;> first | omega | ring

theorem correction_sum (b₁ b₅ b₇ b₁₁ : ℝ) :
    (upperRead (twist 1 b₁) - b₁) + (upperRead (twist 5 b₅) - b₅) +
      (upperRead (twist 7 b₇) - b₇) + (upperRead (twist 11 b₁₁) - b₁₁) =
    3*b₁ - b₅ - b₇ - b₁₁ := by
  norm_num [twist_filter]
  ring

theorem field_read (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m) (hp : p ∈ shell m) :
    upperRead (twist p (2 * signedPrimeCoefficient P p * Real.log p)) =
      weight CommutatorField Upper p := by
  rw [weight_at_minimal P hm hp, restrictedMark, twist_filter]
  split <;> ring

theorem field_window (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    (∑ p ∈ shell m, upperRead (twist p (2 * signedPrimeCoefficient P p * Real.log p))) =
      score (weight CommutatorField Upper) m :=
  sum_congr rfl fun _ hp => field_read P hm hp

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.ij_coordinates
#print axioms FieldTarget.PrimePairs.TwistPaint.ij_star
#print axioms FieldTarget.PrimePairs.TwistPaint.rootJ_cube
#print axioms FieldTarget.PrimePairs.TwistPaint.rootJ_gap
#print axioms FieldTarget.PrimePairs.TwistPaint.minusI_gap
#print axioms FieldTarget.PrimePairs.TwistPaint.read_xyz
#print axioms FieldTarget.PrimePairs.TwistPaint.twist_conjugates
#print axioms FieldTarget.PrimePairs.TwistPaint.conjugate_sum
#print axioms FieldTarget.PrimePairs.TwistPaint.twist_filter
#print axioms FieldTarget.PrimePairs.TwistPaint.correction_sum
#print axioms FieldTarget.PrimePairs.TwistPaint.field_read
#print axioms FieldTarget.PrimePairs.TwistPaint.field_window
