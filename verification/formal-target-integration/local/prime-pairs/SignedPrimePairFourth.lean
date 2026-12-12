import SignedPrimePairTwistPaint

/-! The fourth reading is the product of the two character signs, not
a fourth spatial axis. This file also checks an entire cubic shell. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn Finset
open scoped Quaternion
noncomputable section

def three (q : ℍ[ℝ]) : ℝ := q.re + q.imI + q.imJ
def mixed (q : ℍ[ℝ]) : ℝ := -q.imK
def fourMass (a b c d : ℝ) := twist 1 a + twist 5 b + twist 7 c + twist 11 d

theorem mixed_formula (a b c d : ℝ) :
    mixed (fourMass a b c d) = a-b-c+d ∧ three (fourMass a b c d) = 3*a+b+c-d ∧
    upperRead (fourMass a b c d) = 4*a := by
  rw [read_xyz]
  norm_num [mixed,three,fourMass,twist]
  constructor
  · ring
  · constructor <;> ring

theorem fourth_invisible (a b c d t : ℝ) :
    let p := fourMass a b c d
    let q := fourMass (a+t) (b-t) (c-t) (d+t)
    q.re = p.re ∧ q.imI = p.imI ∧ q.imJ = p.imJ ∧ mixed q = mixed p + 4*t := by
  dsimp only
  norm_num [mixed,fourMass,twist]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem mixed_determinant (a b c d : ℝ) :
    let q := fourMass a b c d
    q.re * mixed q - q.imI * q.imJ = 4 * (a*d-b*c) := by
  norm_num [mixed,fourMass,twist]
  ring

def mirror (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re,q.imJ,q.imI,q.imK⟩

theorem mirror_reverses_product (p q : ℍ[ℝ]) :
    mirror (p*q) = mirror q * mirror p := by
  apply Quaternion.ext <;> simp [mirror] <;> ring

theorem mirror_gap_axial (p q : ℍ[ℝ]) :
    mirror (gap p q) = -gap (mirror p) (mirror q) := by
  apply Quaternion.ext <;> simp [gap,mirror] <;> ring

theorem ij_not_always_pure : (ij K).re = 2 := by rw [ij_coordinates]; norm_num [K]

def active (m : ℕ) := (shell m).filter fun p => (cubicMove p).coefficient ≠ 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem shell131_active :
    active 131 = ({71,73,101,127,131} : Finset ℕ) ∧
    (cubicMove 71).coefficient = 1 ∧ (cubicMove 73).coefficient = 1 ∧
    (cubicMove 101).coefficient = -2 ∧ (cubicMove 127).coefficient = 1 ∧
    (cubicMove 131).coefficient = 1 := by
  decide +kernel

def displayLog (p : ℕ) := twist p (2*((cubicMove p).coefficient:ℝ)*Real.log p)
def wholePaint (m : ℕ) := ∑ p ∈ shell m, displayLog p

theorem whole_active (m : ℕ) : wholePaint m = ∑ p ∈ active m, displayLog p := by
  symm
  refine sum_subset (filter_subset _ _) fun p hp hn => ?_
  have he : (cubicMove p).coefficient = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hp,h⟩)
  apply Quaternion.ext <;> simp [displayLog,twist,he]

theorem shell131_quaternion :
    wholePaint 131 = fourMass (2*Real.log 73) (-4*Real.log 101)
      (2*Real.log 127) (2*Real.log 71+2*Real.log 131) := by
  obtain ⟨ha,h1,h2,h3,h4,h5⟩ := shell131_active
  rw [whole_active,ha]
  simp only [sum_insert (by decide : 71 ∉ ({73,101,127,131} : Finset ℕ)),
    sum_insert (by decide : 73 ∉ ({101,127,131} : Finset ℕ)),
    sum_insert (by decide : 101 ∉ ({127,131} : Finset ℕ)),
    sum_insert (by decide : 127 ∉ ({131} : Finset ℕ)),sum_singleton,
    displayLog,h1,h2,h3,h4,h5]
  apply Quaternion.ext <;> norm_num [fourMass,twist] <;> ring

theorem fourth_reverses_shell131 :
    three (wholePaint 131) < 0 ∧
    upperRead (wholePaint 131) = 8*Real.log 73 ∧ 0 < upperRead (wholePaint 131) := by
  rw [shell131_quaternion]
  obtain ⟨_,ht,hu⟩ := mixed_formula (2*Real.log 73) (-4*Real.log 101)
    (2*Real.log 127) (2*Real.log 71+2*Real.log 131)
  rw [ht,hu]
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 73^3*127)
    (by norm_num : (73:ℝ)^3*127 < 101^2*71*131)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h
  push_cast at h
  exact ⟨by linarith only [h],by ring,by linarith [Real.log_pos (by norm_num : (1:ℝ) < 73)]⟩

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.mixed_formula
#print axioms FieldTarget.PrimePairs.TwistPaint.fourth_invisible
#print axioms FieldTarget.PrimePairs.TwistPaint.mixed_determinant
#print axioms FieldTarget.PrimePairs.TwistPaint.mirror_reverses_product
#print axioms FieldTarget.PrimePairs.TwistPaint.mirror_gap_axial
#print axioms FieldTarget.PrimePairs.TwistPaint.ij_not_always_pure
#print axioms FieldTarget.PrimePairs.TwistPaint.shell131_active
#print axioms FieldTarget.PrimePairs.TwistPaint.whole_active
#print axioms FieldTarget.PrimePairs.TwistPaint.shell131_quaternion
#print axioms FieldTarget.PrimePairs.TwistPaint.fourth_reverses_shell131
