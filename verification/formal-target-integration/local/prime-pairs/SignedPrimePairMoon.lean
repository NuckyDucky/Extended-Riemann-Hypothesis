import SignedPrimePairLiftPaint

/-! Recover the original, unnormalized prime paint. The two axis readings
retain the norm. The bit is attached before summing the prime marks. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn MinimalCompositum Finset
open scoped Quaternion
noncomputable section

def axisI (q : ℍ[ℝ]) : ℝ := (paint q I).imK
def axisJ (q : ℍ[ℝ]) : ℝ := (paint q J).imI
def bit (q : ℍ[ℝ]) : Bool := decide (0 < markSign q)

theorem twist_axes (p : ℕ) (b : ℝ) :
    let s : ℝ := if p%3 = 1 then 1 else -1
    let t : ℝ := if p%4 = 1 then 1 else -1
    axisI (twist p b) = -4*t*b^2 ∧ axisJ (twist p b) = 4*s*t*b^2 := by
  by_cases h : p%3 = 1 <;> by_cases k : p%4 = 1 <;>
    constructor <;> simp [axisI,axisJ,paint,I,J,twist,h,k] <;> ring

theorem bit_mixed (p : ℕ) (b : ℝ) :
    bit (twist p b) = true ↔ mixed (twist p b) < 0 := by
  by_cases h : p%3 = 1 <;> by_cases k : p%4 = 1 <;>
    simp [bit,markSign,twist,mixed,h,k] <;> constructor <;> intro ht <;> linarith

def fourthFrom (v : ℝ) (pos : Bool) : ℝ :=
  if pos then -(Real.sqrt |v| / 2) else Real.sqrt |v| / 2

theorem magnitude (p : ℕ) (b : ℝ) :
    Real.sqrt |axisJ (twist p b)| / 2 = |b| := by
  rw [(twist_axes p b).2]
  have he : |(if p%3 = 1 then (1:ℝ) else -1) * (if p%4 = 1 then (1:ℝ) else -1)| = 1 := by
    split_ifs <;> norm_num
  rw [mul_assoc (4 : ℝ) (if p%3 = 1 then (1:ℝ) else -1) (if p%4 = 1 then (1:ℝ) else -1),abs_mul,abs_mul,he,mul_one,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_nonneg (sq_nonneg _),show 4*b^2 = (2*b)^2 by ring,Real.sqrt_sq_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem fourth_recovers (p : ℕ) (b : ℝ) :
    fourthFrom (axisJ (twist p b)) (bit (twist p b)) = mixed (twist p b) := by
  have h : |mixed (twist p b)| = |b| := by
    by_cases h : p%3 = 1 <;> by_cases k : p%4 = 1 <;> simp [mixed,twist,h,k]
  unfold fourthFrom
  rw [magnitude,← h]
  split
  · rename_i hn
    rw [abs_of_neg ((bit_mixed p b).mp hn),neg_neg]
  · rename_i hn
    exact abs_of_nonneg (le_of_not_gt (mt (bit_mixed p b).mpr hn))

def decode (u v : ℝ) (pos : Bool) : ℍ[ℝ] :=
  let t : ℝ := if u < 0 then 1 else -1
  let d : ℝ := if 0 < v then 1 else -1
  let m := fourthFrom v pos
  ⟨d*m,t*m,d*t*m,-m⟩

theorem decode_twist (p : ℕ) (b : ℝ) :
    let q := twist p b
    decode (axisI q) (axisJ q) (bit q) = q := by
  dsimp only [decode]
  rw [fourth_recovers,(twist_axes p b).1,(twist_axes p b).2]
  by_cases hb : b = 0
  · subst b
    apply Quaternion.ext <;> simp [mixed,twist]
  have hp : 0 < b^2 := sq_pos_of_ne_zero hb
  have ha : 0 < 4*b^2 := by linarith
  by_cases h : p%3 = 1 <;> by_cases k : p%4 = 1 <;>
    apply Quaternion.ext <;> simp [mixed,twist,h,k,ha,not_lt_of_ge ha.le]

theorem decode_field_window (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    (∑ p ∈ shell m,
      let q := twist p (2 * signedPrimeCoefficient P p * Real.log p)
      upperRead (decode (axisI q) (axisJ q) (bit q))) =
      score (weight CommutatorField Upper) m := by
  refine sum_congr rfl (fun p hp => ?_)
  dsimp only
  rw [decode_twist, field_read P hm hp]

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.twist_axes
#print axioms FieldTarget.PrimePairs.TwistPaint.bit_mixed
#print axioms FieldTarget.PrimePairs.TwistPaint.magnitude
#print axioms FieldTarget.PrimePairs.TwistPaint.fourth_recovers
#print axioms FieldTarget.PrimePairs.TwistPaint.decode_twist
#print axioms FieldTarget.PrimePairs.TwistPaint.decode_field_window
