import SignedPrimePairMoon

/-! Extra checks for the offline cylinder. A signed contribution and the
project's chosen orientation of a three-cycle are different observations. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn Finset
open scoped Quaternion
noncomputable section

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem display_orientations :
    cubicMove 71 = .reverseTurn ∧ cubicMove 73 = .reverseTurn ∧
    cubicMove 101 = .fixed ∧ cubicMove 127 = .reverseTurn ∧
    cubicMove 131 = .reverseTurn := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem direction_packet :
    (127 ∈ shell 179 ∧ 131 ∈ shell 179 ∧ 151 ∈ shell 179 ∧ 179 ∈ shell 179) ∧
    cubicMove 127 = .reverseTurn ∧ cubicMove 131 = .reverseTurn ∧
    cubicMove 151 = .turn ∧ cubicMove 179 = .turn := by
  decide +kernel

theorem direction_logs :
    0 < mixed (displayLog 71) ∧ mixed (displayLog 127) < 0 ∧
    0 < mixed (displayLog 131) ∧ mixed (displayLog 151) < 0 ∧
    0 < mixed (displayLog 179) := by
  obtain ⟨h71,_⟩ := display_orientations
  obtain ⟨_,h127,h131,h151,h179⟩ := direction_packet
  norm_num [mixed,displayLog,twist,h71,h127,h131,h151,h179,Move.coefficient]
  have hp (x : ℝ) (h : 1 < x) := Real.log_pos h
  have h₁ := hp 71 (by norm_num)
  have h₂ := hp 127 (by norm_num)
  have h₃ := hp 131 (by norm_num)
  have h₄ := hp 151 (by norm_num)
  have h₅ := hp 179 (by norm_num)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem equal_paints_at_equal_weight (a : ℝ) :
    twist 127 (2*((cubicMove 127).coefficient:ℝ)*a) =
      twist 151 (2*((cubicMove 151).coefficient:ℝ)*a) ∧
    twist 131 (2*((cubicMove 131).coefficient:ℝ)*a) =
      twist 179 (2*((cubicMove 179).coefficient:ℝ)*a) := by
  obtain ⟨_,h127,h131,h151,h179⟩ := direction_packet
  norm_num [twist,h127,h131,h151,h179,Move.coefficient]

theorem orientation_needed :
    cubicMove 127 ≠ cubicMove 151 ∧
      (cubicMove 127).coefficient = (cubicMove 151).coefficient := by
  obtain ⟨_,h127,_,h151,_⟩ := direction_packet
  simp [h127,h151,Move.coefficient]

theorem orientation_recovers {a b : Move}
    (hn : a.coefficient ≠ 0) (hc : a.coefficient = b.coefficient)
    (hr : a = .reverseTurn ↔ b = .reverseTurn) : a = b := by
  cases a <;> cases b <;> simp_all [Move.coefficient]

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.display_orientations
#print axioms FieldTarget.PrimePairs.TwistPaint.direction_packet
#print axioms FieldTarget.PrimePairs.TwistPaint.direction_logs
#print axioms FieldTarget.PrimePairs.TwistPaint.equal_paints_at_equal_weight
#print axioms FieldTarget.PrimePairs.TwistPaint.orientation_needed
#print axioms FieldTarget.PrimePairs.TwistPaint.orientation_recovers
