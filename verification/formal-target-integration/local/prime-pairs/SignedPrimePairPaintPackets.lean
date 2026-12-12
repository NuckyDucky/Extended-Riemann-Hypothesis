import SignedPrimePairTwistPaint

/-! Finite cubic display certificates. These are packets inside shells.
The propagation theorem for number fields is field_window. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn Finset
open scoped Quaternion
noncomputable section

set_option maxRecDepth 60000 in
set_option maxHeartbeats 80000000 in
theorem seven_cubic_labels :
    cubicMove 691 = .fixed ∧ cubicMove 719 = .fixed ∧
    cubicMove 821 = .fixed ∧ cubicMove 829 = .fixed ∧
    cubicMove 883 = .fixed ∧ cubicMove 1097 = .fixed ∧ cubicMove 1151 = .fixed := by
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
theorem two_prime_packets :
    (∀ p ∈ ({829,821,691,719} : Finset ℕ), Nat.Prime p ∧ 829 < 2*p ∧ p ≤ 829) ∧
    (∀ p ∈ ({829,1097,883,1151} : Finset ℕ), Nat.Prime p ∧ 1151 < 2*p ∧ p ≤ 1151) := by
  decide +kernel

def display (p : ℕ) := twist p (2*((cubicMove p).coefficient:ℝ))

theorem compare_fixed_primes :
    (display 821).re = -4 ∧ (display 829).re = -4 ∧
    display 821 = paint (rootJ^3) (display 829) ∧
    ij (display 821) = ⟨-8,0,0,-8⟩ ∧ ij (display 829) = ⟨8,0,0,-8⟩ ∧
    upperRead (display 821) = 0 ∧ upperRead (display 829) = -16 := by
  obtain ⟨_,_,h1,h2,_⟩ := seven_cubic_labels
  unfold display
  rw [h1,h2,rootJ_cube,ij_coordinates,ij_coordinates,read_xyz,read_xyz]
  norm_num [twist,Move.coefficient,paint,J,Quaternion.ext_iff]

def logCorrection (p : ℕ) : ℝ :=
  (upperRead (display p) - (display p).re)*Real.log p

theorem packet_unweighted :
    ∀ a b c : ℕ, a%12 = 5 → b%12 = 7 → c%12 = 11 →
      (upperRead (twist 829 (-4)) - (-4)) + (upperRead (twist a (-4)) - (-4)) +
      (upperRead (twist b (-4)) - (-4)) + (upperRead (twist c (-4)) - (-4)) = 0 := by
  intro a b c ha hb hc
  norm_num [twist_filter,ha,hb,hc]

theorem packet_opposite_log_signs :
    logCorrection 829 + logCorrection 821 + logCorrection 691 + logCorrection 719 < 0 ∧
    0 < logCorrection 829 + logCorrection 1097 + logCorrection 883 + logCorrection 1151 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := seven_cubic_labels
  have hn := Real.log_lt_log (by norm_num : (0:ℝ) < 821*691*719)
    (by norm_num : (821:ℝ)*691*719 < 829^3)
  have hp := Real.log_lt_log (by norm_num : (0:ℝ) < 829^3)
    (by norm_num : (829:ℝ)^3 < 1097*883*1151)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at hn hp
  unfold logCorrection display
  rw [h1,h2,h3,h4,h5,h6,h7]
  simp only [twist_filter]
  norm_num [twist,Move.coefficient] at hn hp ⊢
  constructor <;> linarith only [hn,hp]

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.seven_cubic_labels
#print axioms FieldTarget.PrimePairs.TwistPaint.two_prime_packets
#print axioms FieldTarget.PrimePairs.TwistPaint.compare_fixed_primes
#print axioms FieldTarget.PrimePairs.TwistPaint.packet_unweighted
#print axioms FieldTarget.PrimePairs.TwistPaint.packet_opposite_log_signs
