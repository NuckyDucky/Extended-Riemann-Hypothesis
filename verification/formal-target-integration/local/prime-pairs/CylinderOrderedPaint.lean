import CylinderComplexReadout

/-! Ordered products in two frames. The mirror swaps i and j on the
paint and reverses multiplication. Word reversal alone is different. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn MinimalCompositum Finset
open scoped Quaternion
noncomputable section

def sqSize (q : ℍ[ℝ]) := q.re^2+q.imI^2+q.imJ^2+q.imK^2

theorem size_product (p q : ℍ[ℝ]) : sqSize (p*q) = sqSize p * sqSize q := by
  simp [sqSize]
  ring

theorem unit_sides (q n m b c : ℍ[ℝ]) (hn : sqSize n = 1) (hm : sqSize m = 1)
    (hb : sqSize b = 1) (hc : sqSize c = 1) : sqSize (n*q*m) = sqSize (c*q*b) := by
  simp [size_product,hn,hm,hb,hc]

theorem ij_same_length (q : ℍ[ℝ]) :
    sqSize (I*q*J) = sqSize q ∧ sqSize (J*q*I) = sqSize q := by
  simp [sqSize,I,J]
  ring

theorem ij_equal_iff (q : ℍ[ℝ]) :
    I*q*J = J*q*I ↔ q.re = 0 ∧ q.imK = 0 := by
  rw [← sub_eq_zero]
  change ij q = 0 ↔ _
  rw [ij_coordinates]
  constructor
  · intro h
    have hr := congrArg (fun u : ℍ[ℝ] => u.re) h
    have hk := congrArg (fun u : ℍ[ℝ] => u.imK) h
    simp at hr hk
    exact ⟨hk,hr⟩
  · rintro ⟨h₁,h₂⟩
    apply Quaternion.ext <;> simp [h₁,h₂]

def ijDelta (q : ℍ[ℝ]) := (sqSize (I*q*J - J*q*I) - sqSize (I*q*J + J*q*I))/4

theorem ij_energy (q : ℍ[ℝ]) :
    ijDelta q = q.re^2 + q.imK^2 - q.imI^2 - q.imJ^2 := by
  simp [ijDelta,sqSize,I,J]
  ring

theorem individual_ij_balance (p : ℕ) (b : ℝ) : ijDelta (twist p b) = 0 := by
  rw [ij_energy]
  simp only [twist]
  split_ifs <;> ring

theorem pair_ij_energy (a b c d : ℝ) :
    ijDelta (fourMass a b c d) = 8*(a*d+b*c) := by
  rw [ij_energy]
  norm_num [fourMass,twist]
  ring

theorem ij_window_131 : ijDelta (wholePaint 131) < 0 := by
  rw [shell131_quaternion,pair_ij_energy]
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 71*131)
    (by norm_num : (71:ℝ)*131 < 101^2)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at h
  push_cast at h
  have hx := Real.log_lt_log (by norm_num : (0:ℝ) < 73) (by norm_num : (73:ℝ) < 127)
  have h₁ := mul_lt_mul_of_pos_left h (Real.log_pos (by norm_num : (1:ℝ) < 73))
  have h₂ := mul_lt_mul_of_pos_right hx (Real.log_pos (by norm_num : (1:ℝ) < 101))
  linarith only [h₁,h₂]

def nm (q : ℍ[ℝ]) := normalN*q*normalM
def mo (q : ℍ[ℝ]) := normalM*q*normalO
def om (q : ℍ[ℝ]) := normalO*q*normalM

theorem frames (q : ℍ[ℝ]) :
    nm q = ⟨(q.re+q.imI+q.imJ-q.imK)/2,(q.re+q.imI-q.imJ+q.imK)/2,
        (q.re-q.imI-q.imJ-q.imK)/2,(-q.re+q.imI-q.imJ-q.imK)/2⟩ ∧
    mo q = ⟨(q.re+q.imI+q.imJ-q.imK)/2,(q.re-q.imI+q.imJ+q.imK)/2,
        (q.re+q.imI-q.imJ+q.imK)/2,(-q.re+q.imI+q.imJ+q.imK)/2⟩ ∧
    om q = ⟨(q.re-q.imI-q.imJ+q.imK)/2,(-q.re-q.imI+q.imJ+q.imK)/2,
        (-q.re+q.imI-q.imJ+q.imK)/2,(q.re+q.imI+q.imJ+q.imK)/2⟩ := by
  have h (x : ℝ) : Real.sqrt 2 ^ 2 * x = 2*x := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨?_,?_,?_⟩ <;> apply Quaternion.ext <;>
    simp [nm,mo,om,normalN,ell,normalM,normalO] <;>
    nlinarith only [h q.re,h q.imI,h q.imJ,h q.imK]

theorem shared_side (q : ℍ[ℝ]) :
    sqSize (nm q + om q) = sqSize q ∧ sqSize (nm q - om q) = 3 * sqSize q := by
  rw [(frames q).1,(frames q).2.2]
  constructor <;> simp [sqSize] <;> ring

theorem mirror_frame :
    mirror normalN = -normalN ∧ mirror normalM = -normalO ∧ mirror normalO = -normalM := by
  refine ⟨?_,?_,?_⟩ <;> apply Quaternion.ext <;> simp [mirror,normalN,ell,normalM,normalO]

theorem second_frame (q : ℍ[ℝ]) : mirror normalO * q * mirror normalM = mo q := by
  rw [mirror_frame.2.2,mirror_frame.2.1,neg_mul,neg_mul_neg,mo]

theorem mirror_difference (q : ℍ[ℝ]) :
    nm q - mo q = ⟨0,q.imI-q.imJ,-(q.imI+q.imK),-(q.imJ+q.imK)⟩ := by
  rw [(frames q).1,(frames q).2.1]
  apply Quaternion.ext <;> simp <;> ring

theorem mirror_energy (q : ℍ[ℝ]) :
    sqSize (nm q - mo q) = 3 * size2 (across q) ∧
    sqSize (nm q + mo q) = 4 * size2 (along q) + size2 (across q) := by
  rw [(frames q).1,(frames q).2.1,(two_energies _).1,(two_energies _).2]
  constructor <;> simp [sqSize] <;> ring

theorem ordered_scores (q : ℍ[ℝ]) :
    2*(nm q).re = upperRead q ∧ 2*(mo q).re = upperRead q ∧
    2*(om q).re = 2*q.re - upperRead q := by
  rw [(frames q).1,(frames q).2.1,(frames q).2.2,read_xyz]
  dsimp
  exact ⟨by ring,by ring,by ring⟩

theorem full_reflection (q : ℍ[ℝ]) :
    mirror (nm q) = normalO * mirror q * normalN ∧
    upperRead (mirror q) = upperRead q ∧
    (nm (mirror q) - mo (mirror q)).imI = -(nm q - mo q).imI := by
  unfold nm
  constructor
  · rw [mirror_reverses_product,mirror_reverses_product,mirror_frame.1,
      mirror_frame.2.1, mul_neg,neg_mul_neg,mul_assoc]
  · change upperRead (mirror q) = upperRead q ∧
      (nm (mirror q) - mo (mirror q)).imI = -(nm q - mo q).imI
    rw [read_xyz,read_xyz,mirror_difference,mirror_difference]
    constructor <;> simp [mirror]
    ring

theorem reverse_order (q : ℍ[ℝ]) :
    2*(normalM*q*normalN).re = 2*q.re - upperRead q := by
  have h (x : ℝ) : Real.sqrt 2 ^ 2 * x = 2*x := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [read_xyz]
  simp [normalN,ell,normalM]
  nlinarith only [h q.re,h q.imI,h q.imJ,h q.imK]

theorem recover_sandwich (q : ℍ[ℝ]) : normalN * nm q * normalM = q := by
  calc
    _ = normalN^2 * q * normalM^2 := by simp [nm,pow_two,mul_assoc]
    _ = q := by rw [normals_squares.1,normals_squares.2.1]; simp

theorem order_at_prime (p : ℕ) (b : ℝ) :
    2*(nm (twist p b)).re = (if p%12 = 1 then 4*b else 0) ∧
    2*(normalM * twist p b * normalN).re = (if p%12 = 1 then -2*b else 2*b) := by
  rw [(ordered_scores _).1,reverse_order,twist_filter]
  dsimp [twist]
  split <;> constructor <;> ring

theorem sandwich_field_window (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    (∑ p ∈ shell m,
      let q := twist p (2 * signedPrimeCoefficient P p * Real.log p)
      2 * (nm q).re) = score (weight CommutatorField Upper) m := by
  refine sum_congr rfl (fun p hp => ?_)
  dsimp only
  rw [(ordered_scores _).1,field_read P hm hp]

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.size_product
#print axioms FieldTarget.PrimePairs.TwistPaint.unit_sides
#print axioms FieldTarget.PrimePairs.TwistPaint.ij_same_length
#print axioms FieldTarget.PrimePairs.TwistPaint.ij_equal_iff
#print axioms FieldTarget.PrimePairs.TwistPaint.ij_energy
#print axioms FieldTarget.PrimePairs.TwistPaint.individual_ij_balance
#print axioms FieldTarget.PrimePairs.TwistPaint.pair_ij_energy
#print axioms FieldTarget.PrimePairs.TwistPaint.ij_window_131
#print axioms FieldTarget.PrimePairs.TwistPaint.frames
#print axioms FieldTarget.PrimePairs.TwistPaint.shared_side
#print axioms FieldTarget.PrimePairs.TwistPaint.mirror_frame
#print axioms FieldTarget.PrimePairs.TwistPaint.second_frame
#print axioms FieldTarget.PrimePairs.TwistPaint.mirror_difference
#print axioms FieldTarget.PrimePairs.TwistPaint.mirror_energy
#print axioms FieldTarget.PrimePairs.TwistPaint.ordered_scores
#print axioms FieldTarget.PrimePairs.TwistPaint.full_reflection
#print axioms FieldTarget.PrimePairs.TwistPaint.reverse_order
#print axioms FieldTarget.PrimePairs.TwistPaint.recover_sandwich
#print axioms FieldTarget.PrimePairs.TwistPaint.order_at_prime
#print axioms FieldTarget.PrimePairs.TwistPaint.sandwich_field_window
