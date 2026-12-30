import WidthSelect

/-! ## No new prime can enter the full interval -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

namespace Frame

variable (F : Frame)

variable {F} {u : ℝ} {p : Nat.Primes}

lemma Near.moves (h : F.Near u) {x : ℝ} (xp : 0 ≤ x)
    (le : x ≤ (F.q:ℝ)*F.D) : |u*x-x| ≤ 1/4 := by
  have pos := mul_pos (zero_lt_one.trans F.qreal) F.dr
  rw [← sub_one_mul,abs_mul,abs_of_nonneg xp]
  refine (mul_le_mul h le xp (by positivity)).trans_eq ?_
  change 1 / (4*((F.q:ℝ)*F.D)) * _ = _
  field_simp
  exact div_self pos.ne'

lemma Near.size (h : F.Near u) : 3/4 ≤ u ∧ u ≤ 5/4 := by
  have one : (1:ℝ) ≤ (F.q:ℝ)*F.D := by exact_mod_cast mul_pos F.qpos F.dpos
  have e := h.moves zero_le_one one
  rw [mul_one,abs_le] at e
  constructor <;> linarith only [e]

lemma Near.target (h : F.Near u) (mem : F.atPrime u p ∈ Set.Icc (1/(F.b:ℝ)) (F.b:ℝ)) :
    F.Target p := by
  have b := F.br
  have z := F.zr
  have u0 : 0 < u := by linarith only [h.size.1]
  have endp : (F.q:ℝ)*F.D = (F.b:ℝ)^2*F.Z := by exact_mod_cast F.finish
  obtain ⟨lo,hi⟩ := mem
  unfold atPrime at lo hi
  field_simp at lo hi
  have rz : (F.Z:ℝ) ≤ (F.q:ℝ)*F.D := by
    rw [endp]
    exact_mod_cast Nat.le_mul_of_pos_left F.Z (pow_pos F.bpos 2)
  constructor
  · by_contra! ne
    have lt : (p.val:ℝ)+1 ≤ F.Z := by exact_mod_cast ne
    have d := (abs_le.mp (h.moves z.le rz)).2
    linarith only [lo,d,mul_le_mul_of_nonneg_left lt u0.le,h.size.1]
  · have ne : p.val ≠ F.q*F.D := by
      intro eq
      have dvd : F.q ∣ p.val := eq.symm ▸ dvd_mul_right F.q F.D
      rcases (Nat.dvd_prime p.property).mp dvd with a|a
      · exact F.q1.ne' a
      · exact (F.big.trans F.span).ne (a.trans eq)
    by_contra! e
    have lt : (F.q:ℝ)*F.D+1 ≤ (p.val:ℝ) := by exact_mod_cast (e.lt_of_ne ne.symm)
    have d := (abs_le.mp (h.moves (mul_pos (zero_lt_one.trans F.qreal) F.dr).le le_rfl)).1
    linarith only [hi,d,mul_le_mul_of_nonneg_left lt u0.le,h.size.1,endp]

end Frame

#print axioms Frame.Near.size
#print axioms Frame.Near.target
end OrbArithmetic.Sampling
