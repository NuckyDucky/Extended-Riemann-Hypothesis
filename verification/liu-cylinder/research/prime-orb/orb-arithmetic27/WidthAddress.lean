import WidthTiles
import Mathlib.Data.Nat.Log

/-! ## Every prime in range determines a different cell -/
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

def Target (p : Nat.Primes) := F.Z ≤ p.val ∧ p.val < F.q*F.D

structure Address (p : Nat.Primes) (i a : ℕ) : Prop where
  hit : F.Target p
  start : F.D < i
  stop : i < F.q*F.D
  level : a ≤ F.r
  val : F.q^a * i = F.q^F.r * p.val

variable {F} {p p' : Nat.Primes} {i a c : ℕ}

lemma Address.mem (u : F.Address p i a) : i ∈ F.indices :=
  mem_Ico.mpr ⟨u.start.le,u.stop⟩

lemma Target.above (u : F.Target p) : F.q < p.val := F.large.trans_le u.1

lemma Target.ndvd (u : F.Target p) : ¬ F.q ∣ p.val := by
  intro h
  rcases (Nat.dvd_prime p.property).mp h with e|e
  · exact F.q1.ne' e
  · exact u.above.ne e

theorem Target.address (u : F.Target p) : ∃ i a, F.Address p i a := by
  let a := Nat.log F.q (p.val / F.Z)
  have nz : p.val / F.Z ≠ 0 := (Nat.div_pos u.1 F.zpos).ne'
  have low : F.q^a * F.Z ≤ p.val := (Nat.le_div_iff_mul_le F.zpos).mp
    (Nat.pow_log_le_self _ nz)
  have high : p.val < F.q^(a+1) * F.Z := (Nat.div_lt_iff_lt_mul F.zpos).mp
    (Nat.lt_pow_succ_log_self F.q1 _)
  have ar : a ≤ F.r := by
    by_contra! e
    have le := Nat.mul_le_mul_right F.Z (Nat.pow_le_pow_right F.qpos e)
    rw [pow_succ',mul_assoc,← F.tiles] at le
    exact u.2.not_ge (le.trans low)
  have strict : F.q^a * F.Z < p.val := low.lt_of_ne (by
    intro e
    apply u.ndvd
    rw [← e]
    exact dvd_mul_of_dvd_right F.multiple _)
  let i := F.q^(F.r-a) * p.val
  have eq : F.q^a * i = F.q^F.r * p.val := by
    unfold i
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ar]
  have left : F.q^a * F.D < F.q^a * i := by
    rw [eq,F.tiles,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left strict (pow_pos F.qpos _)
  have right : F.q^a * i < F.q^a * (F.q*F.D) := by
    rw [eq,F.tiles,← mul_assoc (F.q^a),← pow_succ,mul_left_comm (F.q^(a+1))]
    exact Nat.mul_lt_mul_of_pos_left high (pow_pos F.qpos _)
  exact ⟨i,a,u,Nat.lt_of_mul_lt_mul_left left,Nat.lt_of_mul_lt_mul_left right,ar,eq⟩

lemma Address.le_level (u : F.Address p i a) (v : F.Address p' i c) : c ≤ a := by
  by_contra! h
  have eq : p'.val = F.q^(c-a) * p.val := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos F.qpos F.r)
    rw [← v.val,mul_left_comm,← u.val,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
  apply v.hit.ndvd
  rw [eq]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

theorem Address.unique (u : F.Address p i a) (v : F.Address p' i c) :
    p = p' ∧ a = c := by
  have ac := le_antisymm (v.le_level u) (u.le_level v)
  refine ⟨Subtype.ext (Nat.eq_of_mul_eq_mul_left (pow_pos F.qpos F.r) ?_),ac⟩
  rw [← u.val,← v.val,ac]

end Frame

#print axioms Frame.Target.address
#print axioms Frame.Address.unique
end OrbArithmetic.Sampling
