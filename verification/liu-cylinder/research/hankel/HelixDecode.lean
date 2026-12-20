import HelixTriple

/-! The sign difference and the silent count recover each turn by finite
subtraction. At a prime half-height only two measured numbers are needed. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N : ℕ} {ps : List ℕ}

theorem tilt_closed (d : ℕ) : tilt d = turnChar * (zeta : ArithmeticFunction ℤ)^(d+1) := by
  induction d with
  | zero => rw [tilt,pow_one]
  | succ d ih => rw [tilt,ih,pow_succ _ (d+1),mul_assoc]

def measuredGap (ps : List ℕ) (n : ℕ) : ℤ :=
  ((shade ps n (0 < ·)).ncard : ℤ) - (shade ps n (· < 0)).ncard

theorem gap_divisors (hi : independent ps) (hN : 0 < N) :
    measuredGap ps N = ∑ t ∈ N.divisors, chi t * ((silent ps (3 * (N/t))).ncard : ℤ) := by
  rw [measuredGap,excess_read hi hN,← tilt_eq _ hN,tilt_closed,divisor_product]
  apply sum_congr rfl
  intro t ht
  have hq := Nat.div_pos (Nat.le_of_dvd hN (Nat.mem_divisors.mp ht).1)
    (Nat.pos_of_mem_divisors ht)
  rw [silent_count hi (by positivity),quiet_floor _ hq,floor_zeta]
  rfl

theorem silent_unit (hi : independent ps) : ((silent ps (3*1)).ncard : ℤ) = 1 := by
  rw [silent_count hi (by decide),quiet_floor _ (by decide),floor_formula _ (by decide)]
  simp

theorem turn_from_counts (hi : independent ps) (hN : 0 < N) :
    chi N = measuredGap ps N -
      ∑ t ∈ N.properDivisors, chi t * ((silent ps (3 * (N/t))).ncard : ℤ) := by
  rw [gap_divisors hi hN,← Nat.cons_self_properDivisors hN.ne',sum_cons,
    Nat.div_self hN,silent_unit hi,mul_one,add_sub_cancel_right]

theorem prime_turn (hi : independent ps) {p : ℕ} (hp : p.Prime) :
    measuredGap ps p - (silent ps (3*p)).ncard = chi p := by
  rw [turn_from_counts hi hp.pos,hp.properDivisors,sum_singleton,
    show chi 1 = 1 by decide,one_mul,Nat.div_one]

#print axioms gap_divisors
#print axioms turn_from_counts
#print axioms prime_turn
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
