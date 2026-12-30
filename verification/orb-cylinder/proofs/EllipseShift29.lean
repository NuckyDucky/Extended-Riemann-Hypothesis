import HelixCorners
import EllipseCurvature
import EllipseInert
import HelixTracePopulation
import Mathlib.Tactic

/-! Forward identities for the actual two integer ellipse counts.
The multiplier n is arbitrary and can contain every selected prime. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Shift29

theorem forward {p : ℤ} (hp : p ≠ 0) (bp : Balance p) (n : ℤ) :
    reps A (p^2*n) + reps A n = 2*reps B (p*n) ∧
    reps B (p^2*n) + reps B n = reps A (p*n) + reps B (p*n) := by
  obtain ⟨a,b⟩ := bp (p*n)
  rw [(overlap_count p hp A (A_scale p) n).1] at a
  rw [(overlap_count p hp B (B_scale p) n).1] at b
  rw [pow_two, mul_assoc]
  exact ⟨a.trans (two_mul _).symm,b⟩

theorem exchange {p : ℤ} (hp : p ≠ 0) (bp : Balance p) (n : ℤ) :
    reps A n = reps B (p*n)+reps B (p^2*n)-reps B (p^3*n) ∧
    2*reps B n = reps A n+reps A (p*n)+reps A (p^2*n)-reps A (p^3*n) := by
  obtain ⟨a,b⟩ := forward hp bp n
  obtain ⟨c,d⟩ := lifting hp bp n
  unfold rise mass at c d
  constructor <;> omega

theorem quartic {p : ℤ} (hp : p ≠ 0) (bp : Balance p) (n : ℤ) :
    reps A (p^4*n)+reps A n = reps A (p^3*n)+reps A (p*n) ∧
    reps B (p^4*n)+reps B n = reps B (p^3*n)+reps B (p*n) := by
  obtain ⟨a,b⟩ := lifting hp bp n
  obtain ⟨c,d⟩ := lifting hp bp (p*n)
  rw [← mul_assoc, ← pow_succ, show (3:ℕ)+1 = 4 by decide, mass_step hp bp] at c d
  constructor <;> omega

theorem trade {p q : ℤ} (hp : p ≠ 0) (bp : Balance p)
    (hq : q ≠ 0) (bq : Balance q) (n : ℤ) :
    reps A (p^2*q*n) + reps A (q*n) = reps A (p*q^2*n) + reps A (p*n) ∧
    reps B (p^2*q*n) + reps B (q*n) = reps B (p*q^2*n) + reps B (p*n) := by
  obtain ⟨a,b⟩ := forward hp bp (q*n)
  obtain ⟨c,d⟩ := forward hq bq (p*n)
  rw [show q^2*(p*n) = p*q^2*n by ring,
      show q*(p*n) = p*(q*n) by ring] at c d
  rw [mul_assoc (p^2) q n]
  exact ⟨a.trans c.symm,b.trans d.symm⟩

theorem triangle {p q r : ℤ} (hp : p ≠ 0) (bp : Balance p)
    (hq : q ≠ 0) (bq : Balance q) (hr : r ≠ 0) (br : Balance r) (n : ℤ) :
    reps A (p*q^2*n) + reps A (q*r^2*n) + reps A (r*p^2*n) =
      reps A (p^2*q*n) + reps A (q^2*r*n) + reps A (r^2*p*n) ∧
    reps B (p*q^2*n) + reps B (q*r^2*n) + reps B (r*p^2*n) =
      reps B (p^2*q*n) + reps B (q^2*r*n) + reps B (r^2*p*n) := by
  obtain ⟨a,b⟩ := trade hp bp hq bq n
  obtain ⟨c,d⟩ := trade hq bq hr br n
  obtain ⟨e,f⟩ := trade hr br hp bp n
  constructor <;> omega

theorem turn13 : Balance 13 := by
  have h : Prime (13:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)
  exact other_balance (x:=2) (y:=1) h (by decide) (by decide) (by decide)

theorem triangle_2_3_13 (n : ℤ) :
    reps A (18*n) + reps A (507*n) + reps A (52*n) =
      reps A (12*n) + reps A (117*n) + reps A (338*n) ∧
    reps B (18*n) + reps B (507*n) + reps B (52*n) =
      reps B (12*n) + reps B (117*n) + reps B (338*n) := by
  simpa only [show (2:ℤ)*3^2=18 by decide,show (3:ℤ)*13^2=507 by decide,
    show (13:ℤ)*2^2=52 by decide,show (2:ℤ)^2*3=12 by decide,
    show (3:ℤ)^2*13=117 by decide,show (13:ℤ)^2*2=338 by decide] using
    triangle (by decide) two_balance (by decide) three_balance (by decide) turn13 n

#print axioms forward
#print axioms exchange
#print axioms quartic
#print axioms trade
#print axioms triangle
#print axioms triangle_2_3_13
end FieldTarget.CylinderThesis.Ellipse.Shift29
