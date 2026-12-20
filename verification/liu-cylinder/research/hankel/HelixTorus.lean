import HelixQuaternion
import HelixCrossing
import Mathlib.Tactic

/-!
The two circular coordinates of the four readings have the same radius.
The determinant identity uses the arithmetic boundary condition away from
the first prime. The two rotation identities alone hold on all quaternions.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Spin
open FieldTarget.Spire
open Triad (s ss omega omega_coords)

def minor (p q n : ℤ) := diff n * diff (p*(q*n)) - diff (p*n) * diff (q*n)

theorem minor_step {p : ℤ} (hp : p ≠ 0) (hb : Balance p) (q n : ℤ) :
    minor p q (p*n) = minor p q n := by
  have h := three_sum hp hb n
  have k := three_sum hp hb (q*n)
  unfold minor
  rw [show q*(p*n) = p*(q*n) by ring, ←mul_assoc p p, ←pow_two,
    ←mul_assoc p p, ←pow_two,
    show diff (p^2*n) = -diff n-diff (p*n) by linarith,
    show diff (p^2*(q*n)) = -diff (q*n)-diff (p*(q*n)) by linarith]
  ring

theorem minor_zero {p : ℕ} (hp : p.Prime) (hb : Balance p)
    {q : ℤ} (hq : ¬ (p:ℤ) ∣ q) (n : ℤ) : minor p q n = 0 := by
  have h := Nat.prime_iff_prime_int.mp hp
  by_cases hn : n = 0
  · simp [minor,hn]
  by_cases hd : (p:ℤ) ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [minor_step h.ne_zero hb,minor_zero hp hb hq m]
  · have hqn : ¬ (p:ℤ) ∣ q*n := fun hh => (h.dvd_or_dvd hh).elim hq hd
    rw [minor,negate_away h.ne_zero hb hqn,negate_away h.ne_zero hb hd]
    ring
termination_by n.natAbs
decreasing_by
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  subst n
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hm)

theorem relation (n : ℤ) : d n * d (6*n) = d (2*n) * d (3*n) := by
  have hh := minor_zero (p:=2) (by decide) two_balance (q:=3) (by decide) n
  norm_num only [Nat.cast_ofNat] at hh
  rw [minor,show (2:ℤ)*(3*n) = 6*n by ring,sub_eq_zero] at hh
  unfold d
  exact_mod_cast hh

def u (w : H) : ℂ := ⟨w.re+w.imK,w.imI-w.imJ⟩
def v (w : H) : ℂ := ⟨w.re-w.imK,w.imI+w.imJ⟩

theorem projections : Function.Injective (fun w : H => (u w, v w)) := by
  intro w w' hw
  simp only [Prod.mk.injEq,u,v,Complex.mk.injEq] at hw
  rcases hw with ⟨⟨a,b⟩,c,e⟩
  apply Quaternion.ext <;> linarith

theorem area (x y z h : ℝ) :
    Complex.normSq (u (encode x y z h)) - Complex.normSq (v (encode x y z h)) =
    48*(x*h-y*z) := by
  simp only [Complex.normSq_apply,u,v,encode]
  linear_combination -4*(x+2*y)*(x+2*z)*ss

theorem equal_radii (n : ℤ) : Complex.normSq (u (read n)) = Complex.normSq (v (read n)) := by
  rw [← sub_eq_zero,read,area,relation,sub_self,mul_zero]

theorem left_spin (w : H) :
    u (l*w) = clockwise*u w ∧ v (l*w) = clockwise*v w := by
  constructor <;> apply Complex.ext <;> simp [u,v,l,clockwise] <;> ring

theorem right_spin (w : H) :
    u (w*r) = omega*u w ∧ v (w*r) = clockwise*v w := by
  rw [omega_coords]
  constructor <;> apply Complex.ext <;> simp [u,v,r,clockwise] <;> ring

theorem diagonal (n : ℤ) :
    u (read (6*n)) = u (read n) ∧ v (read (6*n)) = omega * v (read n) := by
  have hc : clockwise*clockwise = omega := by
    rw [omega_coords]
    apply Complex.ext <;> simp [clockwise]
    · linarith only [ss]
    · ring
  rw [show 6*n = 2*(3*n) by ring,two,three,(left_spin _).1,(left_spin _).2,
    (right_spin _).1,(right_spin _).2,←mul_assoc,reverse_turn,one_mul,←mul_assoc,hc]
  exact ⟨rfl,rfl⟩

theorem invisible_frame {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) :
    read (36*n) = (⟨0,0,0,4*d n⟩ : H) := by
  have hh := Crossing.rays h₂ h₃
  have h₀ := (hh 0).1
  have h₁ := hh 1
  have h₂' := Crossing.diagonal h₂ h₃
  simp only [Crossing.pair,Prod.mk.injEq,pow_zero,pow_one,one_mul] at h₀ h₁ h₂'
  simp [read,encode,d,diff,h₀.1,h₀.2,h₁.1.1,h₁.1.2,h₁.2.1,h₁.2.2,h₂'.1,h₂'.2]

#print axioms minor_zero
#print axioms relation
#print axioms projections
#print axioms area
#print axioms equal_radii
#print axioms left_spin
#print axioms right_spin
#print axioms diagonal
#print axioms invisible_frame
end FieldTarget.CylinderThesis.Ellipse.Spin
