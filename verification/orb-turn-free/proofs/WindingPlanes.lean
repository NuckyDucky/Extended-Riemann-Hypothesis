import WindingBase
import TripleSplit
noncomputable section
namespace OrbWinding
open OrbCarry
set_option maxHeartbeats 1200000
def Q (u v : ℤ) := 2*u^2+3*u*v+4*v^2
def A (u v : ℤ) := u^2+u*v+6*v^2
def B (u v : ℤ) := 2*u^2+u*v+3*v^2
def line (p : ℕ) (d : ZMod p) (u v : ℤ) : Prop :=
  4*(u:ZMod p)+(3+d)*v=0

variable {p : ℕ} [Fact p.Prime]
theorem basisTest (h4 : (4:ZMod p) ≠ 0) (d : ZMod p)
    (r s t w e : ℤ) (det : r*w-s*t = e*p) (he : e^2=1)
    (c : line p d r t) (f : line p d s w) (u v : ℤ) :
    line p d u v ↔ ∃ m n : ℤ, u=r*m+s*n ∧ v=t*m+w*n := by
  unfold line at *
  constructor
  · intro h
    have dx : (p:ℤ) ∣ w*u-s*v := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      apply mul_left_cancel₀ h4
      linear_combination (w:ZMod p)*h - (v:ZMod p)*f
    have dy : (p:ℤ) ∣ r*v-t*u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      apply mul_left_cancel₀ h4
      linear_combination (v:ZMod p)*c - (t:ZMod p)*h
    obtain ⟨m,hm⟩ := dx
    obtain ⟨n,hn⟩ := dy
    have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine ⟨e*m,e*n,?_,?_⟩
    · apply mul_left_cancel₀ hp
      linear_combination e*r*hm + e*s*hn - e*u*det - (p:ℤ)*u*he
    · apply mul_left_cancel₀ hp
      linear_combination e*t*hm + e*w*hn - e*v*det - (p:ℤ)*v*he
  · rintro ⟨m,n,rfl,rfl⟩
    push_cast
    linear_combination (m:ZMod p)*c + (n:ZMod p)*f

theorem coordinates (ho : Odd p) (a b : ℤ) (hp : (p:ℤ)=B a b) :
    (∀ u v, line p (delta p) u v ↔ ∃ m n : ℤ,
      u=(a+b)*m+(2*a-2*b)*n ∧ v=(-b)*m+(-2*a-b)*n) ∧
    (∀ u v, line p (-(delta p:ZMod p)) u v ↔ ∃ m n : ℤ,
      u=(-2*b)*m+(-2*a-b)*n ∧ v=(a+b)*m+(a-b)*n) := by
  unfold B at hp
  have hb := normWitness ho a b hp
  have hd := signed p Fact.out ho a b hp
  have h0 : (0:ZMod p) = 2*(a:ZMod p)^2+a*b+3*b^2 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hp
  have hh : (2:ZMod p) ≠ 0 := ZMod.prime_ne_zero p 2 (by obtain ⟨k,hk⟩ := ho; omega)
  have h4 : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p)=2^2 by ring]; exact pow_ne_zero 2 hh
  constructor
  · refine basisTest h4 _ _ _ _ _ (-1) ?_ (by norm_num) ?_ ?_
    · linear_combination hp
    · unfold line
      push_cast
      linear_combination -hd
    · unfold line
      push_cast
      apply mul_left_cancel₀ hb
      linear_combination (-2*(a:ZMod p)-b)*hd + 4*h0
  · refine basisTest h4 _ _ _ _ _ 1 ?_ (by norm_num) ?_ ?_
    · linear_combination -hp
    · unfold line
      push_cast
      apply mul_left_cancel₀ hb
      linear_combination -((a:ZMod p)+b)*hd + 2*h0
    · unfold line
      push_cast
      apply mul_left_cancel₀ hb
      linear_combination -((a:ZMod p)-b)*hd + 2*h0

theorem energy (a b m n : ℤ) :
    Q ((a+b)*m+(2*a-2*b)*n) ((-b)*m+(-2*a-b)*n) = B a b * A m n ∧
    Q ((-2*b)*m+(-2*a-b)*n) ((a+b)*m+(a-b)*n) = B a b * B m n := by
  unfold Q A B
  constructor <;> ring

#print axioms basisTest
#print axioms coordinates
#print axioms energy
end OrbWinding
