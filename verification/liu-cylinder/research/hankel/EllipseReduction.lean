import EllipseCycle
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
A discriminant -23 form with positive leading coefficient takes the value
one or two. Descent uses a translated second basis vector followed by a
swap. Applied to the norm restricted to one isotropic line modulo an odd
prime, this gives the two possible representations of that prime.
-/
namespace FieldTarget.CylinderThesis.Ellipse

def quad (a b c x y : ℤ) := a*x^2 + b*x*y + c*y^2

theorem reduce23 {a b c : ℤ} (ha : 0 < a) (hd : 4*a*c-b^2 = 23) :
    ∃ x y : ℤ, quad a b c x y = 1 ∨ quad a b c x y = 2 := by
  by_cases h₀ : a ≤ 2
  · refine ⟨1,0,?_⟩
    simp [quad]
    omega
  let t := (a-b)/(2*a)
  let r := b+2*a*t
  let u := a*t^2+b*t+c
  have hr : -a < r ∧ r ≤ a := by
    have hm := Int.emod_add_mul_ediv (a-b) (2*a)
    have h₁ := Int.emod_nonneg (a-b) (show 2*a ≠ 0 by omega)
    have h₂ := Int.emod_lt_of_pos (a-b) (show 0 < 2*a by omega)
    change (a-b)%(2*a)+2*a*t = a-b at hm
    unfold r
    omega
  have hd' : 4*u*a-r^2 = 23 := by
    unfold u r
    linear_combination hd
  have hu : 0 < u := by
    by_contra! h
    nlinarith [sq_nonneg r,mul_nonpos_of_nonpos_of_nonneg h ha.le]
  have hu' : u < a := by
    by_contra! e
    have hle := mul_nonneg (show 0 ≤ a-r by omega) (show 0 ≤ a+r by omega)
    have hbig : 9 ≤ a^2 := by nlinarith [show 3 ≤ a by omega]
    nlinarith [mul_le_mul_of_nonneg_right e ha.le]
  obtain ⟨x,y,he⟩ := reduce23 hu hd'
  refine ⟨t*x+y,x,?_⟩
  rwa [show quad a b c (t*x+y) x = quad u r a x y by unfold quad u r;ring]
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr hu'

theorem isotropic_rep {p : ℤ} (hp : Prime p) (hpos : 0 < p) (h2 : ¬p ∣ 2)
    {t : ℤ} (ht : p ∣ t^2+23) : (∃ v, A v = p) ∨ (∃ v, B v = p) := by
  obtain ⟨a,b,he⟩ := hp.coprime_iff_not_dvd.mpr h2
  let z := b*(t-1)
  have hz : p ∣ 2*z+1-t := by
    refine ⟨-a*(t-1),?_⟩
    unfold z
    linear_combination (t-1)*he
  have h4 : p ∣ 2^2 * A (z,1) := by
    rw [show 2^2 * A (z,1) = (t^2+23) + (2*z+1-t)*(2*z+1+t) by simp only [A]; ring]
    exact dvd_add ht (dvd_mul_of_dvd_left hz _)
  obtain ⟨c,hc⟩ := (hp.dvd_or_dvd h4).resolve_left (fun h => h2 (hp.dvd_of_dvd_pow h))
  have hd : 4*p*c - (2*z+1)^2 = 23 := by
    simp only [A] at hc
    linear_combination -4*hc
  obtain ⟨x,y,hr⟩ := reduce23 hpos hd
  let w : Grid := (p*x+z*y,y)
  have hw : A w = p*quad p (2*z+1) c x y := by
    simp only [A] at hc
    simp only [w,A,quad]
    linear_combination y^2*hc
  rcases hr with h|h
  · exact Or.inl ⟨w,by rw [hw,h,mul_one]⟩
  · right
    have hw' : w ∈ shell A (2*p) := by
      change A w = 2*p
      rw [hw,h,mul_comm]
    rw [←coverA] at hw'
    rcases hw' with ⟨v,hv,_⟩|⟨v,hv,_⟩ <;> exact ⟨v,hv⟩

#print axioms reduce23
#print axioms isotropic_rep
end FieldTarget.CylinderThesis.Ellipse
