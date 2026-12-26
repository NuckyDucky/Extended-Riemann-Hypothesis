import OrderedRead
/-! Four translates of the relative determinant. The alternating readout
comes from Nick's moving frame, OrderedRead.lean. The discriminant
calculation is adapted from Plane23.vandermonde (TurnTrace.lean). -/
namespace Plane23
namespace Patch23
open scoped Quaternion
local instance : DecidableEq (Fin 2) := instDecidableEqFin 2

def D (x y : ℤ) : ℤ := (plane x y 0).det

theorem form (x y : ℤ) : D x y = x^2 - x*y + y^2 := by
  rw [D,(factor _ _ _).2,energy]; ring

def Common (p x y d : ℤ) : Prop :=
  d ∣ D x y ∧ d ∣ D (x+p) y ∧ d ∣ D x (y+p) ∧ d ∣ D (x+p) (y+p)

theorem difference (p x y : ℤ) :
    D (x+p) y + D x (y+p) - D x y - D (x+p) (y+p) = p^2 := by
  simp only [form]; ring

theorem cap {p x y d : ℤ} (h : Common p x y d) : d ∣ p^2 := by
  rw [← difference p x y]
  exact dvd_sub (dvd_sub (dvd_add h.2.1 h.2.2.1) h.1) h.2.2.2

theorem square {p x y : ℤ} (a : p ∣ x) (b : p ∣ y) : p^2 ∣ D x y := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  refine ⟨D u v,?_⟩
  simp only [form]; ring

/-- Exact divisors of the four integers, even when a single row has
arbitrarily large excess valuations. The second coordinate vanishes mod p. -/
theorem exact_common {p x y d : ℤ} (hp : Prime p) (hy : p ∣ y) :
    Common p x y d ↔ d ∣ (if p ∣ x then p^2 else 1) := by
  by_cases hx : p ∣ x
  · rw [ite_eq_left hx]
    have a := dvd_add hx (dvd_refl p)
    have b := dvd_add hy (dvd_refl p)
    exact ⟨cap,fun h => ⟨h.trans (square hx hy),h.trans (square a hy),
      h.trans (square hx b),h.trans (square a b)⟩⟩
  rw [ite_eq_right hx]
  constructor
  · intro h
    have nd : ¬ p ∣ D x y := by
      intro t
      rw [form] at t
      have u := dvd_add (dvd_sub t (hy.trans (dvd_pow_self y (by decide : 2 ≠ 0))))
        (dvd_mul_of_dvd_right hy x)
      rw [add_sub_cancel_right,sub_add_cancel] at u
      exact hx (hp.dvd_of_dvd_pow u)
    have co : IsCoprime (p^2) (D x y) := (hp.coprime_iff_not_dvd.mpr nd).pow_left
    exact (co.isUnit_of_dvd' (cap h) h.1).dvd
  · intro h
    have u := isUnit_of_dvd_one h
    exact ⟨u.dvd,u.dvd,u.dvd,u.dvd⟩

/-- The squared ordered reading, independent of a choice of orientation. -/
theorem read_square {A : Type*} [CommRing A] {x y z : A} (h : PF.Triple x y z) (n : ℕ) :
    (PF.frame x y z * PF.frame (x^n) (y^n) (z^n) * normal A).re ^ 2 =
      9 * (-23 * (coeff n:A)^2) := by
  have m : (x-y)*(x-z) = 3*x^2-1 := by linear_combination h.pairs - 2*x*h.sum
  have t : (y-z)^2 = 4-3*x^2 := by
    linear_combination (3*x+y+z)*h.sum - 4*h.pairs
  have e : ((x-y)*(y-z)*(z-x))^2 = -23 := by
    rw [show (x-y)*(y-z)*(z-x) = -((x-y)*(x-z))*(y-z) by ring,
      mul_pow,neg_sq,m,t]
    linear_combination -27*(x^3-x+1)*h.roots.1
  rw [(remembers _ _ _ _ _ _).2.1,ordered_power h,mul_pow,mul_pow,e]
  ring

#print axioms exact_common
#print axioms read_square
end Patch23
end Plane23
