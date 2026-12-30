import Mathlib.Data.Nat.Basic

/-! Natural edge widths around 1,2,3,4. For diagonal 13, p goes via
vertex 2 and q via vertex 4. The remaining h bits are isolated. -/
namespace PrimeOrb.Routing29

variable {x y z t d e w h : ℕ}

def Routes (x y z t d w h : ℕ) : Prop :=
  ∃ p q : ℕ, p+q+h = d ∧ max (x+p) (z+q) + max (y+p) (t+q) ≤ w

/-- The two unused adjacent capacities are spent in pairs. -/
theorem routes_iff (h₁ : x+t+d ≤ w) (h₃ : y+z+d ≤ w)
    (h₂ : x+y ≤ w) (h₄ : z+t ≤ w) :
    Routes x y z t d w h ↔
      h ≤ d ∧ d-h ≤ (w-(x+y))/2 + (w-(z+t))/2 := by
  constructor
  · rintro ⟨p,q,hpq,hmax⟩
    have hp : x+y+2*p ≤ w := by omega
    have hq : z+t+2*q ≤ w := by omega
    omega
  · rintro ⟨hh,hcap⟩
    let p := min (d-h) ((w-(x+y))/2)
    let q := d-h-p
    have hp : x+y+2*p ≤ w := by unfold p; omega
    have hq : z+t+2*q ≤ w := by unfold q p; omega
    have he : p+q+h = d := by unfold q p; omega
    exact ⟨p,q,he,by omega⟩

theorem route (h₁ : x+t+d ≤ w) (h₃ : y+z+d ≤ w)
    (h₂ : x+y ≤ w) (h₄ : z+t ≤ w) :
    ∃ p q h : ℕ, p+q+h = d ∧ h ≤ 1 ∧ max (x+p) (z+q) + max (y+p) (t+q) ≤ w := by
  let h := d - ((w-(x+y))/2 + (w-(z+t))/2)
  have he : h ≤ 1 := by unfold h; omega
  have hr : Routes x y z t d w h := (routes_iff h₁ h₃ h₂ h₄).mpr (by unfold h; omega)
  obtain ⟨p,q,hpq,hmax⟩ := hr
  exact ⟨p,q,h,hpq,he,hmax⟩

/-- Full routing fails precisely when both opposite constraints are tight
and both adjacent slacks are odd. -/
theorem zero_iff (h₁ : x+t+d ≤ w) (h₃ : y+z+d ≤ w)
    (h₂ : x+y ≤ w) (h₄ : z+t ≤ w) :
    Routes x y z t d w 0 ↔
      ¬ (x+t+d = w ∧ y+z+d = w ∧ (w-(x+y))%2 = 1 ∧ (w-(z+t))%2 = 1) := by
  rw [routes_iff h₁ h₃ h₂ h₄]
  omega

theorem sharp : ¬ Routes 0 0 0 0 1 1 0 ∧ Routes 0 0 0 0 1 1 1 := by
  constructor
  · rintro ⟨p,q,hpq,hmax⟩
    omega
  · exact ⟨0,0,rfl,by decide⟩

/-- Diagonal 24 goes via vertex 3 (p) and vertex 1 (q). -/
theorem rotate (h₂ : x+y+e ≤ w) (h₄ : z+t+e ≤ w)
    (h₃ : y+z ≤ w) (h₁ : x+t ≤ w) :
    ∃ p q h : ℕ, p+q+h = e ∧ h ≤ 1 ∧ max (y+p) (t+q) + max (z+p) (x+q) ≤ w :=
  route (x := y) (y := z) (z := t) (t := x) (d := e) (w := w)
    (by omega) h₄ h₃ (by omega)

theorem rotate_zero_iff (h₂ : x+y+e ≤ w) (h₄ : z+t+e ≤ w)
    (h₃ : y+z ≤ w) (h₁ : x+t ≤ w) :
    Routes y z t x e w 0 ↔
      ¬ (x+y+e = w ∧ z+t+e = w ∧ (w-(y+z))%2 = 1 ∧ (w-(x+t))%2 = 1) := by
  rw [zero_iff (show y+x+e ≤ w by omega) h₄ h₃ (show t+x ≤ w by omega)]
  omega

#print axioms routes_iff
#print axioms route
#print axioms zero_iff
#print axioms sharp
#print axioms rotate
#print axioms rotate_zero_iff

end PrimeOrb.Routing29
