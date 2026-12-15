import Spire

/-! Period of the limiting pair when a regular disk misses the cap. -/
open Function
namespace Dottie
variable {X : Type*} {f : X → X} {x y : X} {a b : ℕ}

/-- Odd swaps are excluded if x never visits y, or if its clock is a multiple of four. -/
theorem detached (hx : minimalPeriod f x = a) (hy : minimalPeriod f y = b)
    (ha : 0 < a) (hb : 0 < b) (ea : a % 2 = 0) (eb : b % 2 = 0)
    (hd : (∀ i, f^[i] x ≠ y) ∨ a % 4 = 0) :
    minimalPeriod (pair f) (x,y) = clock a b := by
  have px : IsPeriodicPt f a x := hx ▸ isPeriodicPt_minimalPeriod _ _
  have py : IsPeriodicPt f b y := hy ▸ isPeriodicPt_minimalPeriod _ _
  have l := Nat.dvd_lcm_left a b
  have r := Nat.dvd_lcm_right a b
  simp only [clock, ea, eb, ite_true]
  refine first_period (Nat.lcm_pos ha hb) ?_ ?_
  · rw [pair_iter, ite_eq_left (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero ea) l))]
    exact Prod.ext (px.trans_dvd l) (py.trans_dvd r)
  intro i hi hil e
  rw [pair_iter] at e
  split at e <;> simp only [Prod.mk.injEq] at e
  · have dx := (show IsPeriodicPt f i x from e.1).minimalPeriod_dvd
    have dy := (show IsPeriodicPt f i y from e.2).minimalPeriod_dvd
    rw [hx] at dx
    rw [hy] at dy
    exact hil.not_ge (Nat.le_of_dvd hi (Nat.lcm_dvd dx dy))
  · rcases hd with hd | hd
    · exact hd i e.2
    have ret : IsPeriodicPt f (i+i) x := by
      change f^[i+i] x = x
      rw [iterate_add_apply, e.2, e.1]
    have d := ret.minimalPeriod_dvd
    rw [hx] at d
    have h4 : 4 ∣ i+i := dvd_trans (Nat.dvd_of_mod_eq_zero hd) d
    omega

theorem fan_clock : clock 390 142 = 27690 ∧ clock 142 390 = 27690 := by decide +kernel
end Dottie
