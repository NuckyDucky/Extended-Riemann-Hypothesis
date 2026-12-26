import TurnCriterion
/-! Residual prime powers at arbitrary shift depth. -/
namespace Plane23.Patch23

theorem depth {m x y d : ℤ} :
    Common m x y d ↔
    d ∣ D x y ∧ d ∣ m^2 ∧ d ∣ m*(2*x-y) ∧ d ∣ m*(2*y-x) := by
  have a : D (x+m) y = D x y + m^2 + m*(2*x-y) := by simp only [form]; ring
  have b : D x (y+m) = D x y + m^2 + m*(2*y-x) := by simp only [form]; ring
  have c : D (x+m) (y+m) = D x y + m^2 + m*(2*x-y) + m*(2*y-x) := by
    simp only [form]; ring
  constructor
  · intro h
    have q := cap h
    obtain ⟨r,s,t,_⟩ := h
    rw [a] at s
    rw [b] at t
    exact ⟨r,q,(dvd_add_right (dvd_add r q)).mp s,(dvd_add_right (dvd_add r q)).mp t⟩
  · rintro ⟨r,q,s,t⟩
    rw [Common,a,b,c]
    exact ⟨r,dvd_add (dvd_add r q) s,dvd_add (dvd_add r q) t,
      dvd_add (dvd_add (dvd_add r q) s) t⟩

theorem full_at_depth (p x y : ℤ) {k e : ℕ} (ke : e ≤ k) :
    Common (p^k) x y (p^e) ↔ p^e ∣ D x y := by
  have h := pow_dvd_pow p ke
  rw [depth]
  exact ⟨And.left,fun a => ⟨a,h.trans (dvd_pow_self _ (by decide : 2 ≠ 0)),
    dvd_mul_of_dvd_left h _,dvd_mul_of_dvd_left h _⟩⟩

theorem residual_test {p : ℕ} (hp : p.Prime) (hn : p ≠ 23) (sel : Missing p)
    (k : ℕ) :
    ∃ c : ℤ, D (X p) (PF.per p) = (p:ℤ)^2*c ∧
      (∀ e ≤ k, Common ((p:ℤ)^(k+2)) (X p) (PF.per p) ((p:ℤ)^(e+2)) ↔ (p:ℤ)^e ∣ c) := by
  obtain ⟨c,hc⟩ := square ((detect hp hn).mpr sel) (per_zero hp hn)
  refine ⟨c,hc,fun e he => ?_⟩
  rw [full_at_depth _ _ _ (Nat.add_le_add_right he 2),hc,pow_add,mul_comm ((p:ℤ)^e),
    mul_dvd_mul_iff_left (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))]

#print axioms depth
#print axioms full_at_depth
#print axioms residual_test
end Plane23.Patch23
