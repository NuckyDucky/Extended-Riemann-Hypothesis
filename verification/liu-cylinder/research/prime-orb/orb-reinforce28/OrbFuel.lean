module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! ## Paying for one arithmetic grade

Here F is the cost of either input. The comparison includes the extra
unit for ≤. A known natural multiplier uses only its own binary length.
The minimum below is a claim about the displayed formulae for this
implementation, with no lower bound on arbitrary algorithms.
-/

@[expose] public section
namespace PrimeOrb.Fuel

def bill (F k : ℕ) : ℕ :=
  (F + Nat.clog 2 k + 2) * (0 + F + 3 * (F + Nat.clog 2 k + 2))

def cap (F : ℕ) := (2*F+2)*(7*F+6)

theorem polynomial (F : ℕ) : cap F = 14*F^2 + 26*F + 12 := by
  unfold cap
  ring

theorem charged {F k : ℕ} (hk : k ≤ 2^F) : bill F k ≤ cap F := by
  have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hk
  unfold bill cap
  exact Nat.mul_le_mul (by omega) (by omega)

theorem full (F : ℕ) : bill F (2^F) = cap F := by
  unfold bill cap
  rw [Nat.clog_pow 2 F (by decide)]
  ring

theorem least {F u : ℕ} : (∀ k ≤ 2^F, bill F k ≤ u) ↔ cap F ≤ u := by
  constructor
  · intro h
    rw [← full]
    exact h _ le_rfl
  · exact fun h _ hk => (charged hk).trans h

/-- Exact saving over using the full input length even for a short multiplier. -/
theorem rebate {F k : ℕ} (hk : k ≤ 2^F) :
    bill F k + (F - Nat.clog 2 k) * (10*F + 3*Nat.clog 2 k + 12) = cap F := by
  have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hk
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
  unfold bill cap
  rw [ha,Nat.add_sub_cancel_left]
  ring

theorem cover {F : ℕ} (h : 1 ≤ F) :
    (F+1+2)*(F+F+2) ≤ cap F ∧
    (F+3)*(F+F+3)+1 ≤ cap F ∧
    (F+2)*(F+F+2) ≤ cap F ∧ (F+3)*3 ≤ cap F ∧ 2*F ≤ cap F := by
  rw [polynomial]
  have hsq : 1 ≤ F^2 := one_le_pow₀ h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem cubic {F : ℕ} : cap F ≤ F^3 ↔ 16 ≤ F := by
  rw [polynomial]
  constructor
  · intro h
    by_contra hn
    have h₁ : F ≤ 15 := by omega
    have h₂ := Nat.mul_le_mul_right F h₁
    have h₃ := Nat.mul_le_mul_right (F^2) h₁
    nlinarith
  · intro h
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have id : (16+t)^3 = 14*(16+t)^2 + 26*(16+t) + 12 + (t^3+34*t^2+294*t+84) := by ring
    rw [id]
    exact Nat.le_add_right _ _

theorem quadratic {F : ℕ} : cap F ≤ 15*F^2 ↔ 27 ≤ F := by
  rw [polynomial]
  constructor
  · intro h
    by_contra hn
    have h' : F ≤ 26 := by omega
    nlinarith [Nat.mul_le_mul_right F h']
  · intro h
    nlinarith [Nat.mul_le_mul_right F h]

#print axioms polynomial
#print axioms least
#print axioms rebate
#print axioms cover
#print axioms cubic
#print axioms quadratic
end PrimeOrb.Fuel
