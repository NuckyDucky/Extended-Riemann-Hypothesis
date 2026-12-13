import SignedPrimePairMoon

/-! Exact imbalance for the axial and transverse planes on integer coordinates.
The proof descends by 3. The statement is homogeneous under a common scale. -/
namespace FieldTarget.PrimePairs.TwistPaint

theorem both_divisible_three (a c t : ℤ) (e : a^2 - 2*c^2 = 3*t) :
    3 ∣ a ∧ 3 ∣ c := by
  have r (x : ℤ) : (x%3 = 0 ∧ x^2%3 = 0) ∨ (x%3 ≠ 0 ∧ x^2%3 = 1) := by
    have m : x^2%3 = (x%3*(x%3))%3 := by
      rw [sq,Int.mul_emod x x]
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;>
      rw [h] at m <;> norm_num at m <;> omega
  have ha := r a
  have hc := r c
  omega

theorem three_descent (a b c d : ℤ) (e : a^2 + 3*b^2 = 2*(c^2 + 3*d^2)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  suffices h : ∀ n : ℕ, ∀ x y z w : ℤ, x^2+y^2+z^2+w^2 ≤ (n:ℤ) →
      x^2+3*y^2 = 2*(z^2+3*w^2) → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 by
    exact h (a^2+b^2+c^2+d^2).toNat a b c d (by omega) e
  intro n
  induction n with
  | zero =>
    intro x y z w le _
    norm_num at le
    have h₀ : x^2=0 ∧ y^2=0 ∧ z^2=0 ∧ w^2=0 := by
      have hx := sq_nonneg x
      have hy := sq_nonneg y
      have hz := sq_nonneg z
      have hw := sq_nonneg w
      omega
    simpa using h₀
  | succ n ih =>
    intro x y z w le he
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := both_divisible_three x z (2*w^2-y^2) (by linarith)
    obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩⟩ := both_divisible_three y w (2*v^2-u^2) (by linarith)
    push_cast at le
    have small : u^2+r^2+v^2+s^2 ≤ (n:ℤ) := by linarith [Int.natCast_nonneg n]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih u r v s small (by linarith)
    simp [h₁,h₂,h₃,h₄]

theorem equal_integer_energies (w x y z : ℤ)
    (he : 6*w^2+2*(x+y-z)^2 = 3*(x-y)^2 + (x+y+2*z)^2) :
    w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := three_descent (6*w) (2*(x+y-z)) (3*(x-y)) (x+y+2*z)
    (by linarith)
  omega

end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.both_divisible_three
#print axioms FieldTarget.PrimePairs.TwistPaint.three_descent
#print axioms FieldTarget.PrimePairs.TwistPaint.equal_integer_energies
