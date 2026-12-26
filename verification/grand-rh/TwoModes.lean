import Mathlib

/-!
# Two geometric modes from four consecutive measurements

The three minors of the two-row Hankel matrix determine the recurrence
when the leading minor is nonzero. No division by an individual mode is
needed. The final identities also cover a derivative at a repeated mode.
-/

noncomputable section
namespace GrandRH.TwoModes

def m (a b x y : ℂ) (k : ℕ) := a * x ^ k + b * y ^ k

def D (u : ℕ → ℂ) := u 0 * u 2 - u 1 ^ 2
def S (u : ℕ → ℂ) := u 0 * u 3 - u 1 * u 2
def P (u : ℕ → ℂ) := u 1 * u 3 - u 2 ^ 2

variable (a b x y : ℂ)

theorem determinant : D (m a b x y) = a * b * (x - y) ^ 2 := by
  unfold D m
  ring

theorem sum_minor : S (m a b x y) = D (m a b x y) * (x + y) := by
  unfold S D m
  ring

theorem product_minor : P (m a b x y) = D (m a b x y) * x * y := by
  unfold P D m
  ring

theorem regular_iff : D (m a b x y) ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ x ≠ y := by
  rw [determinant]
  simp [sub_ne_zero, and_assoc]

theorem recurrence (k : ℕ) :
    m a b x y (k + 2) = (x + y) * m a b x y (k + 1) - x * y * m a b x y k := by
  simp only [m, pow_succ]
  ring

theorem measured_recurrence (k : ℕ) :
    D (m a b x y) * m a b x y (k + 2) =
      S (m a b x y) * m a b x y (k + 1) - P (m a b x y) * m a b x y k := by
  rw [sum_minor, product_minor, recurrence]
  ring

theorem recover (h : D (m a b x y) ≠ 0) :
    S (m a b x y) / D (m a b x y) = x + y ∧
    P (m a b x y) / D (m a b x y) = x * y := by
  rw [sum_minor, product_minor]
  constructor <;> apply (div_eq_iff h).mpr <;> ring

theorem roots (h : D (m a b x y) ≠ 0) (t : ℂ) :
    D (m a b x y) * t ^ 2 - S (m a b x y) * t + P (m a b x y) = 0 ↔
      t = x ∨ t = y := by
  rw [sum_minor, product_minor, show D (m a b x y) * t ^ 2 -
    D (m a b x y) * (x + y) * t + D (m a b x y) * x * y =
    D (m a b x y) * (t - x) * (t - y) by ring]
  simp [mul_eq_zero, h, sub_eq_zero]

theorem unordered {c d u v : ℂ} (h : D (m a b x y) ≠ 0)
    (agree : ∀ k : ℕ, k < 4 → m a b x y k = m c d u v k) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hD : D (m a b x y) = D (m c d u v) := by
    unfold D
    rw [agree 0 (by decide), agree 1 (by decide), agree 2 (by decide)]
  have hS : S (m a b x y) = S (m c d u v) := by
    unfold S
    rw [agree 0 (by decide), agree 1 (by decide), agree 2 (by decide), agree 3 (by decide)]
  have hP : P (m a b x y) = P (m c d u v) := by
    unfold P
    rw [agree 1 (by decide), agree 2 (by decide), agree 3 (by decide)]
  have hn : D (m c d u v) ≠ 0 := hD ▸ h
  have hs : x + y = u + v := by
    rw [← (recover a b x y h).1, hS, hD, (recover c d u v hn).1]
  have hx : x = u ∨ x = v := by
    apply (roots c d u v hn x).mp
    rw [← hD, ← hS, ← hP]
    exact (roots a b x y h x).mpr (Or.inl rfl)
  rcases hx with hx | hx
  · exact Or.inl ⟨hx, by rw [hx] at hs; exact add_left_cancel hs⟩
  · exact Or.inr ⟨hx, by rw [hx, add_comm u v] at hs; exact add_left_cancel hs⟩

theorem amplitudes (h : x ≠ y) :
    (m a b x y 1 - y * m a b x y 0) / (x - y) = a ∧
    (x * m a b x y 0 - m a b x y 1) / (x - y) = b := by
  unfold m
  constructor <;> apply (div_eq_iff (sub_ne_zero.mpr h)).mpr <;> ring

/-- Applying two multipliers to the original amplitudes yields an oriented minor. -/
theorem mixed (u v : ℂ) :
    m a b x y 0 * m (a * u) (b * v) x y 1 -
      m a b x y 1 * m (a * u) (b * v) x y 0 = a * b * (x - y) * (u - v) := by
  unfold m
  ring

/-- The sign change of one amplitude reverses every minor. -/
theorem flip :
    D (m a (-b) x y) = -D (m a b x y) ∧
    S (m a (-b) x y) = -S (m a b x y) ∧
    P (m a (-b) x y) = -P (m a b x y) := by
  simp only [sum_minor, product_minor, determinant]
  constructor
  · ring
  constructor <;> ring

/-- A point evaluation and a derivative of the monomial at the same point. -/
def jet (a b x : ℂ) (k : ℕ) := a * x ^ k + b * k * x ^ (k - 1)

theorem jet_minors :
    D (jet a b x) = -b ^ 2 ∧ S (jet a b x) = -b ^ 2 * (2 * x) ∧
    P (jet a b x) = -b ^ 2 * x ^ 2 := by
  unfold D S P jet
  norm_num
  constructor <;> first | ring1 | (constructor <;> ring)

#print axioms determinant
#print axioms sum_minor
#print axioms product_minor
#print axioms regular_iff
#print axioms recurrence
#print axioms measured_recurrence
#print axioms recover
#print axioms roots
#print axioms unordered
#print axioms amplitudes
#print axioms mixed
#print axioms flip
#print axioms jet_minors
end GrandRH.TwoModes
