import HelixCorners
import Mathlib.Tactic

/-! Three shifts sharing a second-order recurrence have vanishing
alternating sum. Neither primality nor independence of the axes is needed. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Alternating29

def law (F : ℤ → ℤ) (c p : ℤ) : Prop :=
  ∀ n : ℤ, F (p^2*n) = c*F (p*n) - F n

def alt (F : ℤ → ℤ) (p q r n : ℤ) (i j k : ℕ) : ℤ :=
    F (p^i*(q^j*(r^k*n))) + F (q^i*(r^j*(p^k*n))) + F (r^i*(p^j*(q^k*n)))
  - F (p^i*(r^j*(q^k*n))) - F (q^i*(p^j*(r^k*n))) - F (r^i*(q^j*(p^k*n)))

theorem extend {F : ℤ → ℤ} {p c : ℤ} (h : law F c p) (i : ℕ) (n : ℤ) :
    F (p^(i+2)*n) = c*F (p^(i+1)*n) - F (p^i*n) := by
  rw [show p^(i+2)*n = p^2*(p^i*n) by rw [pow_add]; ring,
      show p^(i+1)*n = p*(p^i*n) by rw [pow_succ',mul_assoc]]
  exact h _

theorem rotate (F : ℤ → ℤ) (p q r n : ℤ) (i j k : ℕ) :
    alt F p q r n i j k = alt F p q r n j k i := by
  simp only [alt,mul_comm,mul_left_comm,mul_assoc]
  ring

theorem vanish {F : ℤ → ℤ} {c p q r : ℤ}
    (hp : law F c p) (hq : law F c q) (hr : law F c r)
    (n : ℤ) (i j k : ℕ) : alt F p q r n i j k = 0 := by
  have line (u v : ℕ)
      (h₀ : alt F p q r n 0 u v = 0) (h₁ : alt F p q r n 1 u v = 0)
      (t : ℕ) : alt F p q r n t u v = 0 := by
    induction t using Nat.twoStepInduction with
    | zero => exact h₀
    | one => exact h₁
    | more t ha hb =>
      have hs : alt F p q r n (t+2) u v =
          c * alt F p q r n (t+1) u v - alt F p q r n t u v := by
        simp only [alt,extend hp t,extend hq t,extend hr t]
        ring
      rw [hs,ha,hb,mul_zero,sub_zero]
  have base (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) (t : ℕ) :
      alt F p q r n t u v = 0 := by
    apply line
    all_goals
      interval_cases u <;> interval_cases v <;>
        simp only [alt,mul_comm,mul_left_comm,mul_assoc] <;> ring
  have face (v : ℕ) (hv : v ≤ 1) (u t : ℕ) :
      alt F p q r n t u v = 0 := by
    apply line
    · rw [rotate]
      exact base v 0 hv (by decide) u
    · rw [rotate]
      exact base v 1 hv (by decide) u
  apply line
  · rw [rotate]
    exact face 0 (by decide) k j
  · rw [rotate]
    exact face 1 (by decide) k j

theorem mass_law {p : ℤ} (hp : p ≠ 0) (bp : Balance p) : law mass 2 p := by
  intro n
  have h := mass_step hp bp n
  unfold rise at h
  rw [pow_two,mul_assoc]
  omega

theorem diff_law {p : ℤ} (hp : p ≠ 0) (bp : Balance p) : law diff (-1) p := by
  intro n
  have h := three_sum hp bp n
  omega

theorem ellipses {p q r : ℤ} (hp : p ≠ 0) (bp : Balance p)
    (hq : q ≠ 0) (bq : Balance q) (hr : r ≠ 0) (br : Balance r)
    (n : ℤ) (i j k : ℕ) :
    alt (reps A) p q r n i j k = 0 ∧ alt (reps B) p q r n i j k = 0 := by
  have h₁ := vanish (mass_law hp bp) (mass_law hq bq) (mass_law hr br) n i j k
  have h₂ := vanish (diff_law hp bp) (diff_law hq bq) (diff_law hr br) n i j k
  unfold alt mass at h₁
  unfold alt diff at h₂
  unfold alt
  constructor <;> omega

#print axioms vanish
#print axioms ellipses
end FieldTarget.CylinderThesis.Ellipse.Alternating29
