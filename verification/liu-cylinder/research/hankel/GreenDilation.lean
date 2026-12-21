import Mathlib

/-! Normalized dilation on unrestricted real functions. Composition uses
the totalized division convention at zero. Depth transfer needs p > 0. -/
namespace GreenDilation
noncomputable section
open Finset

def shift (p : ℕ) : Module.End ℝ (ℝ → ℝ) where
  toFun f s := f (p * s) / p
  map_add' f g := by
    funext s
    exact add_div _ _ _
  map_smul' c f := by
    funext s
    change c * f (p * s) / p = c * (f (p * s) / p)
    ring

theorem shift_apply (p : ℕ) (f : ℝ → ℝ) (s : ℝ) :
    shift p f s = f (p * s) / p := rfl

theorem shift_one : shift 1 = 1 := by
  apply LinearMap.ext
  intro f
  funext s
  change f ((1 : ℕ) * s) / (1 : ℕ) = f s
  simp

theorem shift_mul (p q : ℕ) : shift p * shift q = shift (p*q) := by
  apply LinearMap.ext
  intro f
  funext s
  change shift p (shift q f) s = shift (p*q) f s
  simp only [shift_apply, Nat.cast_mul, div_div,
    mul_assoc, mul_comm]

def U (S : Finset ℕ) (a : ℕ → ℝ) : Module.End ℝ (ℝ → ℝ) :=
  ∑ i ∈ S, a i • shift i

theorem U_mul (S T : Finset ℕ) (a b : ℕ → ℝ) :
    U S a * U T b =
      ∑ i ∈ S, ∑ j ∈ T, (a i * b j) • shift (i*j) := by
  unfold U
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, shift_mul]

theorem depth_iff {p : ℕ} (hp : 0 < p) (f : ℝ → ℝ) (c s : ℝ) :
    c * s < shift p f s ↔ c * (p * s) < f (p * s) := by
  rw [shift_apply, lt_div_iff₀ (by exact_mod_cast hp : 0 < (p : ℝ)), mul_assoc, mul_comm s]

theorem depth_transfer {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ} {a s : ℝ}
    (h : 0.8 * a * (p * s) < f (p * s)) : 0.8 * a * s < shift p f s :=
  (depth_iff hp f (0.8 * a) s).mpr h

theorem height_budget {p : ℕ} (hp : 3 ≤ p) {f : ℝ → ℝ} {s : ℝ}
    (h : |f (p * s)| ≤ 1/2) : |shift p f s| ≤ 1/5 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [shift_apply, abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p),
      div_le_iff₀ (by linarith : (0 : ℝ) < p)]
  linarith

#print axioms shift_apply
#print axioms shift_one
#print axioms shift_mul
#print axioms U_mul
#print axioms depth_iff
#print axioms depth_transfer
#print axioms height_budget
end
end GreenDilation
