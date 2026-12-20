import LiuSlice
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Pass from a convergent dilated series to its *finite* signed sum.
There is no interchange of infinite sums. Only a fixed number
of subtractions are applied to the original convergence statement.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Finset

def compact (q : ℝ) (Z : ℝ → ℝ) (x : ℝ) := op q Z x - op q Z (q*x)

def Series (w : ℕ → ℝ) (G Z : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → HasSum (fun n : ℕ => w n * G (x / (n:ℝ))) (Z x)

variable {q x : ℝ} {w : ℕ → ℝ} {G Z : ℝ → ℝ}

theorem Series.step_sum (h : Series w G Z) (hq : 0 < q) (a : ℝ) :
    Series w (step q a G) (step q a Z) := by
  intro y hy
  have H := (h (q*y) (mul_pos hq hy)).sub ((h y hy).mul_left a)
  have eqn : (fun n : ℕ => w n * step q a G (y / (n:ℝ))) =
      (fun n : ℕ => w n * G (q*y / (n:ℝ)) - a * (w n * G (y / (n:ℝ)))) := by
    funext n
    unfold step
    rw [← mul_div_assoc q y]
    ring
  rw [eqn]
  exact H

theorem Series.window_sum (h : Series w F Z) (hq : 0 < q) :
    Series w (signed q) (compact q Z) := by
  have h1 := (h.step_sum hq q⁻¹).step_sum hq q⁻¹
  have h2 := (h1.step_sum hq 1).step_sum hq q
  have h3 : Series w (op q F) (op q Z) := (h2.step_sum hq (q^2)).step_sum hq (q^3)
  intro y hy
  have H := (h3 y hy).sub (h3 _ (mul_pos hq hy))
  have eqn : (fun n : ℕ => w n * signed q (y/(n:ℝ))) =
      (fun n : ℕ => w n * op q F (y/(n:ℝ)) - w n * op q F (q*y/(n:ℝ))) := by
    funext n
    unfold signed window
    rw [← mul_div_assoc q y]
    ring
  rw [eqn]
  exact H

def shell (q x : ℝ) (N : ℕ) :=
  (range N).filter fun (n : ℕ) => x < (n : ℝ) ∧ (n : ℝ) < q^7*x

theorem exact_cut (h : Series w F Z) (hw : w 0 = 0)
    (hq : 1 ≤ q) (hx : 0 < x) (N : ℕ) (hn : q^7*x ≤ (N:ℝ)) :
    compact q Z x = ∑ n ∈ shell q x N, w n * signed q (x/(n:ℝ)) := by
  rw [← (h.window_sum (zero_lt_one.trans_le hq) x hx).tsum_eq]
  apply tsum_eq_sum
  intro n hnot
  by_cases hz : n = 0
  · simp [hz,hw]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hf : signed q (x/(n:ℝ)) = 0 := by
    by_contra hne
    have hb := prime_support hq hx hp hne
    have hlt : (n:ℝ) < (N:ℝ) := hb.2.trans_le hn
    have hlt' : n < N := by exact_mod_cast hlt
    exact hnot (mem_filter.mpr ⟨mem_range.mpr hlt',hb⟩)
  rw [hf, mul_zero]

theorem center_free (q b : ℝ) (Z : ℝ → ℝ) :
    op q (fun y => Z (q*y) - Z y - b) = step q 1 (op q Z) := by
  have h : three q 1 q⁻¹ q⁻¹ (fun y => Z (q*y) - Z y - b) =
      three q 1 q⁻¹ q⁻¹ (step q 1 Z) := by
    funext y
    unfold three step
    ring
  unfold op
  rw [h,slide,slide]

theorem compact_eq (q b : ℝ) (Z : ℝ → ℝ) (x : ℝ) :
    compact q Z x = -op q (fun y => Z (q*y) - Z y - b) x := by
  rw [center_free]
  unfold compact step
  ring

#print axioms Series.step_sum
#print axioms Series.window_sum
#print axioms exact_cut
#print axioms center_free
#print axioms compact_eq
end Scott.Endpoint.Slice
