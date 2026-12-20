import PairGapRecurrence
import PairGapDirection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The pair recurrence computes the whole double series, with no
rearrangement of a conditionally convergent zero sum. -/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open Filter Topology

variable {ι : Type*} {a : ℕ → ℝ} {m z : ι → ℂ}

def Realizes (a : ℕ → ℝ) (m z : ι → ℂ) : Prop :=
  ∀ i : ℕ, HasSum (fun u => m u * z u^i) (ladder a i 0 : ℂ)

private theorem product_sum {f g : ι → ℂ} {x y : ℂ} (h : HasSum f x) (k : HasSum g y) :
    HasSum (fun p : ι × ι => f p.1 * g p.2) (x*y) :=
  h.mul k (summable_mul_of_summable_norm (f := f) (g := g)
    h.summable.norm k.summable.norm)

theorem pair_sum (h : Realizes a m z) (n i j : ℕ) :
    HasSum (fun p : ι × ι => masses m p * (bases z p)^n * (z p.1)^i * (z p.2)^j)
      (pair a n i j : ℂ) := by
  induction n generalizing i j with
  | zero =>
    have ht := product_sum (h i) (h j)
    rw [pair,Complex.ofReal_mul]
    refine ht.congr_fun fun p => ?_
    simp only [masses,pow_zero]
    ring
  | succ n ih =>
    rw [pair,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    have ht := ((((ih i j).sub (ih (i+2) j)).add
      ((ih (i+1) (j+1)).mul_left 2)).sub (ih i (j+2)))
    refine ht.congr_fun fun p => ?_
    rw [show bases z p ^ (n+1) = bases z p ^ n * (1-(z p.1-z p.2)^2) by
      rw [pow_succ]; rfl]
    simp only [pow_add,pow_one]
    ring

theorem pair_eq_full (h : Realizes a m z) (n : ℕ) :
    pair a n 0 0 = full m z n := by
  have hs := (Complex.hasSum_re (pair_sum h n 0 0)).tsum_eq
  simpa only [full,value,pow_zero,mul_one,Complex.ofReal_re] using hs.symm

theorem finite_criterion {c : ℕ → ℕ → ℝ} {M E b : ℝ}
    (d : ArrayData m z b) (h : Realizes a m z)
    (hm : ∀ l, |a l| ≤ M) (he : ∀ n l, |c n l - a l| ≤ E*(3/4)^n) :
    (∀ i, (z i).im = 0) ↔
      ∃ᶠ n in atTop, pair (c (n+1)) (n+1) 0 0 ≤ pair (c n) n 0 0 := by
  apply adjacent_iff (G := fun n => pair (c n) n 0 0) d
  simpa only [pair_eq_full h] using error_limit hm he

end FieldTarget.CylinderThesis.PairGap
