import RayDense
import RayWalk

/-! ## Using two periods to remove the restriction on interval length -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {M : ℕ} {h k x y Z : ℝ} {F : ℝ → ℝ}

lemma path (c₁ : costs F M Z h) (c₂ : costs F M Z k) (hz : 0 ≤ Z) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hx : beginAt M ≤ x) (n m : ℕ) :
    |F (x+n*h+m*k)-F x| ≤ 5*Z*loss M x := by
  have h₀ := zero_le_one.trans hh
  have k₀ := zero_le_one.trans hk
  have xt : beginAt M ≤ x+n*h := hx.trans (le_add_of_nonneg_right (by positivity))
  have yt : beginAt M ≤ x+n*h+m*k := xt.trans (le_add_of_nonneg_right (by positivity))
  have e := loss_pos M (zero_lt_one.trans_le ((beginAt_one M).trans yt))
  have b : 0 ≤ 5*Z*loss M (x+n*h+m*k) := by positivity
  refine (abs_sub_le _ (F (x+n*h)) _).trans ?_
  linarith only [walk c₁ hz hh hx n,walk c₂ hz hk xt m,b]

lemma near_paths (c₁ : costs F M Z h) (c₂ : costs F M Z k) (hz : 0 ≤ Z)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (irr : Irrational (h/k))
    (order : ∀ a b, a ≤ b → F a - F b ≤ b-a)
    (hx : beginAt M ≤ x) (hy : beginAt M ≤ y) :
    F y - F x ≤ 5*Z*loss M y + 5*Z*loss M x := by
  by_contra! no
  let ε := (F y-F x) - (5*Z*loss M y + 5*Z*loss M x)
  have pos : 0 < ε := sub_pos.mpr no
  obtain ⟨a,b,c,d,s,t⟩ := forward irr x y pos
  have l := (abs_le.mp (path c₁ c₂ hz hh hk hy c d)).1
  have r := (abs_le.mp (path c₁ c₂ hz hh hk hx a b)).2
  unfold ε at t
  linarith only [l,r,t,order _ _ s.le]

theorem uniform_tail (c₁ : costs F M Z h) (c₂ : costs F M Z k) (hz : 0 ≤ Z)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (irr : Irrational (h/k))
    (order : ∀ a b, a ≤ b → F a - F b ≤ b-a)
    (hx : beginAt M ≤ x) (xy : x ≤ y) :
    |F y - F x| ≤ 10*Z*loss M x := by
  have hy := hx.trans xy
  have r := near_paths c₁ c₂ hz hh hk irr order hx hy
  have l := near_paths c₁ c₂ hz hh hk irr order hy hx
  have e := mul_le_mul_of_nonneg_left (loss_mono hx xy) (show 0 ≤ 5*Z by positivity)
  rw [abs_le]; constructor <;> linarith only [l,r,e]

#print axioms path
#print axioms near_paths
#print axioms uniform_tail
end OrbArithmetic.Sharp
