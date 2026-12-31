import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset Filter Topology
noncomputable section
namespace OrbChain30

theorem geometric (f d : ℕ → ℝ) (r : ℝ) (hr : r < 1) (hr0 : 0 ≤ r)
    (step : ∀ j, dist (f j) (f (j+1)) ≤ d j) (ratio : ∀ j, d (j+1) ≤ d j*r) :
    ∃ a, Tendsto f atTop (𝓝 a) ∧ ∀ j, dist (f j) a ≤ d j / (1-r) := by
  have tail (j n : ℕ) : d (n+j) ≤ d j*r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc]
      exact (ratio _).trans (mul_le_mul_of_nonneg_right ih hr0)
  have geo (j n : ℕ) :
      dist (f (n+j)) (f ((n+1)+j)) ≤ d j*r^n := by
    rw [Nat.add_right_comm n 1 j]
    exact (step _).trans (tail j n)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r (d 0) hr (f := f) (by simpa using geo 0))
  refine ⟨a,ha,fun j => ?_⟩
  simpa using dist_le_of_le_geometric_of_tendsto₀ r (d j) hr
    (f := fun n => f (n+j)) (geo j) (ha.comp (tendsto_add_atTop_nat j))

variable {ι : Type*} [DecidableEq ι] (w x y : ι → ℝ)
def H (s : Finset ι) := ∑ i ∈ s, w i*x i^2
def loss (s : Finset ι) (b : ℝ) := ∑ i ∈ s, w i*(y i-b*x i)^2
def fit (s : Finset ι) := (∑ i ∈ s, w i*x i*y i) / H w x s

omit [DecidableEq ι] in
theorem square (s : Finset ι) (h : 0 < H w x s) (a : ℝ) :
    loss w x y s a = loss w x y s (fit w x y s) + H w x s*(a-fit w x y s)^2 := by
  have id (b : ℝ) : loss w x y s b =
      H w y s - 2*b*(∑ i ∈ s, w i*x i*y i) + H w x s*b^2 := by
    unfold H loss
    rw [Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [id,id]
  unfold fit
  field_simp
  ring

theorem overlap (hw : ∀ i, 0 ≤ w i) (s t : Finset ι) (a b g : ℝ) (hg : 0 < g) :
    g * H w x (s ∩ t) * (a-b)^2 ≤
    (1+g)*(g*loss w x y s a + loss w x y t b) := by
  have mono (u v : Finset ι) (hu : u ⊆ v) (c : ℝ) :
      loss w x y u c ≤ loss w x y v c :=
    sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (mono (s ∩ t) _ inter_subset_left a) hg.le)
      (mono (s ∩ t) _ inter_subset_right b)) (by positivity))
  unfold H loss
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  linarith only [mul_nonneg (hw i) (sq_nonneg (g*(y i-a*x i)+(y i-b*x i)))]

theorem chain (hw : ∀ i, 0 ≤ w i) (s : ℕ → Finset ι) (B : ℕ → ℝ)
    (η γ l : ℝ) (he : 0 < η) (hg : 0 < γ) (hl : γ < l)
    (hm : ∀ j, 0 < H w x (s j))
    (hi : ∀ j, η*H w x (s j) ≤ H w x (s j ∩ s (j+1)))
    (hinc : ∀ j, l*H w x (s j) ≤ H w x (s (j+1)))
    (hb : ∀ j, 0 < B j) (hdec : ∀ j, B (j+1) ≤ γ*B j)
    (hv : ∀ j, loss w x y (s j) (fit w x y (s j)) ≤ B j) :
    ∃ a, Tendsto (fun j => fit w x y (s j)) atTop (𝓝 a) ∧
      ∀ j, loss w x y (s j) a ≤
        (1 + (1+√γ)^2/(η*(1-√(γ/l))^2))*B j := by
  let g := √γ
  let r := √(γ/l)
  let b := fun j => fit w x y (s j)
  let d := fun j => (1+g)*√(B j/(η*H w x (s j)))
  have hl0 := hg.trans hl
  have g0 : 0 < g := Real.sqrt_pos.2 hg
  have g2 : g^2 = γ := Real.sq_sqrt hg.le
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r1 : r < 1 := by
    have h : r^2 < 1 := (Real.sq_sqrt (div_nonneg hg.le hl0.le)).trans_lt ((div_lt_one hl0).mpr hl)
    nlinarith
  have r2 : r^2 = γ/l := Real.sq_sqrt (by positivity)
  have d0 (j) : 0 < d j := by
    have := hb j
    have := hm j
    unfold d
    positivity
  have d2 (j) : d j ^ 2 = (1+g)^2*(B j/(η*H w x (s j))) := by
    unfold d
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hb j).le (mul_pos he (hm j)).le)]
  have step (j) : dist (b j) (b (j+1)) ≤ d j := by
    have hn := mul_pos he (hm j)
    apply le_of_sq_le_sq _ (d0 j).le
    rw [Real.dist_eq, sq_abs, d2, ← mul_div_assoc, le_div_iff₀ hn]
    apply le_of_mul_le_mul_left _ g0
    calc
      _ = g*(η*H w x (s j))*(b j-b (j+1))^2 := by ring
      _ ≤ g*H w x (s j ∩ s (j+1))*(b j-b (j+1))^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi j) g0.le) (sq_nonneg _)
      _ ≤ _ := (overlap w x y hw _ _ _ _ g g0).trans (by
        have h := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hv j) g0.le) ((hv (j+1)).trans (hdec j)))
          (show 0 ≤ 1+g by positivity)
        apply h.trans
        rw [← g2]
        exact le_of_eq (by ring))
  have ratio (j) : d (j+1) ≤ d j*r := by
    have hp := hm j
    have hq := hm (j+1)
    apply le_of_sq_le_sq _ (mul_pos (d0 j) r0).le
    rw [mul_pow (d j) r,d2,d2,r2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (hdec j) (mul_pos hp hl0).le,
      mul_le_mul_of_nonneg_left (hinc j) (mul_pos hg (hb j)).le]
  obtain ⟨a,ha,hclose⟩ := geometric b d r r1 r0.le step ratio
  refine ⟨a,ha,fun j => ?_⟩
  rw [square w x y _ (hm j)]
  have h := pow_le_pow_left₀ dist_nonneg (hclose j) 2
  rw [Real.dist_eq, sq_abs, sub_sq_comm, div_pow,d2] at h
  apply (add_le_add (hv j) (mul_le_mul_of_nonneg_left h (hm j).le)).trans
  change _ ≤ (1+(1+g)^2/(η*(1-r)^2))*B j
  have hp := hm j
  have hh := sub_pos.mpr r1
  exact le_of_eq (by field_simp)

#print axioms geometric
#print axioms square
#print axioms overlap
#print axioms chain
end OrbChain30
