import LayerMargin

/-! ## The height gap survives rescaling and uniform lowering -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

/- The window calculation follows OpenAI math Activation/High/Tents at
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Here the depth depends on the position of a whole component. -/
def steep (r : Radius) : ℝ := 4 / r.outer
lemma steep_pos (r : Radius) : 0 < steep r := div_pos (by norm_num) r.outer_pos
def roof (r : Radius) (b : Batch) (i : ℕ) : Tent :=
  Tent.near (lt_of_lt_of_le (by norm_num) (tip_bound i).1)
    (show tip i < steep r from lt_of_le_of_lt (tip_bound i).2
      ((lt_div_iff₀ r.outer_pos).mpr (by linarith only [r.outer_small]))) b.scale_pos

variable {r : Radius} {b : Batch} {x y t : ℝ} {i j : ℕ} {c : ℝ}
private lemma outside (h : r.outer ≤ |log x - b.center|) :
    (roof r b i).W x < 0 := by
  by_contra! hn
  have steep' : 2 * tip i < steep r * r.outer := by
    rw [steep, div_mul_cancel₀ _ r.outer_pos.ne']
    linarith [(tip_bound i).2]
  rw [← b.log_scale] at h
  exact h.not_gt (Tent.near_support _ _ _ (by linarith [r.outer_small]) steep' hn).2

lemma roof_window (r : Radius) (i : ℕ) {hi : ℝ} (hhi : b.scale ≤ hi) :
    (roof r b i).Window (b.left r) (b.right r) hi := by
  have hl : (roof r b i).f (b.left r) < (roof r b i).g (b.left r) :=
    Tent.near_left _ _ _ (b.left_lt_scale r)
  have hr : (roof r b i).g (b.right r) < (roof r b i).f (b.right r) :=
    Tent.near_right _ _ _ (b.scale_lt_right r)
  refine ⟨b.left_pos r, (b.left_lt_scale r).trans (b.scale_lt_right r), ?_, hl, ?_, ?_⟩
  · rw [← min_eq_left hl.le]
    apply outside
    rw [Batch.left, log_exp]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [← min_eq_right hr.le]
    apply outside
    rw [Batch.right, log_exp]
    exact le_abs.mpr (Or.inl (by linarith))
  · intro s
    refine (Tent.near_peak _ _ _ s).trans_lt (lt_of_lt_of_le ?_ hhi)
    exact mul_lt_of_lt_one_left b.scale_pos (by linarith [(tip_bound i).2])

lemma lower_bound (hc : 0 < c) (b : Batch) (i : ℕ)
    (hx : 0 < x) (hn : |log x-b.center| ≤ 2*mesh c i) :
    ledge i * x ≤ (roof (rad hc i) b i).W x := by
  rw [← b.log_scale] at hn
  have small : 2*mesh c i ≤ 1/4 := by
    unfold mesh
    have le : inset c i / (2000*countR i) ≤ inset c i / 2 :=
      div_le_div_of_nonneg_left (inset_pos hc i).le (by norm_num)
        (by linarith only [count_one i])
    linarith only [le,(inset_bounds hc i).1]
  have mul : steep (rad hc i) * (2 * (2 * mesh c i)) ≤ gap i := by
    change 4 / inset c i * (2*(2*(inset c i / (2000*countR i)))) ≤ 1/(64*countR i)
    have := count_pos i
    have := inset_pos hc i
    field_simp
    norm_num
  unfold roof
  refine le_trans ?_ (Tent.near_reach _ _ _ hx (by linarith only [small]) hn)
  exact mul_le_mul_of_nonneg_right (by unfold ledge;linarith only [mul]) hx.le

lemma below_tip (i : ℕ) (hx : x ∈ b.window r) (ht : 0 ≤ t) :
    ((roof r b i).lower t).W x + gap i * b.left r ≤ (tip i + gap i)*x - t := by
  rw [Tent.W_lower,max_eq_left ht,roof,Tent.W_near]
  linarith only [mul_nonneg (steep_pos r).le (abs_nonneg (x-b.scale)),
    mul_le_mul_of_nonneg_left hx.1 (gap_pos i).le]

lemma below_core (i : ℕ) (hx : x ∈ b.window r) (ht : 0 ≤ t) :
    ((roof r b i).lower t).W x + gap i*b.left r ≤ 3/4 * x := by
  have h : tip i + gap i ≤ 3/4 := by linarith only [(tip_bound i).2,scale_unit i]
  exact (below_tip i hx ht).trans ((sub_le_self _ ht).trans
    (mul_le_mul_of_nonneg_right h (Batch.mem_window.mp hx).1.le))

lemma below_prior (h : 2*(j+1) ≤ i+1) (hx : x ∈ b.window r) (ht : 0 ≤ t)
    {p : ℝ} (hp : 1 ≤ p) {T : Tent} (high : ledge j * (p*x) ≤ T.W (p*x)) :
    ((roof r b i).lower t).W x + gap i*b.left r ≤ (T.lower t).W (p*x) / p := by
  have pos := zero_lt_one.trans_le hp
  refine (below_tip i hx ht).trans ?_
  rw [le_div_iff₀ pos,Tent.W_lower,max_eq_left ht]
  have le := mul_le_mul_of_nonneg_right (margin h) (mul_nonneg pos.le (Batch.mem_window.mp hx).1.le)
  linarith only [high,le,mul_le_mul_of_nonneg_left hp ht]

#print axioms roof_window
#print axioms lower_bound
#print axioms below_core
#print axioms below_prior
end OrbArithmetic.Layers
