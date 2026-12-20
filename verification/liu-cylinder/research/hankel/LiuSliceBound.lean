import LiuSlice
import Mathlib.Analysis.SpecificLimits.Basic
import LiuCommuting

/-!
Reversing the six differences on an error profile bounded on the
positive half-line and tending to zero at infinity. Every step has
an explicit error budget. There is no hypothesis on zeros or spectra.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Filter Topology

def Bound (V f : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ x, 0 < x → |f x| ≤ B * V x

structure Tails (f : ℝ → ℝ) : Prop where
  bounded : ∃ B : ℝ, ∀ x, 0 < x → |f x| ≤ B
  limit : Tendsto f atTop (𝓝 0)

structure Envelope (q u v : ℝ) (V : ℝ → ℝ) : Prop where
  ratio : 1 < q
  nonneg : ∀ x, 0 < x → 0 ≤ V x
  forward : ∀ x, 0 < x → V (q*x) ≤ u * V x
  backward : ∀ x, 0 < x → V (x/q) ≤ v * V x
  fast : u < 1
  slow : v < q
  pos : 0 ≤ v

variable {q u v a B : ℝ} {f V : ℝ → ℝ}

theorem Tails.diff (hf : Tails f) (hq : 0 < q) (a : ℝ) : Tails (step q a f) := by
  obtain ⟨C,hC⟩ := hf.bounded
  constructor
  · refine ⟨C + |a| * C, fun x hx => (abs_sub _ _).trans ?_⟩
    rw [abs_mul]
    exact add_le_add (hC _ (mul_pos hq hx))
      (mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg a))
  · have h : Tendsto (fun x => f (q*x)) atTop (𝓝 0) :=
      hf.limit.comp (tendsto_id.const_mul_atTop hq)
    change Tendsto (fun x => f (q*x) - a * f x) atTop (𝓝 0)
    simpa only [mul_zero, sub_zero] using h.sub (hf.limit.const_mul a)

theorem Bound.diff (hv : Envelope q u v V) (hf : Bound V f) (a : ℝ) :
    Bound V (step q a f) := by
  obtain ⟨C,hC,h⟩ := hf
  have hq := zero_lt_one.trans hv.ratio
  refine ⟨C + |a| * C,by positivity,fun x hx => (abs_sub _ _).trans ?_⟩
  have hx' := (hv.forward x hx).trans (mul_le_of_le_one_left (hv.nonneg _ hx) hv.fast.le)
  rw [abs_mul, add_mul, mul_assoc]
  exact add_le_add ((h _ (mul_pos hq hx)).trans (mul_le_mul_of_nonneg_left hx' hC))
    (mul_le_mul_of_nonneg_left (h _ hx) (abs_nonneg a))

theorem recover_forward (hv : Envelope q u v V) (ht : Tendsto f atTop (𝓝 0))
    (ha : 1 ≤ a) (hB : 0 ≤ B) (h : ∀ x, 0 < x → |step q a f x| ≤ B * V x)
    (x : ℝ) (hx : 0 < x) : |f x| ≤ B/(1-u) * V x := by
  let R := B/(1-u)
  have hq := zero_lt_one.trans hv.ratio
  have hu := sub_pos.mpr hv.fast
  have hR : 0 ≤ R := div_nonneg hB hu.le
  have hR' : R*(1-u) = B := div_mul_cancel₀ _ hu.ne'
  have once (y : ℝ) (hy : 0 < y) :
      |f y| ≤ R * (V y - V (q*y)) + |f (q*y)| := by
    have hz : |a * f y| ≤ |step q a f y| + |f (q*y)| := by
      rw [show a * f y = f (q*y) - step q a f y by unfold step; ring, add_comm]
      exact abs_sub _ _
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le ha)] at hz
    have hc := mul_le_mul_of_nonneg_left (hv.forward y hy) hR
    have hw := congrArg (fun z => z * V y) hR'
    change R * (1-u) * V y = B * V y at hw
    linarith only [hz, h y hy, hc, hw, le_mul_of_one_le_left (abs_nonneg (f y)) ha]
  have bound (n : ℕ) : |f x| ≤ R * (V x - V (q^n*x)) + |f (q^n*x)| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      linarith only [ih,once (q^n*x) (by positivity)]
  have hl := (ht.comp ((tendsto_pow_atTop_atTop_of_one_lt hv.ratio).atTop_mul_const hx)).abs
  have hlim : Tendsto (fun n : ℕ => R * V x + |f (q^n*x)|) atTop (𝓝 (R * V x)) := by
    simpa only [Function.comp_def,abs_zero,add_zero] using (tendsto_const_nhds (x := R*V x)).add hl
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  exact Eventually.of_forall fun n => (bound n).trans
    (add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ (hv.nonneg _ (by positivity))) hR)
      (le_refl _))

theorem recover_backward (hv : Envelope q u v V) (ht : Tails f)
    (hB : 0 ≤ B) (h : ∀ x, 0 < x → |step q q⁻¹ f x| ≤ B * V x) :
    Bound V f := by
  obtain ⟨C,hC⟩ := ht.bounded
  have hq := zero_lt_one.trans hv.ratio
  have hr : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hv.ratio
  have hi : 0 ≤ q⁻¹ := by positivity
  have hv' := hv.pos
  have hn : 0 < 1 - q⁻¹ * v := by
    rw [inv_mul_eq_div]
    exact sub_pos.mpr ((div_lt_one hq).mpr hv.slow)
  let R := B * v / (1-q⁻¹*v)
  have hR : 0 ≤ R := div_nonneg (mul_nonneg hB hv') hn.le
  have hR' : R * (1-q⁻¹*v) = B * v := div_mul_cancel₀ _ hn.ne'
  refine ⟨R,hR,?_⟩
  have once (x : ℝ) (hx : 0 < x) : |f x| ≤ B * V (x/q) + q⁻¹ * |f (x/q)| := by
    have hx' : f x = step q q⁻¹ f (x/q) + q⁻¹*f (x/q) := by
      unfold step
      rw [mul_div_cancel₀ _ hq.ne',sub_add_cancel]
    calc
      _ = |step q q⁻¹ f (x/q) + q⁻¹*f (x/q)| := congrArg abs hx'
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg hi]
        exact add_le_add (h _ (by positivity)) (le_refl _)
  have bound (n : ℕ) (x : ℝ) (hx : 0 < x) :
      |f x| ≤ R * V x + (q⁻¹)^n * C := by
    induction n generalizing x with
    | zero => rw [pow_zero,one_mul]; exact (hC _ hx).trans (le_add_of_nonneg_left
        (mul_nonneg hR (hv.nonneg _ hx)))
    | succ n ih =>
      have step1 := mul_le_mul_of_nonneg_left (ih (x/q) (by positivity)) hi
      have step2 := mul_le_mul_of_nonneg_left (hv.backward x hx)
        (show 0 ≤ B + q⁻¹ * R by positivity)
      have step3 : R * (1-q⁻¹*v) * V x = B*v * V x := by rw [hR']
      rw [pow_succ]
      linarith only [once x hx,step1,step2,step3]
  intro x hx
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hi hr).mul_const C
  have hlim : Tendsto (fun n : ℕ => R * V x + (q⁻¹)^n * C) atTop (𝓝 (R * V x)) := by
    simpa using (tendsto_const_nhds (x := R * V x)).add hl
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  exact Eventually.of_forall fun n => bound n x hx

theorem cancel (hv : Envelope q u v V) (ht : Tails f) (ha : a = q⁻¹ ∨ 1 ≤ a) :
    Bound V (step q a f) ↔ Bound V f := by
  refine ⟨?_,fun h => h.diff hv a⟩
  rintro ⟨C,hC,h⟩
  rcases ha with rfl|ha
  · exact recover_backward hv ht hC h
  · exact ⟨_, div_nonneg hC (sub_nonneg.mpr hv.fast.le),
      recover_forward hv ht.limit ha hC h⟩

theorem recover (hv : Envelope q u v V) (ht : Tails f) :
    Bound V (op q f) ↔ Bound V f := by
  have hq := zero_lt_one.trans hv.ratio
  have hg := ht.diff hq q⁻¹
  have hh := hg.diff hq q⁻¹
  have hk := hh.diff hq 1
  have hm := hk.diff hq q
  have hp := hm.diff hq (q^2)
  unfold op three
  rw [cancel hv hp (Or.inr (one_le_pow₀ hv.ratio.le)),
    cancel hv hm (Or.inr (one_le_pow₀ hv.ratio.le)),cancel hv hk (Or.inr hv.ratio.le),
    cancel hv hh (Or.inr le_rfl),cancel hv hg (Or.inl rfl),cancel hv ht (Or.inl rfl)]

#print axioms Tails.diff
#print axioms Bound.diff
#print axioms recover_forward
#print axioms recover_backward
#print axioms cancel
#print axioms recover
end Scott.Endpoint.Slice
