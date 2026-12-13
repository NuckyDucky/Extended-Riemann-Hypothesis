import OddHalf
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The actual unit spectrum on the half-plane of absolute convergence

I use a box around each point to majorize both small and large squared
roots. Analytic uniqueness then extends the Mellin strip formula.
-/
namespace SuperZeta.OddScale
open UnitSpectrum Filter Topology Set
open scoped ComplexConjugate
noncomputable section
local notation "Index" => Unit ⊕ (ℕ ⊕ ℕ)

private lemma join_sums {α β : Type*} (f : α ⊕ β → ℝ)
    (h : Summable (f ∘ Sum.inl)) (k : Summable (f ∘ Sum.inr)) : Summable f :=
  (HasSum.sum (f:=f) h.hasSum k.hasSum).summable

theorem root_majorant {σ : ℝ} (hσ : 1/2 < σ) :
    Summable fun j => ‖squaredRoot j‖ ^ (-σ) := by
  have h := RootBounds.norm_series (t:=levelHeight) (fun n => (levelHeight_spec n).2) hσ
  refine join_sums _ (hasSum_fintype _).summable ?_
  refine join_sums _ h ?_
  change Summable (fun n => ‖conj (RootBounds.u (levelHeight n)^2)‖^(-σ))
  simpa only [Complex.norm_conj] using h

theorem root_ne_zero (j : Index) : squaredRoot j ≠ 0 := by
  have hn (n : ℕ) : RootBounds.u (levelHeight n)^2 ≠ 0 :=
    Complex.slitPlane_ne_zero (RootBounds.squared_off_cut (Nat.succ_pos n)
      (levelHeight_spec n).1 (by simpa using (levelHeight_spec n).2))
  rcases j with _ | n | n
  · change ((dottie^2:ℝ):ℂ) ≠ 0
    exact_mod_cast pow_ne_zero 2 dottie_spec.1.1.ne'
  · exact hn n
  · change conj (RootBounds.u (levelHeight n)^2) ≠ 0
    exact (map_ne_zero _).mpr (hn n)

private lemma bound (z : ℂ) (j : Index) {L R B : ℝ}
    (hl : L ≤ z.re) (hr : z.re ≤ R) (hb : |z.im| ≤ B) :
    ‖squaredRoot j ^ (-z)‖ ≤
      (‖squaredRoot j‖ ^ (-L) + ‖squaredRoot j‖ ^ (-R)) * Real.exp (Real.pi * B) := by
  apply (Complex.norm_cpow_le _ _).trans
  rw [div_eq_mul_inv, ← Real.exp_neg, Complex.neg_re, Complex.neg_im, mul_neg, neg_neg]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  · rcases le_total ‖squaredRoot j‖ 1 with h | h
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (root_ne_zero j)) h (neg_le_neg hr))
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hl)) (by positivity)
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_arg_le_pi _) hb (abs_nonneg _) Real.pi_pos.le

def rootSum (s : ℂ) : ℂ := ∑' j, (squaredRoot j)^(-s)

theorem root_summable {s : ℂ} (hs : 1/2 < s.re) :
    Summable fun j => (squaredRoot j)^(-s) :=
  .of_norm_bounded (((root_majorant hs).add (root_majorant hs)).mul_right
    (Real.exp (Real.pi * |s.im|))) (fun j => bound s j le_rfl le_rfl le_rfl)

theorem root_analytic {s : ℂ} (hs : 1/2 < s.re) : AnalyticAt ℂ rootSum s := by
  obtain ⟨L,hL,hls⟩ := exists_between hs
  let R := s.re + 1
  let B := |s.im| + 1
  have hsr : s.re < R := lt_add_one _
  have hsb : |s.im| < B := lt_add_one _
  let U := {z : ℂ | L < z.re ∧ z.re < R ∧ |z.im| < B}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hd : DifferentiableOn ℂ rootSum U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (i : Index) (z : ℂ) => squaredRoot i ^ (-z))
      (((root_majorant hL).add (root_majorant (hs.trans hsr))).mul_right
        (Real.exp (Real.pi * B))) _ hU
    · exact fun i z hz => bound z i hz.1.le hz.2.1.le hz.2.2.le
    · exact fun i => differentiableOn_id.neg.const_cpow (.inl (root_ne_zero i))
  exact hd.analyticOnNhd hU s ⟨hls,hsr,hsb⟩

/-- The actual countable sum, including the distinguished Dottie square
and both members of every squared-root conjugate pair. -/
theorem root_hasSum_halfPlane {s : ℂ} (hs : 1/2 < s.re) :
    HasSum (fun j => (squaredRoot j)^(-s)) (continuation s) := by
  let U := {z : ℂ | 1/2 < z.re}
  have hf : AnalyticOnNhd ℂ rootSum U := fun _ hz => root_analytic hz
  have hg : AnalyticOnNhd ℂ continuation U := by
    intro z hz
    apply continuation_analytic
    intro e
    have hr := congrArg Complex.re e
    norm_num at hr
    change 1/2 < z.re at hz
    linarith
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (1/2)).isPreconnected
  have hx : (3/4:ℂ) ∈ U := by norm_num [U]
  have hh : rootSum =ᶠ[𝓝 (3/4:ℂ)] continuation := by
    have ht : {z : ℂ | 1/2 < z.re ∧ z.re < 1} ∈ 𝓝 (3/4:ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by norm_num)
    filter_upwards [ht] with z hz using (root_hasSum hz.1 hz.2).tsum_eq
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hc hx hh (show s ∈ U from hs)
  rw [← heq]
  exact (root_summable hs).hasSum

theorem sample_sum (n : ℕ) :
    HasSum (fun j => squaredRoot j ^ (-arg n)) (fullSample n) := by
  apply root_hasSum_halfPlane
  norm_num [arg]
  linarith [Nat.cast_nonneg (α := ℝ) n]

end
end SuperZeta.OddScale

#print axioms SuperZeta.OddScale.root_majorant
#print axioms SuperZeta.OddScale.root_ne_zero
#print axioms SuperZeta.OddScale.root_summable
#print axioms SuperZeta.OddScale.root_analytic
#print axioms SuperZeta.OddScale.root_hasSum_halfPlane
#print axioms SuperZeta.OddScale.sample_sum
