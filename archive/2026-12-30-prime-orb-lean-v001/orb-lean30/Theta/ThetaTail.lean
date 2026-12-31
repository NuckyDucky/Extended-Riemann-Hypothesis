import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option maxHeartbeats 600000
namespace OrbTheta30
open Real Set MeasureTheory

theorem log_weight {y : ℝ} (hy : 1 ≤ y) : log y / √y ≤ 2 / exp 1 := by
  have h : 0 < y := by linarith
  have hp : 0 < √y := by positivity
  have hq := Real.log_le_sub_one_of_pos (div_pos hp (Real.exp_pos 1))
  rw [Real.log_div hp.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_sqrt h.le] at hq
  field_simp at hq ⊢
  linarith

/-- Absolute envelope after y = exp x. Set (m,u) to (25,1),
(1,exp 4) and (1,1) for the two tails and the motion estimate. -/
theorem envelope_integrals {alpha : ℝ} (ha : 0 < alpha) {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 0 < m) :
    HasSum (fun k : ℕ => 2*((m:ℝ)+k) *
      ∫ y in Ioi u, exp ((-alpha*((m:ℝ)+k))*y))
      (2/alpha * (exp ((-alpha*m)*u)/(1-exp (-alpha*u)))) := by

  have hr : exp (-alpha*u) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hu)
  have hs := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (2/alpha * exp ((-alpha*m)*u))
  rw [div_eq_mul_inv (exp _) _, ← mul_assoc]
  refine hs.congr_fun fun k => ?_
  have hk : 0 < (m:ℝ)+k := by positivity
  rw [integral_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hk),
    ← Real.exp_mul_natCast, mul_assoc (2/alpha) (exp _) (exp _), ← Real.exp_add,
    show -alpha * m * u + -alpha * u * k = -alpha * ((m:ℝ)+k) * u by ring]
  field_simp


#print axioms log_weight
#print axioms envelope_integrals
end OrbTheta30


namespace OrbTheta30
open Real Set MeasureTheory
noncomputable section

/-- A folded theta tail in the y variable. The choice w(y)=cos(t log y)/√y
bounds a reading, and w(y)=−sin(t log y) log y/√y controls the
derivative integrand. -/
def foldedTail (alpha : ℝ) (c : ℕ → ℝ) (w : ℝ → ℝ) (u : ℝ) (m : ℕ) :=
  ∫ y in Ioi u, ∑' k : ℕ,
    w y * c (m+k) * exp ((-alpha * ((m:ℝ)+k))*y)

theorem folded_aux {alpha : ℝ} (ha : 0 < alpha) {c : ℕ → ℝ} {w : ℝ → ℝ} {u : ℝ} {m : ℕ}
    (hu : 0 < u) (hm : 0 < m) (hw : Measurable w)
    (hb : ∀ y ∈ Ioi u, |w y| ≤ 1)
    (hc : ∀ n ≥ m, |c n| ≤ 2*n) :
    (HasSum (fun k : ℕ => ∫ y in Ioi u, w y * c (m+k) * exp ((-alpha*((m:ℝ)+k))*y))
      (foldedTail alpha c w u m)) ∧
    (∀ k : ℕ, IntegrableOn (fun y => w y * c (m+k) * exp ((-alpha*((m:ℝ)+k))*y)) (Ioi u)) ∧
    (∀ k : ℕ, ‖∫ y in Ioi u, w y * c (m+k) * exp ((-alpha*((m:ℝ)+k))*y)‖ ≤
      2*((m:ℝ)+k) * ∫ y in Ioi u, exp ((-alpha*((m:ℝ)+k))*y)) ∧
    |foldedTail alpha c w u m| ≤ 2/alpha * (exp ((-alpha*m)*u)/(1-exp (-alpha*u))) := by
  let μ : Measure ℝ := volume.restrict (Ioi u)
  let F := fun (k : ℕ) (y : ℝ) => w y * c (m+k) * exp ((-alpha*((m:ℝ)+k))*y)
  let G := fun (k : ℕ) (y : ℝ) => 2*((m:ℝ)+k) * exp ((-alpha*((m:ℝ)+k))*y)
  have hG : ∀ k, Integrable (G k) μ := by
    intro k

    have hn : 0 < (m:ℝ)+k := by positivity
    exact (integrableOn_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hn) u).const_mul _
  have hmaj (k : ℕ) : ∀ᵐ y ∂μ, ‖F k y‖ ≤ G k y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    dsimp only [F,G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have he := hc (m+k) (Nat.le_add_right _ _)
    rw [Nat.cast_add] at he
    exact (mul_le_mul_of_nonneg_right (hb y hy) (abs_nonneg (c (m+k)))).trans (by simpa using he)
  have hF (k : ℕ) : Integrable (F k) μ :=
    (hG k).mono' ((show Measurable (F k) by dsimp [F]; fun_prop).aestronglyMeasurable) (hmaj k)
  have hs : HasSum (fun k => ∫ y, G k y ∂μ)
      (2/alpha * (exp ((-alpha*m)*u)/(1-exp (-alpha*u)))) := by
    refine (envelope_integrals ha hu hm).congr_fun fun k => ?_
    dsimp [μ,G]
    rw [integral_const_mul]
  have hle (k : ℕ) : ∫ y, ‖F k y‖ ∂μ ≤ ∫ y, G k y ∂μ :=
    integral_mono_ae (hF k).norm (hG k) (hmaj k)
  have hsF : Summable fun k => ∫ y, ‖F k y‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hle hs.summable
  have hsum := hasSum_integral_of_summable_integral_norm hF hsF
  refine ⟨hsum, hF, ?_, ?_⟩
  · intro k
    have h := (norm_integral_le_integral_norm (μ:=μ) (F k)).trans (hle k)
    dsimp [μ,G] at h
    rw [integral_const_mul] at h
    exact h
  change |∫ y, ∑' k, F k y ∂μ| ≤ _
  rw [← hsum.tsum_eq, ← Real.norm_eq_abs, ← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum.summable.norm).trans
    (hsum.summable.norm.tsum_le_tsum (fun k => (norm_integral_le_integral_norm _).trans
      (hle k)) hs.summable)

theorem derivative_weight (t : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    |(-Real.sin (t * log y)) * (log y / √y)| ≤ 1 := by
  have hp := Real.log_nonneg hy
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hp (Real.sqrt_nonneg _))]
  refine (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _)
    (div_nonneg hp (Real.sqrt_nonneg _))).trans ?_
  rw [one_mul]
  exact (log_weight hy).trans ((div_le_one (exp_pos 1)).mpr Real.exp_one_gt_two.le)

#print axioms folded_aux
#print axioms derivative_weight
end
end OrbTheta30



namespace OrbTheta30
open Real Set MeasureTheory Filter Topology
noncomputable section

def wave (t y : ℝ) := Real.cos (t * log y) / √y
def waveD (t y : ℝ) := -Real.sin (t * log y) * (log y / √y)

theorem wave_bound (t : ℝ) {y : ℝ} (hy : 1 ≤ y) : |wave t y| ≤ 1 := by
  unfold wave
  have hh := Real.one_le_sqrt.mpr hy
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_one (by linarith : 0 < √y)).mpr ((Real.abs_cos_le_one _).trans hh)

theorem wave_diff (t y : ℝ) : HasDerivAt (fun r => wave r y) (waveD t y) t := by
  have h := (((hasDerivAt_id' t).mul_const (log y)).cos).div_const (√y)
  simpa only [wave, waveD, one_mul, mul_div_assoc] using h

theorem folded_deriv {a : ℝ} (ha : 0 < a) {c : ℕ → ℝ} (hc : ∀ n ≥ 1, |c n| ≤ 2*n)
    (t : ℝ) :
    HasDerivAt (fun r => foldedTail a c (wave r) 1 1)
      (foldedTail a c (waveD t) 1 1) t ∧
    |foldedTail a c (waveD t) 1 1| ≤ 2/a * (exp (-a)/(1-exp (-a))) := by
  have hv (x : ℝ) := folded_aux ha (w:=wave x) (by norm_num : (0:ℝ)<1) (by decide : 0<1)
    (by unfold wave; fun_prop) (fun y hy => wave_bound x (le_of_lt hy)) hc
  have hd (x : ℝ) := folded_aux ha (w:=waveD x) (by norm_num : (0:ℝ)<1) (by decide : 0<1)
    (by unfold waveD; fun_prop) (fun y hy => derivative_weight x (le_of_lt hy)) hc
  refine ⟨?_, by simpa using (hd t).2.2.2⟩
  let F := fun (k : ℕ) (x y : ℝ) => wave x y * c (1+k) * exp ((-a*((↑(1:ℕ):ℝ)+k))*y)
  let G := fun (k : ℕ) (x y : ℝ) => waveD x y * c (1+k) * exp ((-a*((↑(1:ℕ):ℝ)+k))*y)
  let μ : Measure ℝ := volume.restrict (Ioi (1:ℝ))
  have hder (k : ℕ) (x : ℝ) :
      HasDerivAt (fun r => ∫ y, F k r y ∂μ) (∫ y, G k x y ∂μ) x := by
    let B := fun y : ℝ => 2*((↑(1:ℕ):ℝ)+k) * exp ((-a*((↑(1:ℕ):ℝ)+k))*y)
    have hn : 0 < (↑(1:ℕ):ℝ)+k := by positivity
    have ib : Integrable B μ :=
      (integrableOn_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hn) 1).const_mul _
    have maj : ∀ᵐ y ∂μ, ∀ r ∈ (univ : Set ℝ), ‖G k r y‖ ≤ B y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      intro r _
      dsimp only [G,B]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have he := hc (1+k) (Nat.le_add_right _ _)
      rw [Nat.cast_add] at he
      exact (mul_le_mul_of_nonneg_right (derivative_weight r (le_of_lt hy))
        (abs_nonneg (c (1+k)))).trans (by simpa using he)
    have df : ∀ᵐ y ∂μ, ∀ r ∈ (univ : Set ℝ), HasDerivAt (F k · y) (G k r y) r :=
      Eventually.of_forall fun y r _ => ((wave_diff r y).mul_const _).mul_const _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F k) (F':=G k)
      univ_mem (Eventually.of_forall fun r => ((hv r).2.1 k).aestronglyMeasurable)
      ((hv x).2.1 k) ((hd x).2.1 k).aestronglyMeasurable maj ib df).2
  have hs := hasDerivAt_tsum (g:=fun k x => ∫ y, F k x y ∂μ)
    (g':=fun k x => ∫ y, G k x y ∂μ)
    (envelope_integrals ha (by norm_num : (0:ℝ)<1) (by decide : 0<1)).summable
    hder (fun k x => (hd x).2.2.1 k) (y₀:=t) (hv t).1.summable t
  have he : (fun r => ∑' k, ∫ y, F k r y ∂μ) = (fun r => foldedTail a c (wave r) 1 1) :=
    funext fun r => (hv r).1.tsum_eq
  have he' : (∑' k, ∫ y, G k t y ∂μ) = foldedTail a c (waveD t) 1 1 := (hd t).1.tsum_eq
  rw [he,he'] at hs
  exact hs

#print axioms wave_bound
#print axioms wave_diff
#print axioms folded_deriv
end
end OrbTheta30

namespace OrbTheta30
open Real Set MeasureTheory
noncomputable section

/-- The right side of (435) in the variable y = exp x. -/
def readingIntegral (a A : ℝ) (c : ℕ → ℝ) (t : ℝ) :=
  foldedTail a c (wave t) 1 1 - A/2/(t^2+1/4)

theorem folded_motion {a A t : ℝ} (ha : 0 < a) (hA : |A| ≤ 3) (ht : 0 < t)
    {c : ℕ → ℝ} (hc : ∀ n ≥ 1, |c n| ≤ 2*n) :
    DifferentiableAt ℝ (readingIntegral a A c) t ∧
    |deriv (readingIntegral a A c) t| ≤ 2/a * (exp (-a)/(1-exp (-a))) + 3/t^3 := by
  obtain ⟨h1,h2⟩ := folded_deriv ha hc t
  have hw : HasDerivAt (fun x : ℝ => x^2+1/4) (2*t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).add_const (1/4:ℝ)
  have hp : HasDerivAt (fun x : ℝ => A/2/(x^2+1/4)) (-(A*t)/(t^2+1/4)^2) t := by
    convert (hasDerivAt_const t (A/2)).fun_div hw (by dsimp; positivity) using 1
    ring
  have he : HasDerivAt (readingIntegral a A c)
      (foldedTail a c (waveD t) 1 1 - -(A*t)/(t^2+1/4)^2) t := h1.sub hp
  refine ⟨he.differentiableAt, ?_⟩
  rw [he.deriv]
  refine (abs_sub _ _).trans (add_le_add h2 ?_)
  rw [abs_div, abs_neg, abs_mul, abs_of_pos ht, abs_of_pos (by positivity : 0 < (t^2+1/4)^2)]
  calc
    _ ≤ 3*t/(t^2)^2 := by
      have h : t^2 ≤ t^2+1/4 := by linarith
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hA ht.le) (by positivity)
        (pow_le_pow_left₀ (sq_nonneg _) h 2)
    _ = 3/t^3 := by field_simp

#print axioms folded_motion
end
end OrbTheta30

namespace OrbTheta30
open Real Set MeasureTheory
noncomputable section

/-- Truncation in y, before the elementary change of variables y = exp x
on the remaining compact interval. -/
theorem folded_truncation {a : ℝ} (ha : 0 < a) (t : ℝ) {c : ℕ → ℝ}
    (hc : ∀ n ≥ 1, |c n| ≤ 2*n) :
    |foldedTail a c (wave t) 1 1 -
      ∑ k ∈ Finset.range 24, ∫ y in (1:ℝ)..exp 4,
        wave t y * c (1+k) * exp ((-a*(1+(k:ℝ)))*y)| ≤
      2/a * (exp (-25*a)/(1-exp (-a))) +
      2/a * (exp (-a*exp 4)/(1-exp (-a*exp 4))) := by
  have hw : Measurable (wave t) := by unfold wave; fun_prop
  have hx : 1 ≤ exp 4 := Real.one_le_exp_iff.mpr (by norm_num)
  have hb : ∀ y ∈ Ioi (1:ℝ), |wave t y| ≤ 1 := fun _ hy => wave_bound t (le_of_lt hy)
  have h1 := folded_aux ha (by norm_num : (0:ℝ)<1) (by decide : 0<1) hw hb hc
  have h25 := folded_aux ha (by norm_num : (0:ℝ)<1) (by decide : 0<25) hw hb
    (fun n hn => hc n (by omega))
  have h4 := folded_aux ha (exp_pos 4) (by decide : 0<1) hw
    (fun y hy => hb y (hx.trans_lt hy)) hc
  let I := fun (u : ℝ) (k : ℕ) => ∫ y in Ioi u,
    wave t y * c (1+k) * exp ((-a*((↑(1:ℕ):ℝ)+k))*y)
  have he : (∑ k ∈ Finset.range 24, I 1 k) + foldedTail a c (wave t) 1 25 =
      foldedTail a c (wave t) 1 1 := by
    have hr : HasSum (fun k => I 1 (k+24)) (foldedTail a c (wave t) 1 25) := by
      refine h25.1.congr_fun fun k => ?_
      dsimp only [I]
      rw [show 1+(k+24) = 25+k by omega, Nat.cast_add,
        show (↑(1:ℕ):ℝ)+(k+(↑(24:ℕ):ℝ)) = (↑(25:ℕ):ℝ)+k by push_cast; ring]
    rw [← hr.tsum_eq]
    have hs : HasSum (I 1) (foldedTail a c (wave t) 1 1) := h1.1
    exact (hs.summable.sum_add_tsum_nat_add 24).trans hs.tsum_eq
  have hi (k : ℕ) : (∫ y in (1:ℝ)..exp 4,
      wave t y * c (1+k) * exp ((-a*(1+(k:ℝ)))*y)) = I 1 k - I (exp 4) k := by
    simpa [I] using (intervalIntegral.integral_Ioi_sub_Ioi (h1.2.1 k) hx).symm
  have ht1 : |foldedTail a c (wave t) 1 25| ≤ 2/a * (exp (-25*a)/(1-exp (-a))) := by
    simpa [neg_mul, mul_comm a (25:ℝ)] using h25.2.2.2
  have ht4 : |∑ k ∈ Finset.range 24, I (exp 4) k| ≤
      2/a * (exp (-a*exp 4)/(1-exp (-a*exp 4))) := by
    have hs := envelope_integrals ha (exp_pos 4) (by decide : 0<1)
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => h4.2.2.1 k)).trans ?_)
    have h := hs.summable.sum_le_tsum (Finset.range 24)
      (fun k _ => (norm_nonneg _).trans (h4.2.2.1 k))
    rw [hs.tsum_eq] at h
    simpa using h
  simp_rw [hi]
  rw [← he, Finset.sum_sub_distrib, show (∑ k ∈ Finset.range 24, I 1 k) +
    foldedTail a c (wave t) 1 25 - ((∑ k ∈ Finset.range 24, I 1 k) -
    ∑ k ∈ Finset.range 24, I (exp 4) k) =
    foldedTail a c (wave t) 1 25 + ∑ k ∈ Finset.range 24, I (exp 4) k by ring]
  exact (abs_add_le _ _).trans (add_le_add ht1 ht4)

#print axioms folded_truncation
end
end OrbTheta30

