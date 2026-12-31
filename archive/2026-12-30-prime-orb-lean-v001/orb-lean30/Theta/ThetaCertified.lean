import Discriminant23ClassLogDerivative
import DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IsLUB

-- Theta.lean
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

/-! Numerical constants in the error bounds of Appendix B. -/
open Real
namespace OrbThetaComplete

noncomputable def alpha := 2 * π / √23

theorem alpha_gt : 13/10 < alpha := by
  have h : √23 < (4.8:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23)]
  unfold alpha
  rw [lt_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_d2]

private theorem lower (n : ℕ) : (2.718:ℝ)^n ≤ exp n := by
  rw [← one_mul (n:ℝ), exp_mul_natCast]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _

private theorem upper (n : ℕ) : exp n ≤ (2.719:ℝ)^n := by
  rw [← one_mul (n:ℝ), exp_mul_natCast]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem small_exp : exp (-alpha) < 0.28 := by
  rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  by_contra! h
  have h₁ := pow_le_pow_left₀ (by positivity) h 10
  rw [mul_pow, ← exp_mul_natCast] at h₁
  have h₂ : exp (13:ℕ) ≤ exp (alpha * (10:ℕ)) := by
    apply Real.exp_le_exp.mpr
    norm_num
    linarith [alpha_gt]
  norm_num at h₁
  have h₄ : exp 13 ≤ exp (alpha * 10) := by exact_mod_cast h₂
  have h₃ := lower 13
  norm_num at h₃
  linarith

theorem coefficient_tail :
    2 / alpha * (exp (-25*alpha) / (1-exp (-alpha))) < 3 / 10^14 := by
  have a := alpha_gt
  have b := small_exp
  have ha : 0 < alpha := by linarith
  have hb : 0 < 1-exp (-alpha) := by linarith
  have he : exp (-25*alpha) ≤ ((2.718:ℝ)^32)⁻¹ := by
    rw [neg_mul,exp_neg]
    apply inv_anti₀ (by positivity)
    exact (lower 32).trans (Real.exp_le_exp.mpr (by norm_num; linarith))
  calc
    _ ≤ 2 / (13/10:ℝ) * (((2.718:ℝ)^32)⁻¹ / (1-0.28)) := by gcongr
    _ < _ := by norm_num

theorem height_tail :
    2 / alpha * (exp (-alpha * exp 4) / (1-exp (-alpha * exp 4))) < 1 / 10^29 := by
  have a := alpha_gt
  have ha : 0 < alpha := by linarith
  have hb : 54 < exp 4 := by
    have h := lower 4
    norm_num at h
    linarith
  have he : exp (-alpha * exp 4) ≤ ((2.718:ℝ)^70)⁻¹ := by
    rw [neg_mul,exp_neg]
    apply inv_anti₀ (by positivity)
    exact (lower 70).trans (Real.exp_le_exp.mpr (by norm_num; nlinarith))
  have hsmall : exp (-alpha * exp 4) ≤ 1 / 10^30 := he.trans (by norm_num)
  have hc : 0 < 1-exp (-alpha * exp 4) := by
    have hh : ((2.718:ℝ)^70)⁻¹ < 1 := by norm_num
    linarith
  calc
    _ ≤ 2 / (13/10:ℝ) * ((1/10^30) / (1/2)) := by
      have hp : (1/2:ℝ) ≤ 1-exp (-alpha * exp 4) := by linarith
      gcongr
    _ < _ := by norm_num

theorem motion_majorant {t : ℝ} (ht : 2 ≤ t) :
    2 / alpha * (exp (-alpha) / (1-exp (-alpha))) + 3/t^3 < 1 := by
  have a := alpha_gt
  have b := small_exp
  have ha : 0 < alpha := by linarith
  have hb : 0 < 1-exp (-alpha) := by linarith
  calc
    _ ≤ 2 / (13/10:ℝ) * (0.28 / (1-0.28)) + 3/2^3 := by gcongr
    _ < _ := by norm_num

theorem disk_decay :
    2/3 < (13/10) * exp (-(1/2)) * cos (1/2) := by
  have h : exp (1/2) < 5/3 := by
    have hh : exp (1/2)^2 = exp 1 := by
      rw [sq,← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9]
  have he : 3/5 < exp (-(1/2)) := by
    rw [exp_neg,← one_div,lt_div_iff₀ (exp_pos _)]
    linarith
  have hc : (0.87:ℝ) < cos (1/2) := by
    have hb := Real.cos_bound (x := 1/2) (by norm_num)
    norm_num [abs_le] at hb
    linarith
  nlinarith

theorem disk_majorant :
    exp (9/4) * exp (9/2) * (2 * exp (-(2/3)) / (1-exp (-(2/3)))^2) < 5000 := by
  have hu : exp (9/4+9/2) < 1100 := by
    have hf := upper 7
    norm_num at hf
    exact (Real.exp_le_exp.mpr (by norm_num : (9/4+9/2:ℝ) ≤ 7)).trans_lt (by linarith)
  have hb : exp (-(2/3)) < 0.52 := by
    rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    by_contra! he
    have hh := pow_le_pow_left₀ (by positivity) he 3
    rw [mul_pow,← Real.exp_mul_natCast] at hh
    have hl := lower 2
    norm_num at hh hl
    linarith
  have hp : 0 < 1-exp (-(2/3)) := by linarith
  rw [← Real.exp_add]
  calc
    _ ≤ 1100 * (2 * (0.52:ℝ) / (1-0.52)^2) := by gcongr
    _ < _ := by norm_num

theorem aggregate_error :
    2 / alpha * (exp (-25*alpha) / (1-exp (-alpha))) +
    2 / alpha * (exp (-alpha * exp 4) / (1-exp (-alpha * exp 4))) +
    4 * (5000 * 2^16) * (1/64)^16 < 1 / 10^12 := by
  linarith [coefficient_tail, height_tail]

#print axioms alpha_gt
#print axioms coefficient_tail
#print axioms height_tail
#print axioms motion_majorant
#print axioms disk_decay
#print axioms disk_majorant
#print axioms aggregate_error
end OrbThetaComplete


/-! The odd-order argument in Proposition B.1 does not require a simple zero. -/
open Set Filter Topology
namespace OrbThetaComplete

/-- At the last boundary point of the negative region, analyticity forces
finite order. The sign on the right rules out every even order. -/
theorem odd_crossing {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : AnalyticOnNhd ℝ f (Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Ioo a b, f c = 0 ∧ analyticOrderAt f c ≠ ⊤ ∧ Odd (analyticOrderNatAt f c) := by
  let S := {x | x ∈ Icc a b ∧ f x < 0}
  have h₀ : a ∈ S := ⟨⟨le_rfl, hab.le⟩, ha⟩
  have hn : S.Nonempty := ⟨a,h₀⟩
  let c := sSup S
  have hsup : IsLUB S c := isLUB_csSup hn ⟨b,fun _ hx => hx.1.2⟩
  have hac : a ≤ c := hsup.1 h₀
  have hcb : c ≤ b := hsup.2 (show b ∈ upperBounds S from fun _ hx => hx.1.2)
  have hc := hf c ⟨hac,hcb⟩
  have neg : ∃ᶠ x in 𝓝 c, f x < 0 :=
    (mem_closure_iff_frequently.mp (hsup.mem_closure hn)).mono fun _ hx => hx.2
  have hle : f c ≤ 0 := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := (neg.and_eventually (hc.continuousAt.eventually (lt_mem_nhds h))).exists
    exact lt_asymm hx hx'
  have hright : c < b := hcb.lt_of_ne (by intro h; rw [h] at hle; exact hb.not_ge hle)
  have right : ∀ᶠ x in 𝓝[>] c, 0 ≤ f x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hright)]
      with x (hx : c < x) (hx' : x < b)
    exact le_of_not_gt fun h => hx.not_ge (hsup.1 (show x ∈ S from
      ⟨⟨hac.trans hx.le, hx'.le⟩,h⟩))
  have hz : f c = 0 := by
    refine hle.antisymm (le_of_not_gt fun h => ?_)
    obtain ⟨x,hx,hx'⟩ := (right.and ((hc.continuousAt.eventually
      (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
    exact hx.not_gt hx'
  have hfin : analyticOrderAt f c ≠ ⊤ := by
    intro h
    obtain ⟨x,hx,hx'⟩ := (neg.and_eventually (analyticOrderAt_eq_top.mp h)).exists
    exact hx.ne hx'
  refine ⟨c,⟨hac.lt_of_ne (fun h => ha.ne (h.symm ▸ hz)),hright⟩,hz,hfin,?_⟩
  obtain ⟨g,hg,hg₀,he⟩ := (hc.analyticOrderNatAt_eq_iff hfin).mp rfl
  simp only [smul_eq_mul] at he
  apply Nat.not_even_iff_odd.mp
  intro heven
  rcases lt_or_gt_of_ne hg₀ with hn'|hp
  · have hgg := hg.continuousAt.eventually (gt_mem_nhds hn')
    have hpair := (he.and hgg).filter_mono (nhdsWithin_le_nhds (s := Ioi c))
    obtain ⟨x,hx,hx',hfx,hgx⟩ := (right.and ((show ∀ᶠ x in 𝓝[>] c, c < x from self_mem_nhdsWithin).and hpair)).exists
    exact hx.not_gt (hfx.symm ▸ mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hx') _) hgx)
  · obtain ⟨x,hx,hfx,hgx⟩ :=
      (neg.and_eventually (he.and (hg.continuousAt.eventually (lt_mem_nhds hp)))).exists
    rw [hfx] at hx
    exact hx.not_ge (mul_nonneg (heven.pow_nonneg _) (le_of_lt hgx))

#print axioms odd_crossing
end OrbThetaComplete

/-! Appendix B. Error propagation from four approximate readings.
The two functions below are the completed readings on the real height axis.
We separate quadrature accuracy, numerical evaluation and height movement. -/
open Set
namespace OrbThetaComplete
noncomputable section

def left : ℝ := 287133975 / 100000000
def right : ℝ := 287133995 / 100000000
def middle : ℝ := (left+right)/2

def Motion (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (2:ℝ) 9, DifferentiableAt ℝ f t ∧ |deriv f t| ≤ 2

/-- A width 10⁻¹³ enclosure for a quadrature result before truncation error.
Here n is the lower grid endpoint in units of 10⁻¹³. -/
def Sample (f : ℝ → ℝ) (t : ℝ) (n : ℤ) : Prop :=
  ∃ q : ℝ, (n:ℝ)/10^13 ≤ q ∧ q ≤ ((n:ℝ)+1)/10^13 ∧ |f t-q| ≤ 1/10^12

/-- The integers are obtained by removing the 10⁻¹² pad from each end of
the printed fixed-point interval in ThetaCertificate.py. -/
structure Input (f d : ℝ → ℝ) : Prop where
  fm : Motion f
  dm : Motion d
  fa : Sample f left (-19173)
  fb : Sample f right 19587
  da : Sample d left 602635496879
  db : Sample d right 602635361504
  f2 : Sample f (2*middle) (-5096256149)
  d2 : Sample d (2*middle) (-4492736904)
  f3 : Sample f (3*middle) (-48437670)
  d3 : Sample d (3*middle) 22506539

theorem movement {f : ℝ → ℝ} (h : Motion f) {x y : ℝ} (hx : x ∈ Icc (2:ℝ) 9)
    (hy : y ∈ Icc (2:ℝ) 9) :
    |f y - f x| ≤ 2 * |y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (2:ℝ) 9).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (h z hz).1) (C := 2)
      (fun z hz => by rw [Real.norm_eq_abs]; exact (h z hz).2) hx hy

theorem propagate {f : ℝ → ℝ} (hm : Motion f) {n : ℤ} {t x r : ℝ}
    (ht : Sample f t n) (ht' : t ∈ Icc (2:ℝ) 9) (hx : x ∈ Icc (2:ℝ) 9)
    (hr : |x-t| ≤ r) :
    (n:ℝ)/10^13-1/10^12-2*r ≤ f x ∧ f x ≤ ((n:ℝ)+1)/10^13+1/10^12+2*r := by
  obtain ⟨q,hq,hq',he⟩ := ht
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp ((movement hm ht' hx).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
  constructor <;> linarith

theorem endpoints {f d : ℝ → ℝ} (h : Input f d) :
    10^9*f left ∈ Ioo (-1.92) (-1.91) ∧ 10^9*f right ∈ Ioo 1.95 1.96 ∧
    10^9*d left ∈ Ioo 60263549 60263550 ∧ 10^9*d right ∈ Ioo 60263536 60263537 := by
  have hl : left ∈ Icc (2:ℝ) 9 := by norm_num [left]
  have hr : right ∈ Icc (2:ℝ) 9 := by norm_num [right]
  obtain ⟨a,b⟩ := propagate h.fm h.fa hl hl (r:=0) (by simp)
  obtain ⟨c,e⟩ := propagate h.fm h.fb hr hr (r:=0) (by simp)
  obtain ⟨g,i⟩ := propagate h.dm h.da hl hl (r:=0) (by simp)
  obtain ⟨j,k⟩ := propagate h.dm h.db hr hr (r:=0) (by simp)
  norm_num at a b c e g i j k
  simp only [mem_Ioo]
  constructor
  · constructor <;> linarith only [a,b]
  refine ⟨?_,?_,?_⟩
  · constructor <;> linarith only [c,e]
  · constructor <;> linarith only [g,i]
  · constructor <;> linarith only [j,k]

theorem positive_on_base {f d : ℝ → ℝ} (h : Input f d) {x : ℝ}
    (hx : x ∈ Icc left right) : 0 < d x := by
  have hxl := hx.1
  have hxr := hx.2
  norm_num [left,right] at hxl hxr
  have hy : x ∈ Icc (2:ℝ) 9 := by constructor <;> linarith
  have he := (propagate h.dm h.da (by norm_num [left]) hy (r:=2/10^7)
    (by rw [abs_le]; unfold left; constructor <;> linarith)).1
  norm_num at he
  linarith

theorem double_interval {f d : ℝ → ℝ} (h : Input f d) {x : ℝ}
    (hx : x ∈ Icc (2*left) (2*right)) :
    10^9*f x ∈ Ioo (-510026) (-509225) ∧ 10^9*d x ∈ Ioo (-449674) (-448873) := by
  obtain ⟨hl,hr⟩ := hx
  norm_num [left,right] at hl hr
  have hy : x ∈ Icc (2:ℝ) 9 := by constructor <;> linarith
  have hm : 2*middle ∈ Icc (2:ℝ) 9 := by norm_num [middle,left,right]
  have he : |x-2*middle| ≤ 2/10^7 := by
    rw [abs_le]; unfold middle left right; constructor <;> linarith
  obtain ⟨a,b⟩ := propagate h.fm h.f2 hm hy he
  obtain ⟨c,e⟩ := propagate h.dm h.d2 hm hy he
  norm_num at a b c e
  constructor
  · constructor <;> linarith only [a,b]
  · constructor <;> linarith only [c,e]

theorem triple_interval {f d : ℝ → ℝ} (h : Input f d) {x : ℝ}
    (hx : x ∈ Icc (3*left) (3*right)) :
    10^9*f x ∈ Ioo (-5444) (-4243) ∧ 10^9*d x ∈ Ioo 1650 2851 := by
  obtain ⟨hl,hr⟩ := hx
  norm_num [left,right] at hl hr
  have hy : x ∈ Icc (2:ℝ) 9 := by constructor <;> linarith
  have hm : 3*middle ∈ Icc (2:ℝ) 9 := by norm_num [middle,left,right]
  have he : |x-3*middle| ≤ 3/10^7 := by
    rw [abs_le]; unfold middle left right; constructor <;> linarith
  obtain ⟨a,b⟩ := propagate h.fm h.f3 hm hy he
  obtain ⟨c,e⟩ := propagate h.dm h.d3 hm hy he
  norm_num at a b c e
  constructor
  · constructor <;> linarith only [a,b]
  · constructor <;> linarith only [c,e]

#print axioms movement
#print axioms propagate
#print axioms endpoints
#print axioms positive_on_base
#print axioms double_interval
#print axioms triple_interval
end
end OrbThetaComplete

/-! Appendix B. Restriction to the critical line preserves zero order.
We specify the residue by an analytic remainder on a punctured disk. -/
open Set Filter Topology
namespace OrbThetaComplete
noncomputable section

def axis (t : ℝ) : ℂ := 1/2 + t * Complex.I

theorem axis_analytic (t : ℝ) : AnalyticAt ℝ axis t := by
  have h : AnalyticAt ℝ (fun u : ℝ => (u:ℂ)) t := Complex.ofRealCLM.analyticAt t
  exact analyticAt_const.add (h.mul analyticAt_const)

/-- If the completed reading is real on a segment about t and finite order
there, multiplication by the completion unit and restriction to the line
preserve the multiplicity. -/
theorem order_bridge {F H : ℂ → ℂ} {f : ℝ → ℝ} {t : ℝ}
    (hF : AnalyticAt ℂ F (axis t)) (hH : AnalyticAt ℂ H (axis t)) (hn : H (axis t) ≠ 0)
    (hr : ∀ᶠ x in 𝓝 t, (f x:ℂ) = H (axis x) * F (axis x))
    (hf : AnalyticAt ℝ f t) (hfin : analyticOrderAt f t ≠ ⊤) :
    analyticOrderAt F (axis t) = (analyticOrderNatAt f t : ℕ∞) := by
  have hax := axis_analytic t
  have hFfin : analyticOrderAt F (axis t) ≠ ⊤ := by
    intro hz
    apply hfin
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [hr, hax.continuousAt.eventually (analyticOrderAt_eq_top.mp hz)] with x hx hzx
    rw [hzx,mul_zero] at hx
    exact Complex.ofReal_eq_zero.mp hx
  let n := analyticOrderNatAt F (axis t)
  obtain ⟨g,hg,hg₀,he⟩ := (hF.analyticOrderNatAt_eq_iff hFfin).mp (show _ = n from rfl)
  obtain ⟨r,hrr,hr₀,hrf⟩ := (hf.analyticOrderNatAt_eq_iff hfin).mp rfl
  rw [← Nat.cast_analyticOrderNatAt hFfin]
  apply congrArg (fun i : ℕ => (i:ℕ∞))
  apply AnalyticAt.unique_eventuallyEq_pow_smul_ne_zero
    (f := fun x => (f x:ℂ)) (z₀ := t)
  · refine ⟨fun x => H (axis x) * Complex.I^n * g (axis x), ?_,
      mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ Complex.I_ne_zero)) hg₀, ?_⟩
    · have hg' : AnalyticAt ℝ g (axis t) := hg.restrictScalars
      have hH' : AnalyticAt ℝ H (axis t) := hH.restrictScalars
      exact ((hH'.comp hax).mul analyticAt_const).mul (hg'.comp hax)
    · filter_upwards [hr,hax.continuousAt.eventually he] with x hx heq
      rw [hx,heq,smul_eq_mul,Complex.real_smul]
      change _ = ((↑((x-t)^n) : ℂ)) * _
      rw [Complex.ofReal_pow,Complex.ofReal_sub,
        show axis x - axis t = ((x:ℂ)-t)*Complex.I by unfold axis; ring, mul_pow]
      ring
  · refine ⟨fun x => (r x:ℂ), (Complex.ofRealCLM.analyticAt _).comp hrr,
      Complex.ofReal_ne_zero.mpr hr₀, ?_⟩
    filter_upwards [hrf] with x hx
    rw [hx,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]

/-- Laurent expansion with an analytic remainder, valid for every multiplicity. -/
theorem pole_expansion {F D : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F z) (hD : AnalyticAt ℂ D z) (hDz : D z ≠ 0)
    (ho : analyticOrderAt F z = (n:ℕ∞)) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧
      ∀ᶠ w in 𝓝[≠] z, logDeriv D w - logDeriv F w = -(n:ℂ)/(w-z) + R w := by
  obtain ⟨g,hg,hg₀,he⟩ := hF.analyticOrderAt_eq_natCast.mp ho
  simp only [smul_eq_mul] at he
  refine ⟨fun w => logDeriv D w - logDeriv g w, ?_,?_⟩
  · exact (hD.deriv.div hD hDz).sub (hg.deriv.div hg hg₀)
  have hlog := logDeriv_congr_nhds (show F =ᶠ[𝓝 z] fun w => (w-z)^n*g w from he)
  filter_upwards [self_mem_nhdsWithin, hlog.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw heq hgw hga
  have hn : w-z ≠ 0 := sub_ne_zero.mpr hw
  have hd : DifferentiableAt ℂ (fun x => x-z) w := by fun_prop
  have hv : logDeriv (fun x => x-z) w = 1/(w-z) := by
    rw [logDeriv_apply, (hasDerivAt_id' w).sub_const z |>.deriv]
  rw [heq, logDeriv_fun_mul (f := fun v => (v-z)^n) (g := g) w (pow_ne_zero n hn) hgw (hd.pow n) hga.differentiableAt,
    logDeriv_fun_pow hd, hv]
  ring

#print axioms axis_analytic
#print axioms order_bridge
#print axioms pole_expansion
end
end OrbThetaComplete


namespace OrbThetaComplete
open Set Filter Topology
noncomputable section

def completion (z : ℂ) : ℂ := (alpha:ℂ)^(-z) * Complex.Gamma z

/-- The actual completion factor from (435) is an analytic unit at every height. -/
theorem completion_unit (t : ℝ) :
    AnalyticAt ℂ completion (axis t) ∧ completion (axis t) ≠ 0 := by
  have ha : (alpha:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [alpha_gt])
  have ht : 0 < (axis t).re := by norm_num [axis,Complex.div_re]
  have hg : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro n h
    change 0 < z.re at hz
    rw [h] at hz
    simp at hz
    exact (Nat.cast_nonneg n : (0:ℝ) ≤ n).not_gt hz
  have hd : Differentiable ℂ (fun z : ℂ => (alpha:ℂ)^(-z)) :=
    differentiable_id.neg.const_cpow (.inl ha)
  exact ⟨(hd.analyticAt _).mul (hg.analyticAt
    (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds ht)),
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl ha))
      (Complex.Gamma_ne_zero_of_re_pos ht)⟩

/-- Analytic input on just the open height range used by the four tests. -/
structure Reading (F : ℂ → ℂ) (f : ℝ → ℝ) : Prop where
  analytic : ∀ t ∈ Ioo (2:ℝ) 9, AnalyticAt ℂ F (axis t)
  completed : ∀ t ∈ Ioo (2:ℝ) 9, (f t:ℂ) = completion (axis t)*F (axis t)

theorem Reading.local_eq {F f} (h : Reading F f) {t : ℝ} (ht : t ∈ Ioo (2:ℝ) 9) :
    ∀ᶠ x in 𝓝 t, (f x:ℂ) = completion (axis x)*F (axis x) :=
  eventually_of_mem (isOpen_Ioo.mem_nhds ht) h.completed

theorem Reading.analytic_real {F f} (h : Reading F f) {t : ℝ} (ht : t ∈ Ioo (2:ℝ) 9) :
    AnalyticAt ℝ f t := by
  have h₁ : AnalyticAt ℝ completion (axis t) := (completion_unit t).1.restrictScalars
  have h₂ : AnalyticAt ℝ F (axis t) := (h.analytic t ht).restrictScalars
  have hu : AnalyticAt ℝ (fun x => (completion (axis x)*F (axis x)).re) t :=
    (Complex.reCLM.analyticAt _).comp ((h₁.mul h₂).comp (axis_analytic t))
  apply hu.congr
  filter_upwards [h.local_eq ht] with x hx
  rw [← hx,Complex.ofReal_re]

theorem Reading.nonzero {F f} (h : Reading F f) {t : ℝ} (ht : t ∈ Ioo (2:ℝ) 9)
    (hne : f t ≠ 0) : F (axis t) ≠ 0 := by
  intro hz
  apply Complex.ofReal_ne_zero.mpr hne
  rw [h.completed t ht,hz,mul_zero]

def harmonics := Icc (2*left) (2*right) ∪ Icc (3*left) (3*right)

/-- Conditional transfer for B.1. The logarithmic pole is exhibited by its
principal part and a holomorphic remainder. The inputs are the completion
identities, the point quadrature enclosures and derivative bounds. -/
theorem theta_transfer {F D : ℂ → ℂ} {f d : ℝ → ℝ}
    (hF : Reading F f) (hD : Reading D d) (h : Input f d) :
    (∃ t ∈ Ioo left right, F (axis t) = 0 ∧ D (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt F (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t),
            logDeriv D w - logDeriv F w = -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, F (axis t) ≠ 0 ∧ D (axis t) ≠ 0) := by
  have hlr : left < right := by norm_num [left,right]
  have inside : Icc left right ⊆ Ioo (2:ℝ) 9 := by
    exact Icc_subset_Ioo (by norm_num [left]) (by norm_num [right])
  constructor
  · have hreal : AnalyticOnNhd ℝ f (Icc left right) :=
      fun _ hx => hF.analytic_real (inside hx)
    have ha := (endpoints h).1.2
    have hb := (endpoints h).2.1.1
    obtain ⟨t,ht,hz,hfin,ho⟩ := odd_crossing hlr hreal
      (by linarith only [ha]) (by linarith only [hb])
    have ht' := Ioo_subset_Icc_self ht
    have hit := inside ht'
    have hDz := hD.nonzero hit (positive_on_base h ht').ne'
    have hFz : F (axis t) = 0 := by
      have hh := hF.completed t hit
      rw [hz,Complex.ofReal_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (completion_unit t).2
    have he := order_bridge (hF.analytic t hit) (completion_unit t).1 (completion_unit t).2
      (hF.local_eq hit) (hreal _ ht') hfin
    exact ⟨t,ht,hFz,hDz,_,ho,ho.pos,he,
      pole_expansion (hF.analytic t hit) (hD.analytic t hit) hDz he⟩
  · intro t ht
    rcases ht with ht|ht
    · have hit : t ∈ Ioo (2:ℝ) 9 :=
        Icc_subset_Ioo (by norm_num [left]) (by norm_num [right]) ht
      obtain ⟨⟨_,hf⟩,⟨_,hd⟩⟩ := double_interval h ht
      exact ⟨hF.nonzero hit (by intro hx; linarith only [hx,hf]),
        hD.nonzero hit (by intro hx; linarith only [hx,hd])⟩
    · have hit : t ∈ Ioo (2:ℝ) 9 :=
        Icc_subset_Ioo (by norm_num [left]) (by norm_num [right]) ht
      obtain ⟨⟨_,hf⟩,⟨hd,_⟩⟩ := triple_interval h ht
      exact ⟨hF.nonzero hit (by intro hx; linarith only [hx,hf]),
        hD.nonzero hit (by intro hx; linarith only [hx,hd])⟩

#print axioms completion_unit
#print axioms Reading.analytic_real
#print axioms Reading.nonzero
#print axioms theta_transfer
end
end OrbThetaComplete



/-! Appendix B, the finite quadratic-form and interpolation data.
The numbers are from the exact formulas in checks/ThetaCertificate.py. -/
namespace OrbThetaComplete

def q₀ (x y : ℤ) := x*x+x*y+6*y*y
def q₁ (x y : ℤ) := 2*x*x+x*y+3*y*y

theorem forms_bound (x y : ℤ) :
    x*x + y*y ≤ 2*q₀ x y ∧ x*x + y*y ≤ 2*q₁ x y := by
  unfold q₀ q₁
  constructor <;> nlinarith [sq_nonneg (x+y)]

theorem search_complete (x y : ℤ) (h : q₀ x y ≤ 24 ∨ q₁ x y ≤ 24) :
    -6 ≤ x ∧ x ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6 := by
  have hb : x*x + y*y ≤ 48 := by
    obtain ⟨h₀,h₁⟩ := forms_bound x y
    omega
  have small : ∀ z : ℤ, z*z ≤ 48 → -6 ≤ z ∧ z ≤ 6 := by
    intro z hz
    constructor
    · by_contra! hn
      have : z ≤ -7 := by omega
      nlinarith
    · by_contra! hn
      have : z ≥ 7 := by omega
      nlinarith
  have hx := small x (by nlinarith)
  have hy := small y (by nlinarith)
  exact ⟨hx.1,hx.2,hy⟩

def grid : List ℤ := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]
def count (q : ℤ → ℤ → ℤ) (n : ℤ) : ℤ :=
  (grid.flatMap (fun x => grid.map (q x))).count n

def coeffs (n : ℤ) : ℤ × ℤ :=
  let r := count q₀ n
  let s := count q₁ n
  (r + 2*s,r-s)

set_option maxHeartbeats 2000000 in
theorem coefficient_table :
    ((List.range 24).map fun (i : ℕ) => coeffs ((i:ℤ)+1)) =
    [(2,2),(4,-2),(4,-2),(6,0),(0,0),(8,2),(0,0),(8,2),
     (6,0),(0,0),(0,0),(12,0),(4,-2),(0,0),(0,0),(10,-2),
     (0,0),(12,0),(0,0),(0,0),(0,0),(0,0),(2,2),(16,-2)] := by
  decide +kernel

def numerators : List ℤ :=
  [176550115,1327769325,-1164680325,5238887925,-7814203425,12309423345,
   -10001664025,5094038025,5094038025,-10001664025,12309423345,
   -7814203425,5238887925,-1164680325,1327769325,176550115]

def moment (n : ℕ) : ℤ :=
  (numerators.zipIdx.map fun p => p.1 * (p.2:ℤ)^n).sum

/- Exactness on the 16 monomials, clearing the interval factor 1/960
and the common denominator 661263482880. -/
set_option maxHeartbeats 2000000 in
theorem moments : ∀ n : Fin 16,
    960 * ((n.val:ℤ)+1) * moment n.val = 661263482880 * 15^(n.val+1) := by
  decide +kernel

#print axioms forms_bound
#print axioms search_complete
#print axioms coefficient_table
#print axioms moments
end OrbThetaComplete


/-! Finite arithmetic of the interpolated values in Appendix B.
Pack.py supplies a grid, not the answer. Each column j corresponds
to the j-th node of all 256 panels. Each of its sixteen natural
numbers has sixteen base-10^23 digits (least significant first).
For digit v the integrand enclosure is
  [(v-2·10^21)/10^21, (v-2·10^21+1)/10^21].
Existence of these enclosures for the transcendental integrands is
separate from this exact summation. No native evaluation is trusted. -/
namespace OrbThetaComplete.Quad
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def weights : List ℤ :=
  [176550115,1327769325,-1164680325,5238887925,-7814203425,12309423345,
   -10001664025,5094038025,5094038025,-10001664025,12309423345,
   -7814203425,5238887925,-1164680325,1327769325,176550115]

def digits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, u => u % 10^23 + digits k (u / 10^23)

def column (us : List ℕ) : ℤ :=
  ((us.map (digits 16)).sum : ℕ) - (256 * 2 * 10^21 : ℤ)

def total (xs : List (List ℕ)) : ℤ :=
  (List.zipWith (fun w x => w * column x) weights xs).sum

def err : ℤ := 256 * (weights.map fun w => |w|).sum
def denominator : ℤ := 661263482880 * 10^21
def correction (A : ℤ) : ℤ := 2 * A * 10^16
def divisor (t : ℤ) : ℤ := 4*t^2+10^16

/-- The pole subtraction for t/10⁸ is 2·A·10¹⁶/(4t²+10¹⁶).
Both sides of each comparison are integers. -/
def check (xs : List (List ℕ)) (t A n : ℤ) : Bool :=
  let y := total xs
  let d := divisor t
  let c := correction A
  xs.length == 16 && xs.all (fun x => x.length == 16) &&
    decide (n * denominator * d ≤ 10^13 * ((y-err)*d - c*denominator)) &&
    decide (10^13 * ((y+err)*d - c*denominator) ≤ (n+1) * denominator * d)

def gridFA : List (List ℕ) :=
  [[
   2495554208120345478251025275241412918204438960255968065036394911792502591926070322766559190026241579721418587362140265626933385791913846602688148735042609842536027196805747850421895900275074531320503715725202781219736418602199130028109772447741946596140283988816407182536741102867820079367448429556028946381908530039082370292020569118860292964602944384163548391400530,
   2069197320167596810544020891070773438589907910211006324626467446418002132050177450174682600021550475260351389143540217903012027655095056302203967843160389053288022298255280132299374500225656286901013229671502284134347452497270127023124891746679052719320234157125235802409507302371319151190301595816024016661083940393736450243254004508135241111202463863603968240096344,
   1890115923238814591168018943235285576298007190189933313007023449800801905179205063407383318019118946707080482709500191951066713317457892701928056339298094387055019375586184694096837170194804200412850102530301959528347152681304914019720366351292845721650198558278067656516063002000179413658396684900020158356781913366001810203255703535259812189702050345072505765414339,
   1900856989254384648392018974122303315209002580189416679570324987342201891154351193299762573018884097495380143711280188596892075110713479301883868752280771044630018821469592360578755310188084194500621865746701879992652641647321837018796384074081431702880187981875096737966767701880573267675730432987018819414035309674142380188396227833183317860901886674491649131196178,
   1961333996217778762371019580497028496982942520195463589326682368058501951100933343821554363019474547177442878699560194370871841741441402901939876025640171722574019359713810473585186930193201120213495761073001928013597768661325250019239983742786729774140191998703177344414758401916002750358370968339019120703660001646422040190821633583317476163901904468692759950947094,
   1994321455334489448065019932678673247045950220199210054919404756339901990813512304824214588019894010538083329595070198785783280788392780501986178949614182142013019843600275827473770530198239729697653504870301980287680255125092199019780288781552776527330197561945589675143623801973058928822390721192019703478467628667076530196748787640427133786801964481880931077500385,
   2000753224508229578667020007005990412810752240200062368134626198023602000518627624480943044020003812822314663394790200020718039935914247501999991554766722903214019997293460148395213640199941521788230688962101999043576797092597687019986085963273652398490199810424660975644434001997524328866629609966019968625150729583343020199611239277913892405101995267515039134808016,
   2000326458774735825212020003639636903566937480200040360245733193926102000445077669990288466020004879856659661941830200053180152047814823202000575863317403343945020006193558329591367170200066129379455459808702000700504904276805984020007356128430431130510200076502049716735246002000786893673416942416020007991455910288783330200079942245905412499702000785090464270918348,
   2000029357743387577472020000353899586040295880200004245012329178311002000050669236177602044020000601862639204576140200007114679460545037502000083701196078625979020000980022104997435540200011420191538379711802000132447981632648623020001528791608194352930200017561993746280702702000200774287380185720020002284184905798274500200025859295665104389202000291293032314828374,
   2000000685027288316554020000009106171872962770200000120088013502403902000001571740778494609020000020423757879538840200000263571908256195202000003379010156556035020000043043811263135140200000544947569461499902000006858090398218407020000085808252618688880200001067572733070677302000013208906511567428020000162550987548080760200001989814690158800802000024231364574421333,
   2000000000036105796147020000000008741751709110200000000229185697157402000000004566856841735020000000080842777692330200000001337127081336502000000021140932925206020000000323473927270850200000004825429656659302000000070519182383210020000001012964976504560200000014336226676642902000000200263626560198020000002764966066118070200000037771561108381202000000510978034702800,
   1999999999967292950251019999999999540595238780199999999993620659993801999999999912473930253019999999998814327830700199999999984156698683201999999999791437246930019999999997299737385320199999999965696015691701999999999573796341159019999999994846576454130199999999939820897716101999999999330081600448019999999993063833201770199999999936858954200901999999999580256010924,
   1999999999999964319089019999999999999411331990199999999999990385467601999999999999844530243019999999999997510825700199999999999960537695901999999999999380491275019999999999990369167930199999999999851735282501999999999997739692969019999999999965877464240199999999999489921266301999999999992450461450019999999999889378080410199999999998395528228201999999999976969466052,
   1999999999999999997308019999999999999999946740199999999999999998959801999999999999999979941019999999999999999617960199999999999999992811801999999999999999866355019999999999999997544180199999999999999955389001999999999999999198744019999999999999985768060199999999999999749969201999999999999995654616019999999999999925280800199999999999998728649201999999999999978591658,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999960199999999999999999999301999999999999999999984019999999999999999999660199999999999999999992701999999999999999999846019999999999999999996790199999999999999999933901999999999999999998657,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2493431813467237822791025253859552581037440200255753301080959412570502589775638221717149043026220117210043697468480265413453759941997717902686032954288243900483027175916416051376120450274869131428318793956402779208994660754110385028090182993741076411040283798974905548783656502865991100646410148419028928877018241296893650291854286692538295589902942818273636625901628,
   2067907506083351192924020877470584011411981640210863390226787101742402130552696250402088433021534834127397631280620217740120561790436957802202276290962895444655022280738416989655535880225475389708390304882902282271287908815557172023105755782638244236200233961102469765170121402369316553568982984888023996257573526958693910243046691062429096359302461763006400934750817,
   1889863061149138519860018940184600822943713030189897350653138838798601904762774122275890592019114192907645565835490191897432183388066260201927457152099366081038019368948672014618373660194731213550468756251501958730991167313335374019711706192862192888150198464714398988244370101999173420365653326123020147588311191653085100203140908887380470888302049126045026578898596,
   1901092926159180570255018976360449851827321910189437628840896170170401891347239483082940534018885836751129282593350188612145711062618638101883997413024584089930018822492070183535116390188091520111945830131601880034307203888789660018796458301251650597570187978930243817142196201880504311207354673113018818303174263688902930188380646861186069530201886471405167852709041,
   1961548167054021836674019582727691246079950410195486735029353880768801951340176412052370753019477010386365673745410194396130240150256468801940133948976230147809019362336090457715967890193227658779769377865501928280881043880181101019242661819549233773220192025387803629985160901916267038028746284180019123303884698743625800190847027970958010711801904714641227793722461,
   1994387801730718685571019933415771765692765950199218203010514112960201990903155449596551228019894992289760685954120198796488322359639663501986295186568688207211019844857249074387443970198253268540132536327201980432941690679128602019781841399428955957790197578478507115763770201973234326434142929206019705332423081442963750196768312241041153218701964686747746405139045,
   2000755957446304541405020007048224282042955240200062964034738843417002000526588204383132613020003915311000637573210200022002471541704914602000007321577948995564019997483814154275831330199943788587076372269501999070257819526021268019986396854940877769650199814015157604623561501997565467371755882173019969093121350867055880199616527754744038151401995326917308285636397,
   2000324039825149252962020003613942429396165250200040089891334480249502000442263000799067737020004850903848777321620200052886470697227244302000572933685646827281020006164928347194330830200065856874483800834902000698002116227185686020007334307568867262880200076327278631216227702000785710309246868116020007986738465121949070200079982783004680408302000786557486375812617,
   2000028989100912626455020000349572301476121060200004194488361325257602000050082491836665741020000595085270808113410200007036818745824747302000082811590392309212020000969914069191721150200011305986713595234002000131165067235304736020001514465102204013280200017402981574900835302000199020539777657081020002264970519091237600200025650242770133286202000289035324750297275,
   2000000671951328721871020000008937250421763610200000117921426321093902000001544143694866269020000020074579819460820200000259182395957069202000003324176217686614020000042363017494473490200000536545705387382302000006755008260409305020000084550816275093570200001052320814305700602000013024941938096847020000160344278489992300200001963488877508577702000023918998545194586,
   1999999999995628566968020000000008028320840720200000000217425154523702000000004381470738995020000000078014469322720200000001295060767867002000000020528074734824020000000314699381908820200000004701677481814602000000068796879897704020000000989279513270720200000014014021568834602000000195924202212177020000002707065329580410200000037005718350785202000000500931652220645,
   1999999999968038105554019999999999550726372270199999999993756477058301999999999914266959887019999999998837599003470199999999984452926491401999999999795123241927019999999997344348396100199999999966217076191701999999999579592170467019999999994906431843270199999999940362208297601999999999333599603151019999999993058503538110199999999936063923025001999999999559796857506,
   1999999999999965502813019999999999999430476830199999999999990691928301999999999999849385854019999999999997586976790199999999999961719868601999999999999398657287019999999999990645482390199999999999855895284601999999999997801679469019999999999966791507850199999999999503257630901999999999992642957307019999999999892126002870199999999998434311013201999999999977510388191,
   1999999999999999997429019999999999999999949080199999999999999999004801999999999999999980793019999999999999999633880199999999999999993105801999999999999999871721019999999999999997640950199999999999999957114301999999999999999229154019999999999999986298110199999999999999759106501999999999999995810419019999999999999927908940199999999999998772511101999999999999979315996,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999985019999999999999999999680199999999999999999993101999999999999999999854019999999999999999996940199999999999999999937001999999999999999998718,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2491310688829559990693025232486284344716881550255538579778071027613502587625178732575169488026198649680896283062890265199874555623449839902683915665085311148781027155006697227914853000274663472998578780329902777195105709303976886028070556311940052356330283608702338149244232402864157212674298153150028911316959060341554970291687391085344202208802941245631567245147368,
   2066622396244686766506020863916957627225462140210720914644452882593702129059714261334855333021519236882719327990320217577654745270583567102200588840505263651674022263260795488868823940225294864859133308940302280411727654291744053023086652334086177445790233765377714914518101602367316640909113658290023975877724797682726160242839580006127913025502459664067226549736929,
   1889613593884996403375018937169460865300959510189861759121190413477901904350198271200085163019109479049487939119610191844210089746009084601926862209724612892927019362354704746943863190194658671943091199439401957938173077259296651019703092130780267369440198371617414681522927401998172135690381395498020136867181244275405770203026588476864319584602047911750236828929360,
   1901329595149614209337018978607352711252611770189458680604129230809401891541307303690943405018887589396484531561600188627549615637502571801884127743902088274188018823532954868373991770188099047091842151178501880078150201057084466018796556170412436279870187976239411714051656401880438070398480798723018817221210416641533920188365372042040671889901886271548886211316588,
   1961761729294389015970019584952569866936434240195509826562394444808001951578921282137514009019479469118283924587390194421349636725937787701940391547309950681324019364955845033818370930193254180089851189771501928548079283482972854019245339996559548371280192052083686030533374101916531548168517602230019125907505381170380730190872468733599346905001904961184372915374682,
   1994453672035607651391019934147832961282716870199226298056804274420101990992242677114199522019895968243419895367000198807133188902212393401986410802123759533423019846107838552949802950198266742152258795320801980577540329402350703019783387322572180154670197594944229379116005401973409054189330742427019707179750327901187310196787771792772197075801964890982040592382723,
   2000758599231072728523020007089390540886915570200063547559674706509602000534406654289566018020004016180838407048400200023268604297254699502000022882994048925752019997671877766340843980199946030002373211452101999096659165671252217019986704682282866018740199817572259000848181501997606243815946445536019969557186365729701140199621774308473631715001995385871748118440269,
   2000321631348344299141020003588343857722403390200039820367221311012002000439454879447017101020004821993624911778450200052592925915113302002000570001850254612623020006136233128470120540200065583202532603236102000695481610401712095020007312239284084662100200076149225935646227402000784484936655326535020007981497181245530190200080016920017005710402000787947598311952067,
   2000028624446164105997020000345290295984018690200004144475185875458402000049501471333983008020000588371600671049420200006959661819438980202000081929702228012265020000959889987971676870200011192687419303713102000129891830103917320020001500240974731859630200017245040364879137802000197277853086009109020002245868689595625920200025442315225177123802000286788626289658471,
   2000000659100077385609020000008771150604943400200000115790027397918502000001516982506943093020000019730766117652300200000254858476579862102000003270139255560835020000041691846971175780200000528259323537150502000006653303489536676020000083309708241328460200001037261292737031902000012843230687812376020000158163800065106250200001937466551265140702000023610122231130436,
   1999999999956780675244020000000007339678853280200000000206032229520402000000004201423687452020000000075262345367160200000001254065028870402000000019930057915221020000000306128081450420200000004580677708166802000000067111468173111020000000966083757831290200000013698258420528102000000191668795082812020000002650251428391590200000036253824956206602000000491062962216550,
   1999999999968767808429019999999999560656366540199999999993889727386201999999999916027987317019999999998860482291130199999999984744620088801999999999798758806100019999999997388439388110199999999966733456162601999999999585358117630019999999994966348436060199999999940910704162301999999999337300046585019999999993056763853200199999999935331946717201999999999540374144807,
   1999999999999966648775019999999999999449023720199999999999990989021001999999999999854096251019999999999997660900730199999999999962868246901999999999999416315992019999999999990914263640199999999999859944647401999999999997862059128019999999999967682480800199999999999516266637401999999999992830864638019999999999894810426500199999999998472226869301999999999978039644628,
   1999999999999999997544019999999999999999951330199999999999999999047901999999999999999981609019999999999999999649160199999999999999993388201999999999999999876877019999999999999997734030199999999999999958774901999999999999999258448019999999999999986809070199999999999999767921101999999999999995960827019999999999999930447880199999999999998814914501999999999999980016739,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999986019999999999999999999690199999999999999999993401999999999999999999861019999999999999999997090199999999999999999939901999999999999999998777,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2489190860802392468323025211121888952445718100255323904079113673075102585474722762151035304026177177456439661645420264986199125381346003602681796902171003557959027134076950125891377170274457559724353270420202775178107462906908943028050892790055795954030283418002659300654476502862318455657717846989028893702138544465708950291519886415727452101802939666278827371998702,
   2065341993146521049285020850409932454088450180210578898397798122613202127571238074027151695021503683606678972344170217415615529588464018402198905502810331433388022245822541184499669300225114713764043129959102278555682364397154440023067581573548621550730233569952854633179934202365319433624196589608023955521757609327473660242632673693654140693202457566811527931876387,
   1889367510615666973479018934189761002348341320189826537406554918721501903941467951794017767019104805042546953265840191791399593490530015601926271504466641534154019355804213282589668480194586574975672342834701957149887605783774260019694524121640098581930198278986780376826743901997175557345623936069020126193380345438437650202912742303458101343302046702189357355095755,
   1901566986870111038303018980862914361804983260189479833847699643833901891736544192444981432018889355323761891392830188643102685094013030201884259733646471414128018824592131877196700600188106774280745327918201880124169943309157714018796677564224504693750187973801427865106177301880374533586257265810018816168028332202642500188350402239125232444501886074911675168168736,
   1961974681152372287771019587171642233973665530195532863660187772317101951817164838675847274019481923337315957681430194446529624250112157701940648816076321237748019367573023561221950750193280683587078178749101928815186417604794526019248018208109353553140192078790117895497625001916796273223895306171019128514441753585529370190897955022186272823101905208313261679791688,
   1994519068117225451640019934874875007937991610199234340232866988772401991080775639833434851019896938414421225856970198817718019993085003801986525797510378927234019847352054674501038720198280150616619631510001980721476756338409181019784926554169325640890197611342759170808221701973583111798565839127019709020443068363855550196807166196241401505501965094582433896967895,
   2000761150854253088858020007129500023436736540200064118827024907353502000542084242450435377020004115445421511276850200024516583008278109002000038240548131385911019997857667116394607430199948246202808954704401999122782588278296073019987009463392681618280199821096150667114770601997646660087585272545019970017364852657154050199626979130294451027101995444380257760225214,
   2000319233390222454288020003562841896142953080200039551683359623316502000436653438798112989020004793127694157137070200052299539010982599302000567068071705142788020006107475802064632060200065308400631824694502000692943819562695001020007289928577653964570200075967948860671688902000783218204587427696020007975739355799464210200080044738357977369902000789261701791185932,
   2000028263744611745028020000341053196712094000200004094968819068126702000048926132597573957020000581721190257415680200006883204178613530102000081055486166588796020000949949413019259930200011080289350584128902000128628230403416049020001486118876432457480200017088167308609943602000195546208331507211020002226879344006729300200025235513746069854902000284552961733317930,
   2000000646470094155861020000008607830516388430200000113693309823766302000001490251125441540020000019392244129033650200000250599289407069502000003216889142039331020000041030181333902260200000520087050322501802000006552960256508693020000082084747404223720200001022392111192299302000012663749569172133020000156009292847048500200001911744832826348902000023304703961904240,
   1999999999919515484042020000000006675162573160200000000194997638274102000000004026587516659020000000072584658472120200000001214116315940302000000019346568492592020000000297755881396400200000004462376142965702000000065462244939749020000000943368687601040200000013388822266408402000000187495951943017020000002594506134635490200000035515654009140702000000481369160611502,
   1999999999969482337861019999999999570388610060199999999994020450646901999999999917757454101019999999998882982245440199999999985031820340001999999999802344197404019999999997432009741110199999999967245091070601999999999591092557560019999999995026294369560199999999941465827101501999999999341173776958019999999993058470592070199999999934660846903001999999999521955659896,
   1999999999999967758129019999999999999466990520199999999999991277019001999999999999858665569019999999999997732659400199999999999963983746201999999999999433480777019999999999991175705150199999999999863886132801999999999997920870872019999999999968550924580199999999999528955713801999999999993014283831019999999999897432686200199999999998509293233001999999999978557458548,
   1999999999999999997655019999999999999999953480199999999999999999089201999999999999999982392019999999999999999663820199999999999999993659301999999999999999881833019999999999999997823540199999999999999960373301999999999999999286663019999999999999987301600199999999999999776423901999999999999996106020019999999999999932900560199999999999998855906001999999999999980694625,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999986019999999999999999999710199999999999999999993801999999999999999999868019999999999999999997230199999999999999999942701999999999999999998833,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2487072355880952875907025189766646172874691720255109276926011690082902583324301125976619989026155700858262157424840264772430813435202135102679676700203966415478027113127532757420421580274251395291937818582102773158037758566270608028031192815254074622270283226879818505633628502860474869762533604155028876032963921669233050291351776799665237366702938080256887989867643,
   2064066299197312093617020836949545764546920750210437341995913856719202126087274184476631786021488174378664720817680217254003856283358179302197226288799589197793022228423778602619376480224934937823518228831202276703167609746087791023048543672498032253620233374829761760670983802363324952022589805151023935189890774090801380242425974469094838241602455471264286101855785,
   1889124800488614595493018931245396273067012700189791684501584945182701903536573571147018267019100170796373620962990191738999851405582931701925685028570792972271019349297127495514910060194514922027566507034301956366129415952307990019686002121391539300990198186822154880227769001996183682972163773220020115566896008866364580202799370358939605774902045497363525830879187,
   1901805091992503634020018983127037528655058020189501087561658160962101891932939708279920459018891134425470083761740188658803817364140140601884393371004925262778018825669486783012552810188114700519890063353101880172354745548465001018796822365361909971770187971615119484152121101880313689101911713206018815143512476643354230188335736314450792523201885881482387984433897,
   1962187020869199299138019589384886511309519310195555846060125805187701952054903997327223378019484373007899037830780194471669798761376033901940905750743408014079019370187575733358360180193307168718143033170001929082196409892185160019250696388822999340230192105506395856163151501917061205673251451285019131124613833583337100190923485990684789053501905456018989367427761,
   1994583991846307191135019935596916119903403800199242329713837791561201991168755997145494544019897902818209891155370198828242956219905189801986640173971289757488019848589907984824444890198293494017316945048201980864751573381998505019786459097592742094440197627674101218480679401973756498994315711410019710854495237547097650196826495354565573023201965297547572970090611,
   2000763613301502673349020007168563502305148340200064677953763262755102000549622230986056260020004213118283367053380200025746551899068453102000053395767774819321019998041198284686041470199950437356602750408801999148629835978812177019987311216328886619420199824587017838185865401997686718073247977908019970473675881783912960199632142411422005974201995502444737743823129,
   2000316845995164818796020003537437234456123070200039283849509575029802000433858809363862050020004764307735986856210200052006330996016532102000564132607163194000020006078659460130586380200065032505412819478602000690389172153340827020007267380404712553340200075783504141634021202000781910756746054988020007969472230879100120200080066318869876650802000790500692604148489,
   2000027906961913647235020000336860632593786500200004045965293306963102000048356433691926634020000575133602048201880200006807441326171598102000080188896786814973020000940091895278038470200010968788186449435002000127374228034902332020001472098454115077200200016932359546106501702000193825585857879382020002208002400406345390200025029838942583757002000282328354601284659,
   2000000634057984695082020000008447248788600180200000111630772971888802000001463943533770338020000019058942042796220200000246403983216055302000003164415856113526020000040377903421237300200000512027525424087602000006453962877740612020000080875754229119330200001007711229423235302000012486475569738865020000153880499277161450200001886320862737182902000023002712259521623,
   1999999999883787466011020000000006034123880880200000000184312298725502000000003856836731643020000000069979696383050200000001175191536571402000000018777298358904020000000289578712033630200000004346719538594702000000063848519770733020000000921125427157090200000013085599954986302000000183404241741071020000002539811489415910200000034790981831877102000000471847481991750,
   1999999999970181968941019999999999579926451120199999999994148686148801999999999919455799527019999999998905103423890199999999985314568685701999999999805879688252019999999997475059117890199999999967751921332001999999999596793946204019999999995086239049080199999999942027038105101999999999345211923590019999999993063484285640199999999934048503101901999999999504509997090,
   1999999999999968831995019999999999999484394570199999999999991556188001999999999999863097832019999999999997802313080199999999999965067258901999999999999450164702019999999999991429995770199999999999867722438801999999999997978152763019999999999969397369140199999999999541332136501999999999993193313322019999999999899994092470199999999998545527243401999999999979064049644,
   1999999999999999997761019999999999999999955540199999999999999999128701999999999999999983143019999999999999999677880199999999999999993919701999999999999999886595019999999999999997909630199999999999999961911501999999999999999313839019999999999999987776330199999999999999784625601999999999999996246173019999999999999935269780199999999999998895530801999999999999981350370,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999987019999999999999999999720199999999999999999994101999999999999999999874019999999999999999997360199999999999999999945401999999999999999998887,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2484955200460451348727025168420834798357410580254894701251209363206902581173944548069773112026134220207074437508530264558572955649235236402677555093763969940481027092158802397285830220274044983380814958305602771134934371213745841028011456774145006680830283035337760404849702502858626495113362451336028858309842085326545600291183066350606598387802936487607203359221962,
   2062795316719271974486020823535833937629479550210296245938667245208802124607828993792227542021472709277091894682970217092820656954026543902195551209293291292719022211064631241711525050224755538427561426919102274854198856140356675023029538801353753389260233180010298592775794602361333216307474895594023914882342059020309250242219484666193012873502453377450380138932342,
   1888885452629765927683018928336261459250129870189757199395637353557101903135505502110220200019095576220133494499320191687010015988624656501925102774235229428224019342833376744970959820194443712472555598776201955586893110908811081019677526085343984678260198095123190189914482901995196510138780803984020104987714990283797670202686472627141452572502044297273796989928369,
   1902043901216138942505018985399625195037724470189522440738444340699601892130483431893241837018892926594312174247070188674651912070741945301884528644738833272837018826764905271736511200188122824651332385256301880222692927647001408018796990456514366409060187969679313586635763801880255525271001297205018814147547221417516940188321373128687853475701885691249860492719465,
   1962398746713747094282019591592281151972137340195578773502601700624801952292135704751648408019486818094788860606880194496769759551299284101941162346812326981275019372799451577596766110193333634933093759965701929349103257512291164019253374473657731722270192132231819829296336001917326338027170097775019133737941952338443900190949060796089983999901905704292680268337314,
   1994648445096167215527019936313974550623389270199250266675386270073901991256185415274722342019898861470314993457350198838708139170104402401986753932760884635306019849821409163017074880198306772439955816976901981007365399165289757019787984956399127173240197643938262260753476101973929215530796087863019712681901003524373480196845759173347308088601965499876130763411234,
   2000765987552424397171020007206591688662671420200065225056246247808702000557021875881743124020004309212897165714130200026958654610915942202000068350175005716205019998222487299629731380199952603631501714751101999174202653245165800019987609959115063671880199828045045475339520001997726419657640521367019970926138514213127660199637264343088085697401995560067089927085065,
   2000314469206048719572020003512130544840104710200039016875227451650002000431071119323429211020004735535403466347700200051713322585242827002000561195710502108840020006049787158552121020200064755553110577354602000687818092319742010020007244599674176843470200075595948020577393702000780563231610377700020007962702993700312250200080081741823082973002000791665460631402654,
   2000027554063916725526020000332712234356490370200003997460657297120302000047792332819959243020000568608399567792150200006732368770875431102000079329888669670926020000930316985005571060200010858179590474846002000126129782643060191020001458179350829834930200016777614165989168802000192115965337517105020002189237768388326420200024825291319821817402000280114827148456913,
   2000000621860399975848020000008289364587046480200000109601922435307102000001438053787344987020000018730788874989990200000242271716200019202000003112709483076257020000039734897261144370200000504079401705391202000006356295814310194020000079682550751874590200000993216624033806902000012311385855582768020000151777163660225180200001861191800669341202000022704115838399689,
   1999999999849552180549020000000005415929413700200000000173967326794502000000003692048463955020000000067445781325720200000001137268046414302000000018221945175822020000000281592577254120200000004233655578184202000000062269613908268020000000899345246160130200000012788480123941002000000179392255312767020000002486149799480100200000034079587945531702000000462495199163333,
   1999999999970866972889019999999999589273197800199999999994274472834901999999999921123460488019999999998926850387220199999999985592907098201999999999809365564795019999999997517587452990199999999968253892143901999999999602460818047019999999995146153112230199999999942593816854401999999999349405891874019999999993071669454320199999999933492851427101999999999488006540631,
   1999999999999969871460019999999999999501252730199999999999991826786301999999999999867396956019999999999997869920450199999999999966119654401999999999999466380501019999999999991677319830199999999999871456200901999999999998033942016019999999999970222333050199999999999553403032801999999999993368049635019999999999902495931720199999999998580945745801999999999979559634152,
   1999999999999999997862019999999999999999957510199999999999999999166601999999999999999983862019999999999999999691370199999999999999994169601999999999999999891171019999999999999997992410199999999999999963391901999999999999999340012019999999999999988233900199999999999999792536301999999999999996381453019999999999999937558270199999999999998933832701999999999999981984666,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999401999999999999999999988019999999999999999999740199999999999999999994401999999999999999999880019999999999999999997490199999999999999999948001999999999999999998938,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2482839420835947891415025147084732643225495630254680179977650642275102579023683660700890623026112735822706868739500264344628879502831153302675432117351582961777027071171115579368725070273838327663615425161702769108835013291397672027991685052778585859640282843380424729374787202856773371793069583960028840533179588871530330291013759179416687185902934888371210435675627,
   2061529047948581168380020810168832460851842010210155610716720103213102123132908808363074555021457288379404493541250216932066853271969386902193880275010568666435022193745221573587821030224576516955786845562702273008791464615412741023010567129482235118880232985496316881200420402359344246576827308145023894599328185445206690242013206608339147888802451285394587067572805,
   1888649456143786260717018925462251088309740350189723081075101679994901902738254083582965402019091021222609542883020191635429235479409952501924524733611221470170019336412889878352651930194372945678877312049401954812173234153315334019669095968169095305440198003889531522759917701994214036342509851038020094455823289903949300202574049083974947761202043101921142853143186,
   1902283405267984598101018987680580603456538400189543892372899985904901892329164965893100772018894731723187186557230188690645870544984898501884665543623957541268018827878273144179020100188131145517970692545801880275172814666635176018797181720389563879560187967992837013707200001880200030413662471458018813180016845738905680188307311541192858628801885504202911368109957,
   1962609856982455375088019593793804897108233330195601645731002757517001952528856938547800225019489258563059037821940194521829109160354859701941418599817214592990019375408601455071059570193360081685333211396601929615900991161146342019256052397903909528230192158965693020686345501917591662828496705186019136354346755241336960190974678598433813986901905953125487774257365,
   1994712429742612738314019937026068591822555640199258151293706359647901991343065567176993917019899814386348468547680198849113711420026825501986867075145094230957019851046569020361214870198319985971633141966601981149318868944326502019789504134328400348930197660135251036157771201974101261183863129802019714502654766686879250196864957560665077293901965701566806435642913,
   2000768274580575041795020007243595232279486770200065760250212987492302000564284426983013974020004403742675773899700200028153034200563835402000083105286277311752019998401550137531236600199954745194777542889701999199502780349926531019987905709739343569510199831470418260964180401997765766723538361305019971374771801341050300199642345116533348734901995617249217412483375,
   2000312103064264239545020003486922482031024290200038750769867565642302000428290494543699570020004706812323462748510200051420534199705986202000558257632326004426020006020861917169318970200064477579565963953502000685230999932903939020007221591248955193040200075405336248265468602000779176262454481266020007955438776766087380200080091086917497550502000792756889854792408,
   2000027205016657110698020000328607634529865410200003949450976178525002000047233788324940141020000562145147409918790200006657982027762521102000078478416402561669020000920624231825120570200010748459211418892502000124894853623489492020001444361205953009990200016623928206464973502000190417325782587054020002170585349183216240200024621871279600986702000277912400379818292,
   2000000609874035780611020000008134137604553530200000107606269964624902000001412576012906143020000018407714461146480200000238201655889263902000003061760213694609020000039101048062432680200000496241345126583602000006259943671111197020000078504960570837180200000978906288407690202000012138457770674791020000149699032160049430200001836354825399163002000022408883605427173,
   1999999999816766251388020000000004819960273260200000000163954032608002000000003532102423501020000000064981269397020200000001100323641642902000000017680212279976020000000273793553389880200000004123132861409102000000060724860092067020000000878019557299780200000012497353175735602000000175458605094588020000002433503633875550200000033381255031437402000000453309622710428,
   1999999999971537617074019999999999598432117920199999999994397849277401999999999922760871355019999999998948227696960199999999985866878039401999999999812802126224019999999997559594941800199999999968750953318401999999999608091783678019999999995206008393840199999999943165661226401999999999353747356382019999999993082894513740199999999932991883310901999999999472415447675,
   1999999999999970877579019999999999999517581370199999999999992089064901999999999999871566749019999999999997935538650199999999999967141780201999999999999482140596019999999999991917857240199999999999875089993801999999999998088275014019999999999971026323770199999999999565175383701999999999993538587405019999999999904939466640199999999998615565295101999999999980044424880,
   1999999999999999997958019999999999999999959390199999999999999999202901999999999999999984551019999999999999999704320199999999999999994409601999999999999999895567019999999999999998072010199999999999999964816601999999999999999365219019999999999999988674880199999999999999800166201999999999999996512024019999999999999939768690199999999999998970854001999999999999982598188,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999988019999999999999999999750199999999999999999994601999999999999999999886019999999999999999997610199999999999999999950401999999999999999998987,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2480725043202211702856025125758616542083773380254465716018759067378602576873549004161537075026091248024106895175260264130601904061219171902673307805387848659659027050164828093096172990273631431806079582522802767079777334335722861027971878036640225341540282651011746253230486602854915539842265721748028822703382640500131180290843859394321199232602933282590328289671506,
   2060267495035603817332020796848575932230980460210015436811547534965502121662519840028566919021441911762076720942300216771743356994814656202192213496569542892900022176465671044318349030224397874777426996920002271166960691488056732022991628825197268642170232791289657833396369402357358062823388415348023874341064828426515280241807142608562918879102449195121581746022673,
   1888416800114355532929018922623259436081075350189689328523428522202901902344809620799084087019086505712205028420950191584256653888788307001923950898803435198869019330035595234051160430194302621009253353512901954041964269820036930019660711723903524271800197913120817340937571901993236259008899075987020083971206154923209890202462099697454012116102041911306452956561943,
   1902523594902734296363018989969807256878759770189565441462282489165101892528973934945481676018896549705191707958220188706784595843699125001884804056450624932866018829009476318027975880188139661963566726963101880329782737079736758018797396039715476662710187966554516456263235301880147192844860208560018812240805539153391290188293550410034630614501885320330342398818719,
   1962820349999239288551019595989436775186078860195624462491703283980101952765064707190905348019491694378100576085220194546847453373774674901941674505325197714125019378014976060498884070193386508431618526650201929882583675071071350019258730097185212250890192185707321928594385401917857172652386588700019138973749202524348380191000338560792788172501906202508594469738518,
   1994775947663857854516019937733216572589805620199265983745506672279001991429398132438426205019900761582004033327500198859459816524077567101986979602401276231145019852265398499196710350198333134700926263796901981290612634485387793019791016635302575791470197676265078272051190301974272635750905405390019716316751158701091930196884090427063274585801965902618325258727887,
   2000770475353473494935020007279584721569992820200066283650785278126902000571411127991122370020004496720971637861240200029329833138702485002000097662612448685020019998578402722316595370199956862213223163589001999224531953325812345019988198486153937319010199834863320593198980101997804761151726059521019971819594784185916080199647384922999956118001995673993024467124616,
   2000309747609730659745020003461813683500168680200038485542584148189302000425517058599273434020004678140096854137130200051127985968633541102000555318619991954689020005991886720002662110200064198620227962449002000682628310610807835020007198359946161422240200075211724086206884102000777750477366113289020007947686658034564800200080094433283984604402000793775858369001979,
   2000026859786360534641020000324546467453842280200003901932331655593102000046680758692365989020000555743411263137590200006584276618476407002000077634434583477895020000911013184776706440200010639622683837281702000123669400129961878020001430643655271541570200016471298656298576802000188729645556053737020002152045035781978540200024419579121826296202000275721094065543573,
   2000000598095632205434020000007981528055738550200000105643333406245202000001387504407841901020000018089649448937550200000234192979072766902000003011558343385029020000038476242206236100200000488512034658366802000006164891196005031020000077342808838773210200000964778232635105602000011967668836270643020000147645852794939040200001811807134783900302000022116984660003828,
   1999999999785387344569020000000004245611738270200000000154263916791102000000003376880851138020000000062584549964980200000001064336551434502000000017151808589560020000000266177788063420200000004015100890468502000000059213602389872020000000857139914263980200000012212111253502302000000171601924839889020000002381855820639800200000032695768892892602000000444288100557506,
   1999999999972194165036019999999999607406439060199999999994518853674001999999999924368463864019999999998969239913140199999999986136524419101999999999816189684099019999999997601082029960199999999969243059122401999999999613685527418019999999995265777891740199999999943742086808801999999999358228254122019999999993097031682200199999999932543644254401999999999457707631605,
   1999999999999971851378019999999999999533396400199999999999992343268201999999999999875610920019999999999997999223310199999999999968134461901999999999999497457098019999999999992151783590199999999999878626332201999999999998141187324019999999999971809837830199999999999576656026401999999999993705019412019999999999907325936490199999999998649402159401999999999980518631245,
   1999999999999999998051019999999999999999961200199999999999999999237601999999999999999985212019999999999999999716730199999999999999994640001999999999999999899792019999999999999998148560199999999999999966187501999999999999999389493019999999999999989099880199999999999999807524801999999999999996638044019999999999999941903590199999999999999006636001999999999999983191586,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999989019999999999999999999760199999999999999999994901999999999999999999891019999999999999999997720199999999999999999952701999999999999999999034,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2478612093653582469225025104442762348125494720254251312278417896907402574723571026535118635026069757129336436202630263916495339946353444902671182192213962372138027029140294979910368800273424299467019050239202765047798920563704506027952036110646321370740282458235654746123879802853053039258806308018028804820857097890668650290673371100850974311602931670305957527762804,
   2059010660045103872674020783575098062308885200209875724695456672341802120196668206249535546021426579500614522037990216611851069979834086102190550884487441556548022159226100075176175320224219613251340025659002269328721688405727920022972724055760237383090232597392152112555743802355374684934639356628023854107766616225563780241601294969525098016102447106655936756802818,
   1888187473604444017190018919819180529624201580189655940721157905786601901955162385613045743019082029596946382708260191533491411027502024001923381261870219519690019323701420644308493240194232737820917691711801953276260642955757746019652373305951648162720197822816679378584688501992263175492268946583020073533848082022073180202350624427719181205802040725430534580046536,
   1902764460902912220165018992267208919921017470189587087006278085868801892729899985920449149018898380433621485887300188723066992766648245301884944172023912380612018830158400829822814650188148372832766469784701880386511030989100329018797633297242665649200187965363178478928932301880097000874636659805018811329797404106035250188280088592020763676801885139620938756449145,
   1963030224115401745132019598179156101193208240195647223534057406440301953000756049969977672019494125505621348475460194571824401217331991601941930058936362771872019380618526421992505920193412914632060488478401930149145407017194373019261407507458838839550192212456016347110684201918122860106352438102019141596070569878182900191026039849295558283701906452433212222324269,
   1994839000740437942791019938435436858466055130199273764208000857775601991515184797174373335019901703073056135772490198869746599003890398301987091515818104440284019853477908671794183660198346218717881613972601981431247363951322401019792522463424634346410197692327756673517834401974443339050735645887019718124185041463494700196903157685542231941401966103029438523605762,
   2000772590832609226275020007314570683640028520200066795372467638505102000578403216458914938020004588161076691292040200030489193308501120502000112023658764257354019998753060925266013800199958954853149437231101999249291903926078748019988488306274672728530199838223936580619459401997843404820937337532019972260626492721260870199652383953724247524701995730300416443174605,
   2000307402880912813730020003436804769630380510200038221202333233303802000422750932792393846020004649520298738186070200050835697731598013602000552378917632145581020005962864515477396130200063918710155916402502000680010435740508006020007174910537328923640200075015166308689305602000776286499265543414020007939453661088509520200080091859485829948102000794723238393319701,
   2000026518339442688402020000320528369286325350200003854900822123377102000046133202551798469020000549402757935828750200006511248071592119702000076797897825097045020000901483392367499190200010531665628689600702000122453381081599739020001417026331066707740200016319722455774650202000187052902382613258020002133616713058817100200024218415045855839702000273540926756014166,
   2000000586521973167701020000007831496671483150200000103712636640994002000001362833239513989020000017776525290870030200000230244871720061102000002962094271390775020000037860367237505170200000480890162195815902000006071123278970737020000076195922254759850200000950830483439033602000011798996750285697020000145617375433034980200001787545945736369302000021828388294059358,
   1999999999755374146820020000000003692292982130200000000144888666819002000000003226268472019020000000060254045078040200000001029285430558602000000016636448512239020000000258741499053720200000003909510056246302000000057735196030048020000000836698009732080200000011932648217195702000000167820869338070020000002331189443523090200000032022918417265302000000435428017535290,
   1999999999972836876514019999999999616199348580199999999994637523843501999999999925946667006019999999998989891592080199999999986401889556301999999999819528561687019999999997642049403020199999999969730168120101999999999619240804997019999999995325435733310199999999944322626426701999999999362840777935019999999993113956890180199999999932146232602301999999999443854745658,
   1999999999999972793851019999999999999548713270199999999999992589633501999999999999879533075019999999999998061028620199999999999969098504101999999999999512341818019999999999992379270230199999999999882067672301999999999998192713714019999999999972573361060199999999999587851656801999999999993867436609019999999999909656557520199999999998682472323801999999999980982459305,
   1999999999999999998139019999999999999999962920199999999999999999270901999999999999999985846019999999999999999728640199999999999999994861201999999999999999903850019999999999999998222150199999999999999967506701999999999999999412868019999999999999989509440199999999999999814621301999999999999996759665019999999999999943965450199999999999999041218401999999999999983765496,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999770199999999999999999995201999999999999999999897019999999999999999997830199999999999999999955001999999999999999999078,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2476500598183833622606025083137444931467558480254036971650950438454502572573780083469605771026048263455569305282740263702312489308001239502669055312090951466115027008097870529758345920273216934298278536447502763012937294460865011027932159659139836457380282265056074926374374002851185909997292557127028786886008462941928680290502298401786767001002930051559479715499648,
   2057758544956462113040020770348431676185885030209736474831605517132402118735359930280544620021411291669557133216910216452390884197587008902188892449180714991503022142026628063596252260224041733726017101021102267494089502397368307022953852987380384605030232403805619837777157402353394132692776648631023833899647129790738960241395665983509646105802445020022122299130604,
   1887961465656587675163018917049908150022988930189622916645947630381101901569302616785976228019077592784486081981470191483132642534985136601922815814823893496286019317410293438073551950194163295465644829577501952515056719798516972019644080667088301946510197732976742668512361501991294783075971752490020063143732819872355880202239623227061676515602039544294112976760108,
   1903005994078976518546018994572689620025594510189608828007015014869801892931932788037493194018900223801973015735640188739491967873713574901885085879163831360605018831324932836920692680188157276971120963299001880445346038347154835018797893375746573894540187964417649543977475001880049442808359249558018810446876458503073780188266924942723970569701884962063469265861331,
   1963239477709545272046019600362942475828881210195669928610391820626601953235928036924422499019496551911645559361580194596759564953050607801942185256283724131981019383219203900861550830193439299750122795083301930415580318323094804019264084565015697475750192239211089369419320301918388717830310900243019144221232449058980400191051781633130413189701906702890582271778472,
   1994901590855124457732019939132747850535567170199281492858897997700901991600427253928711861019902638875358907352620198879974204337515369501987202816695458029284019854684110739229180160198359238114003353867201981571223741787858329019794021622977394646480197708323300912253317601974613370923482288317019719924951506052526160196922159251548199918701966302798923445577878,
   2000774621973450996939020007348563584336742320200067295529147390490402000585261923787012490020004678076222266667420200031631256004177213702000126189924833688936019998925540564751727980199961023280381897114501999273784359585352377019988775187980535513150199841552450036968708501997881699607795584750019972697885945213682450199657342399929460596601995786173299698697043,
   2000305068914837354097020003411896343891619250200037957757874534253802000419992236172805933020004620954478640242420200050543689040674490902000549438766176002109020005933798216647794160200063637884021773629202000677377782500261877020007151247748625346310200074815717204821864702000774784945924535138020007930746755306198590200080083443520216738002000795599896283604485,
   2000026180642509555428020000316552978010596900200003808352562790182502000045591078678659934020000543122755380727550200006438891922936311702000075968760758825070020000892034402621561150200010424583653938900202000121246755169978561020001403508862196989790200016169196497651698902000185387073359538371020002115300257893088820200024018379151856617502000271371915796743068,
   2000000575149885917782020000007684004693447370200000101813709523149602000001338556844587884020000017468274237016770200000226356528903427502000002913358499961757020000037253311856513140200000473374432472229302000005978624951253384020000075064129056041920200000937061084100826402000011632419386661019020000143613351787533510200001763568494198006102000021543063992052185,
   1999999999726686344322020000000003159426795510200000000135820153429302000000003080152449690020000000057988208883290200000000995149352076102000000016133851854358020000000251480973177530200000003806311624650202000000056289007236256020000000816685673391580200000011658859620012502000000164114114136708020000002281487838743630200000031362495538452002000000426726794950481,
   1999999999973466007462019999999999624813993610199999999994753897222101999999999927495906923019999999999010187284200199999999986663017140201999999999822819093333019999999997682497976470199999999970212243021001999999999624756441308019999999995384957142770199999999944906829678801999999999367577370036019999999993133549691560199999999931797798340701999999999430829166849,
   1999999999999973705964019999999999999563546980199999999999992828391601999999999999883336721019999999999998121007320199999999999970034690601999999999999526806273019999999999992600484380199999999999885416412901999999999998242888172019999999999973317368740199999999999598768831801999999999994025928156019999999999911932523240199999999998714791493601999999999981436111791,
   1999999999999999998223019999999999999999964570199999999999999999302801999999999999999986453019999999999999999740060199999999999999995073501999999999999999907749019999999999999998292910199999999999999968775901999999999999999435377019999999999999989904110199999999999999821464901999999999999996877035019999999999999945956680199999999999999074639901999999999999984320530,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999790199999999999999999995401999999999999999999902019999999999999999997930199999999999999999957101999999999999999999121,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2474390582686037562668025061842938177505718820253822697021100582420902570424206437952304444026026767319088649319560263488056645795038001402666927199199357273994026987037908277602225470273009339944697872683902760975229914371321779027912249065885902208510282071476926414031818102849314191968574354450028768899241876529074340290330645397104187349702928426392256801927211,
   2056511151663894031194020757168608715563472800209597687674021886505102117278600941343300810021396048342478643667160216293363681745691342702187238200965154370125022124867373384148574130223864237539589958771002265663079075925856966022935015785215097411010232210531870584402009002351416425774689560446023813716918902262456140241190257932415992076702442935244506083262525,
   1887738765293163174752018914315335835181350550189590255272601595125301901187220520271536447019073195182105521787640191433179479908162657001922254549631033780989019311162140443859707130194094293289778099699701951758346808056607831019635833759461517696800197643600625568961939801990331078972651664225020052800843371650657750202129096039947547109902038367897831603431738,
   1903248185269421837849018996886153648627325650189630663469076586634501893135062033009967315018902079703945119783510188756058429501992505501885229166705511539394018832508958619454735370188166373225107056781301880506276107174461687018798176158029815489140187963716756035188020801880004506946968200742018809591926638268754000188254058316508383658801884787646686674640145,
   1963448109187483405502019602540775784691341870195692577475998484839001953470577768780009344019498973562513202404340194621652560074841149501942440093033191702950019385816960191407631000193465663252621247467701930681882573865571757019266761206480586346760192265971857390971009801918654738496628225840019146849156748485918410191077563084552678334801906953871975318360845,
   1994963719892840114067019939825167984520922130199289169876393032343601991685127201573418046019903569004845117943890198890142778948626632001987313506344310935397019855884016030257280510198372192982242020786601981710542468609891682019795514118422383399280197724251727615435257601974782731230480808808019721719045871677795980196941095042963294504901966501925583069271901,
   2000776569725455800617020007381573828301086640200067784234094768890702000591988475220312897020004766479579010075290200032756161929603268102000140162904612172072019999095857405980027330199963067660257533948701999298011043380908420019989059149113214913800199844849044475933932601997919647386754818835019973131392147565052290199662260452818493519401995841613581518907068,
   2000302745747108930872020003387088993015684440200037695217773312248702000417241085557547415020004592444160720828340200050251979162593715402000546498403372286058020005904690701421306280200063356176112330944902000674730753881691241020007127376261067837040200074613430580585800502000773246429985427629020007921572856033700500200080069262819718185702000796406692544452816,
   2000025846662357720329020000312619933442425920200003762283685796690802000045054345995988411020000536902972718988670200006367203715902112102000075146978038779286020000882665763128937550200010318372355144196502000120049480866152995020001390090874180124810200016019717628107352002000183732134967434984020002097095539290310580200023819471442151242002000269214077343209212,
   2000000563976240554656020000007539013868624270200000099946087819879002000001314669628366880020000017164829327784050200000222527154720404902000002865341633536836020000036654965910376540200000465963562972995802000005887381384511019020000073947259009854070200000923468094385235102000011467914794720695020000141633535411785720200001739872035110353702000021260981430948343,
   1999999999699284601857020000000002646449313630200000000127050427095302000000002938422340912020000000055785527053680200000000961907800145402000000015643743731437020000000244392565185800200000003705457723127802000000054874413064162020000000797094869978160200000011390642685074902000000160480355266646020000002232734591775390200000030714295199688202000000418181890159263,
   1999999999974081810086019999999999633253481180199999999994868010860701999999999929016606808019999999999030131532040199999999986919951193901999999999826061623848019999999997722428885970199999999970689250531601999999999630231328195019999999995444318409360199999999945494262484701999999999372430715694019999999993155693176790199999999931496541919901999999999418603980210,
   1999999999999974588653019999999999999577912120199999999999993059766801999999999999887025273019999999999998179210740199999999999970943785201999999999999540861692019999999999992815589220199999999999888674896701999999999998291743915019999999999974042325850199999999999609413972401999999999994180581444019999999999914155004770199999999998746375098301999999999981879788143,
   1999999999999999998304019999999999999999966150199999999999999999333301999999999999999987034019999999999999999751020199999999999999995277301999999999999999911495019999999999999998360940199999999999999969997101999999999999999457049019999999999999990284410199999999999999828064201999999999999996990298019999999999999947879610199999999999999106937901999999999999984857286,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999800199999999999999999995601999999999999999999907019999999999999999998030199999999999999999959101999999999999999999162,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2472282072952432838802025040559514985289754700253608491264013538153302568274880260086674600026005269035284408645240263273731094526949219402664797887638919096180026965960760999950014420272801520044074252469702758934714174089847949027892304714067441815460281877502123684186243902847437925039255013185028750860962113277430410290158416183918812313502926794845630545701706,
   2055268481976668584203020744035660240796581740209459363667622461117202115826397074801169872021380849591989568814130216134770334862721233802185588150056011135757022107748453389525534450223687126019838592549402263835705246942009822022916212613370207084190232017572703384520688702349441583751939249729023793559793418496312500240985073087751499567902440852347353226755423,
   1887519361516662566539018911615356882616711900189557955573098103029001900808906269501658023019068836696717890922520191383631050530249679201921697458212762116995019304956887992603838740194025730634257981857501951006125157187874194019627632534595267098030197554687939790407196301989372060324505329906020042505161997558007830202019042803041881287202037196242252351402698,
   1903491025340880904719018999207505562311100400189652592399514158767901893339277435188618157018903948033440517271960188772765287782810878001885374023499383591560018833710364582284330410188175660442148076701201880569289591777496205018798481526924457714050187963259324281641208401879962181587223487923018808764831799896985330188241487566555809837401884616359327922160656,
   1963656116982151625915019604712636197459912980195715169889127255865801953704702376884217050019501390424879511771630194646503005304064767901942694564883537770897019388411747320710887500193492004609722852462601930948046372078539245019269437368812365432190192292737640112563975101918920914810164981473019149479765693829359990191103383378892020048101907205368691610150387,
   1995025389740574464467019940512715729881644860199296795439157220953801991769286345208439865019904493477525133261660198900252470195750792401987423586086621416625019857077636000190216190198385083416983178343001981849204261087758938019796999954398704892730197740113055354579642801974951419854164850883019723506463684626609490196959964980095410683501966700408246173210799,
   2000778435032078034268020007413611759022917410200068261599963060406602000598584089844813806020004853384256799519740200033864051196950869402000153944086381119808019999264027160737427350199965088157621623450201999321973673994391181019989340207476653825970199848113903105968434801997957250030041098530019973561164092659183930199667138303566710966901995896623170037841076,
   2000300433411926281538020003362383287170097730200037433590402237337302000414497595550669660020004563990843982553610200049960587080890596102000543558063811163293020005875544812782582330200063073620331479650902000672069748711973163020007103300710738821450200074408359760893125902000771671558980325646020007911938824758527940200080049394253807027402000797144481841564215,
   2000025516365974653459020000308728877236885240200003716690340331625302000044522963576152321020000530742980263788300200006296179001758748502000074332504345712740020000873377021094101760200010213027316045928902000118861516427607011020001376771989274349680200015871282647675145602000182088063080910325020002079002418502260880200023621691822555507402000267067426375601098,
   2000000552997949545477020000007396486443935170200000098109313151080602000001291166064130098020000016866124386715910200000218755962216620702000002818034377928617020000036065220384591280200000458656283849491002000005797377889960292020000072845143405209800200000910049590464868602000011305461198520699020000139677681694279850200001716453842385006602000020982110480180801,
   1999999999673130542338020000000002152809748390200000000118571714556602000000002800970051218020000000053644516224100200000000929540662935202000000015165854479930020000000237472696675110200000003606901327358402000000053490801240173020000000777917697338950200000011127896282376302000000156918308970001020000002184913534168110200000030078115316710002000000409790796144547,
   1999999999974684532861019999999999641520878190199999999994979901421301999999999930509186814019999999999049728868260199999999987172736038701999999999829256507908019999999997761843477950199999999971161161210601999999999635664422313019999999995503496856170199999999946084506642401999999999377393737045019999999993180273887700199999999931240713098401999999999407152963318,
   1999999999999975442828019999999999999591822850199999999999993283977101999999999999890602049019999999999998235688880199999999999971826531901999999999999554519023019999999999993024743960199999999999891845411601999999999998339313413019999999999974748687270199999999999619793365201999999999994331482125019999999999916325151210199999999998777238294901999999999982313684546,
   1999999999999999998381019999999999999999967660199999999999999999362501999999999999999987592019999999999999999761520199999999999999995472901999999999999999915093019999999999999998426340199999999999999971172001999999999999999477916019999999999999990650840199999999999999834427501999999999999997099592019999999999999949736490199999999999999138148801999999999999985376339,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999810199999999999999999995801999999999999999999911019999999999999999998130199999999999999999961001999999999999999999200,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2470175094674293290106025019287447265918579730253394357245216772442202566125831626871194731025983768918650797615280263059339112065539076302662667411428260269878026944866780711406962950272593478227124673533202756891427402455940466027872326986280812226660281683135576020469594202845557149031197892288028732771573576354190420289985614856431468515102925156960921942830544,
   2054030537619327801519020730949616432955257980209321503248231935335502114378754072334795277021365695489738435580170215976611705942230830402183942306568117774540022090669984411543434790223510400484199094143902262011982748940140232022897443634900305724030231824929906727648293902347469626090739655749023773428481114604386510240780113710624120282202438771354826152643246,
   1887303243309967615041018908949864352250665620189526016516618143788401900434350005672131343019064517234871044590350191334486477699549853101921144532445032907400019298794461920526791560193957606834650442300701950258385958679301922019619476943392207681300197466238290422401729501988417724203543004446020032256670217345642980201909463445233087686602036029327855778448856,
   1903734505188225160552019001536650183959963880189674613807860018816201893544568731704205367018905828684567385594700188789611454658649160401885520438411361185385018834929037256937441460188185137470634420899801880634374852965709957018798809365294296451360187963044180581451991701879922455021951214494018807965475722997769180188229211544891938873601884448190114408246906,
   1963863499553517840150019606878504167071964320195737705610978467920201953938299023140954695019503802465714406600210194671310522585024545301942948667566363067880019391003517648408472380193518323294944841650801931214065944956049889019272112989304119319200192319507760543333013401919187239508319827677019152112981828589552450191129241694559654756501907457372061029416627,
   1995086602287299872631019941195409588916508960199304369726328635481701991852906396061866433019905412309485874845670198910303426361516124001987533057255221764179019858264982229773025510198397909514036071530201981987209851833496687019798479135721909759790197755907304634383497901975119436697957152967019725287200717207844020196978768985668103143301966898245767173990333,
   2000780218830778896347020007444687658898678140200068727738788771457802000605049980584753326020004938803304666680160200034955063325371840002000167534952729248453019999430065487140979810199967084936824596945501999345673965673977138019989618380836603434470199851347208825159010301997994509407594389243019973987220759712964330199671976143314793504701995951203974160444149,
   2000298131942098232495020003337779780131140070200037172883943241470202000411761878562888627020004535596002476432270200049669531498048046402000540617978946239556020005846363359017355340200062790250202451615302000669395161676058987020007079025689002308390200074200557591653136302000770060935350395672020007901851469284643980200080023914130381546502000797814113014303085,
   2000025189720538971656020000304879452894880220200003671568692743998302000043996890642525328020000524642349543468010200006225813339955975802000073525294390880484020000864167723383758750200010108544109144412402000117682819905128470020001363551826558839480200015723888312172824402000180454832979152921020002061020749146177320200023425040103706822702000264931976713469630,
   2000000542211967249066020000007256385160865300200000096302932929635102000001268040692474470020000016572094013335380200000215042173308945102000002771427539510817020000035483967394584810200000451451337833008302000005708599917520863020000071757615044658980200000896803664844101902000011145036996189459020000137745547853508620200001693311208872038702000020706421201589497,
   1999999999648186726700020000000001677970125100200000000110376415409102000000002667689791179020000000051563723436120200000000898028225642202000000014699919570240020000000230717855013950200000003510596248116902000000052137570002183020000000759146384518750200000010870520905986802000000153426711431078020000002138008740399350200000029453756741264402000000401551041096962,
   1999999999975274420561019999999999649619211620199999999995089605175001999999999931974063967019999999999068983813800199999999987421416259601999999999832404109484019999999997800743300410199999999971627949328401999999999641054743036019999999995562470809790199999999946677159395701999999999382459587039019999999993207181734190199999999931028609811801999999999396450571121,
   1999999999999976269372019999999999999605292930199999999999993501234401999999999999894070279019999999999998290490380199999999999972683655401999999999999567788940019999999999993228103960199999999999894930191601999999999998385628395019999999999975436897910199999999999629913165501999999999994478714147019999999999918444089930199999999998807395971501999999999982737993960,
   1999999999999999998455019999999999999999969110199999999999999999390401999999999999999988126019999999999999999771600199999999999999995660601999999999999999918549019999999999999998489200199999999999999972302401999999999999999498006019999999999999991003900199999999999999840563101999999999999997205051019999999999999951529510199999999999999168307701999999999999985878252,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999820199999999999999999996001999999999999999999916019999999999999999998220199999999999999999962901999999999999999999238,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2468069673441799140600024998027005940955270190253180297820601150203602563977090521980271241025962267282783805805760262844883966386845865002660535804504576304570026923756318661247490770272385218117448583827502754845406862949897708027852316264531466035070281488381187468749792702843671903721034879747028714631480292278095010289812245505873686884702923512779430656042905,
   2052797320231907245510020717910506595895674960209184106842602269022702112935677582118813482021350586106413379413170215818888647546903664202182300680516009921174022073632081762158094900223334062239771642189702260191926211015175645022878709011809079133120231632605258561569428702345500572151940145371023753323191377514646250240575382051735233765102436692290984489526359,
   1887090399636623780611018906318751069196768800189494437069573654603201900063541838028041413019060236702750376738400191285744880658252746201920595764158920846163019292674787571995195220193889921221175294267601949515123346326899735019611366936136432738150197378251275960471068001987468067611850205824020022055348812846864480201800357887657245301702034867155041341373749,
   1903978615734664446996019003873492603893808700189696726706140174245501893750925682609210383018907721551640912594510188806595843899982243201885668400323022134507018836164863303544918240188194803159944076472201880701520258267871137018799159556037124818510187963070151225439472001879885315540289410492018807193742112838370430188217229102412504802801884283127752261420015,
   1964070255388492414819019609038360428894794400195760184405695454970001954171364899944661845019506209652301928737010194696074737080384915101943202396846062076434019393592223866464995720193544618785153606405301931479935558054449038019274788005583311061600192346281545003646892001919453705361072364025019154748728014665882910191155137213055463123701907709873443178038622,
   1995147359423887883304019941873268095869538030199311892917502688050401991935989071390397477019906325516889782625990198920295796641922959001987641921193708176495019859446066424062287030198410671370622286887601982124559989287092846019799951667382863044030197771634497881554272901975286781686160279369019727061252966693219500196997506984810434552201967095437026030069225,
   2000781922053036010458020007474811749291648180200069182761991824686102000611387354200066765020005022749710722107870200036029337239716330902000180936980534052576019999593987989392707980199969058161718954883001999369113628196979768019989893686920182350110199854549144216138743501998031427387010881620019974409581113631954050199676774163161630548401996005357903485076373,
   2000295841369059611751020003313279009456040980200036913106389363679002000409034044831165098020004507261085507595870200049378830837636055402000537678377116563655020005817149113936173250200062506098870065813002000666707383338919903020007054555742720700750200073990076441846582102000768415156465266339020007891317543908801900200079992898197307945302000798416429088454879,
   2000024866693420675444020000301071305769392590200003626914926651974602000043476086571121682020000518600653324224450200006156102298423353802000072725302919848185020000855037416574010910200010004918296271321602000116513349149608473020001350430002013343490200015577531333622187802000178832419356424615020002043150377323051020200023229516002383511002000262807741030290044,
   2000000531615289443333020000007118673250140050200000094526500302063402000001245288120660695020000016282673576023010200000211385018708974602000002725512024408239020000034911100177285240200000444347480148738502000005621033054958718020000070684508236015100200000883728426282449602000010986620759260354020000135836892932723870200001670441446326941502000020433883849342374,
   1999999999624416634173020000000001221405023840200000000102457098751502000000002538478033378020000000049541725591340200000000867351163612602000000014245679520982020000000224124592283640200000003416497118311202000000050814127942304020000000740773289869040200000010618418651516602000000150004318510175020000002092004524758480200000028841023224967102000000393460187999560,
   1999999999975851714289019999999999657551468530199999999995197157999001999999999933411652081019999999999087900876070199999999987666036673001999999999835504801281019999999997839130094020199999999972089592730801999999999646401370420019999999995621219570600199999999947271833011301999999999387621643519019999999993236309912590199999999930858577062601999999999386471921043,
   1999999999999977069141019999999999999618335710199999999999993711744801999999999999897433104019999999999998343662610199999999999973515861901999999999999580681848019999999999993425820780199999999999897931418001999999999998430719871019999999999976107392990199999999999639779399701999999999994622359772019999999999920512926890199999999998836862750901999999999983152906159,
   1999999999999999998525019999999999999999970490199999999999999999417201999999999999999988638019999999999999999781260199999999999999995840801999999999999999921868019999999999999998549640199999999999999973389701999999999999999517348019999999999999991344050199999999999999846478801999999999999997306804019999999999999953260770199999999999999197448701999999999999986363566,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996201999999999999999999920019999999999999999998300199999999999999999964601999999999999999999273,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2465965834743910046997024976778460940861988980252966315836402277167502561828686835547191310025940764440378719805100262630368916853264146502658403100723325084500026902629725330007691680272176743331490731498902752796689753290908869027832272930229633108550281293242856791017508402841782228839676745397028696441085905747130470289638312220453329735502921862342434445796922,
   2051568831370157318998020704918359158340435270209047174868432040347802111497173158999660471021335521511743753030610215661602002422827115102180663281814049793472022056634859734494513990223158112583328638816002258375550157921325653022860008905049655909820231440600526293351658802343534441191009907944023733244132544548429520240370880351372673269802434615179784973570326,
   1886880819441113847820018903721909626545439840189463216195635758550501899696471844149046931019055995006181691519160191237405374621229614001920051145140908606094019286597789802384598920193822673118734579232701948776331396515864434019603302462496224859770197290726488333048945601986523087481849893072020011901177830514918870201691726043722521859002033709724127629366895,
   1904223347931845742148019006217938180998650970189718930108887049497501893958338071018632849018909626529184839948330188823717371122032668901885817898131788713427018837417729512766779640188204656360463061097201880770714182147680131018799531982086994996090187963336062520733400801879850751427933247573018806449514602879193960188205539088909399982001884121160932606731615,
   1964276383000837764710019611192185999892464370195782606040357016834701954403897230113791684019508611952239673793090194720795277166519402701943455748519787573139019396177818998934962670193570890560563549265001931745649510493661204019277462355611927099110192373058323127914193701919720305171025042140019157386927432916696450191181069118975009144001907962864227461971660,
   1995207663043025990852019942546309816039723810199319365192722692395901992018536094380115526019907233115973780099490198930229731135635583001987750179256330798243019860620900411305467400198423369085364418140701982261255437602733404019801417554546611607450197787294659433626375901975453454763847159025019728828616654256006170197016178905046791818701967291980928145176174,
   2000783545624353272376020007503994190594734520200069626780375783937502000617597411284157528020005105236402083842560200037087011269287691202000194151640943671019019999755810217538154950199971007995656223156201999392294366832895437019990166143415440244310199857719891541045198001998068005833485763341019974828264104370461920199681532554157256968401996059086868226439338,
   2000293561722887072639020003288881496654316400200036654265546587325202000406314202438213577020004478987517840395410200049088503246445901902000534739483568596974020005787904817097966530200062221199102975183802000664006800167817543020007029895374472095970200073776968205607325502000766734814642531272020007880343749598198920200079956421643978862302000798952267289174520,
   2000024547252181363019020000297304083071442880200003582725243048389902000042960510892192466020000512617465632348870200006087041453864415002000071932484716243461020000845985646996890060200009902145429154246102000115353061818765847020001337406128597021870200015432208381160505102000177220796332464793020002025391141735019220200023035119142814976802000260694730867932880,
   2000000521204952856593020000006983314426441540200000092779574089592302000001222903021963191020000015997799204932840200000207783737846846402000002680278837689412020000034346513082707910200000437343478429802802000005534663027028504020000069625658784053830200000870821999717423602000010830191231996322020000133951477794580850200001647841885376096202000020164468869837707,
   1999999999601784642900020000000000782601325380200000000094806499888902000000002413233470077020000000047577128913210200000000837490535566502000000013802879814460020000000217689524233790200000003324559380188102000000049519893851570020000000722790899179520200000010371493193835402000000146649905480250020000002046885438262260200000028239721383504602000000385515834216232,
   1999999999976416651505019999999999665320596260199999999995302595375101999999999934822361683019999999999106484547210199999999987906642294101999999999838558964204019999999997877005783520199999999972546072705601999999999651703443211019999999995679723383900199999999947868154365601999999999392873503433019999999993267554825680199999999930729005832801999999999377192778389,
   1999999999999977842968019999999999999630964160199999999999993915708501999999999999900693579019999999999998395251670199999999999974323839201999999999999593207892019999999999993618042300199999999999900851220801999999999998474618144019999999999976760598160199999999999649397967001999999999994762499615019999999999922532747030199999999998865652994201999999999983558607765,
   1999999999999999998593019999999999999999971810199999999999999999442801999999999999999989128019999999999999999790530199999999999999996013701999999999999999925056019999999999999998607720199999999999999974435701999999999999999535967019999999999999991671750199999999999999852182101999999999999997404977019999999999999954932330199999999999999225604801999999999999986832809,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996401999999999999999999924019999999999999999998390199999999999999999966301999999999999999999307,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2463863603968240096344024955542081203454782510252752414129182044389602559680650363949117925025919260703227665591900262415797214185873621402656269333857919138466026881487350426098425360271968057478504218959002750745313205037157252027812197364186021991300281097724477419465961402839888164071825367411028678200793674484295560289463819085300390823702920205691188602929646,
   2050345072505765414339020691973201675968105440208910707734385899079102110063246264674464180021320501774501746826000215504752603513891435402179030120276550950563022039678431603890532880222982552801322993745002256562869010132296715022841343474524972701270231248917466790527193202341571252358024095073023713191511903015958160240166610839403937364502432540045081352411112,
   1886674491649131196178018901159232388145911680189432352855762980071901899333130070234498008019051792050634073833180191189467070804827095001919510667133174578927019280563392980943870550193755861846940968371701948042004128501025303019595283471526813049140197203663512928457216501985582780676565160630020001794136583966849000201583567819133660018102032557035352598121897,
   1904468692759950947094019008569892543846483920189741223033152090025801894166795703249873422018911543511932997625730188840974953801437112801885968920751107134793018838687522807710446300188214695923605787553101880841945006218657467018799926526416473218370187963840740814317028801879818750967379667677018805732676757304329870188194140353096741423801883962278331833178609,
   1964481880931077500385019613339962177787623710195804970284969829425201954635893266823680585019511009333438215543630194745471774428786995601943708718417414414029019398760256401717225740193597138104735851869301932011202134957610730019280135977686613252500192399837427867297741401919987031773444147584019160027503583709683390191207036600016464220401908216335833174761639,
   1995267515039134808016019943214553344894480650199326786732470459502201992100549194047563399019908135123048242145880198940105380833295950701987857832807883927805019861789496141821420130198436002758274737705301982397296976535048703019802876802551250921990197802887815527765273301975619455896751436238019730589288223907211920197034784676286670765301967487876404271337868,
   2000785090464270918348020007532245082295786670200070059904128107522402000623681346261980236020005186276244809430440200038128223146633947902000207180399359142475019999915547667229032140199972934601483952136401999415217882306889621019990435767970925976870199860859632736523984901998104246609756444340019975243288666296099660199686251507295833430201996112392779138924051,
   2000291293032314828374020003264587747358252120200036396369035669374802000403602457331939261020004450776699902884660200048798566596619418302000531801520478148232020005758633174033439450200061935583295913671702000661293794554598087020007005049042768059840200073561284304311305102000765020497167352460020007868936734169424160200079914559102887833302000799422459054124997,
   2000024231364574421333020000293577433875774720200003538995860402958802000042450123291783110020000506692361776020440200006018626392045761402000071146794605450375020000837011960786259790200009800221049974355402000114201915383797118020001324479816326486230200015287916081943529302000175619937462807027020002007742873801857200200022841849057982745002000258592956651043892,
   2000000510978034702800020000006850272883165540200000091061718729627702000001200880135024039020000015717407784946090200000204237578795388402000002635719082561952020000033790101565560350200000430438112631351402000005449475694614999020000068580903982184070200000858082526186888802000010675727330706773020000132089065115674280200001625509875480807602000019898146901588008,
   1999999999580256010924020000000000361057961470200000000087417517091102000000002291856971574020000000045668568417350200000000808427776923302000000013371270813365020000000211409329252060200000003234739272708502000000048254296566593020000000705191823832100200000010129649765045602000000143362266766429020000002002636265601980200000027649660661180702000000377715611083812,
   1999999999976969466052019999999999672929502510199999999995405952387801999999999936206599938019999999999124739302530199999999988143278307001999999999841566986832019999999997914372469300199999999972997373853201999999999656960156917019999999995737963411590199999999948465764541301999999999398208977161019999999993300816004480199999999930638332017701999999999368589542009,
   1999999999999978591658019999999999999643190890199999999999994113319901999999999999903854676019999999999998445302430199999999999975108257001999999999999605376959019999999999993804912750199999999999903691679301999999999998517352825019999999999977396929690199999999999658774642401999999999994899212663019999999999924504614500199999999998893780804101999999999983955282282,
   1999999999999999998657019999999999999999973080199999999999999999467401999999999999999989598019999999999999999799410199999999999999996179601999999999999999928118019999999999999998663550199999999999999975441801999999999999999553890019999999999999991987440199999999999999857680601999999999999997499692019999999999999956546160199999999999999252808001999999999999987286492,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999993019999999999999999999840199999999999999999996601999999999999999999927019999999999999999998460199999999999999999967901999999999999999999339,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999]]

theorem exactFA : check gridFA 287133975 3 (-19173) = true := by
  decide +kernel
#print axioms exactFA

def gridDA : List (List ℕ) :=
  [[
   2259424282623450554449022708551157575938907010228174386020811932702902292041391003761082332023017009125454820800000231067823996200066696002318932066072243483649023264242120530549954260233311986002177880868002338987765868593054057023440004508117590440250234813437029915274012702351370059040421124121023536922511245838423220235508997435655271754702355556618131471516524,
   2047136695377853792479020598584326447589771890207288831997022179732702086181740458778133915020996916818205220031510211336896116464689305002127162467714256892097021410194219661858386200215488564967937609435802168705868947059641499021824239884926546685510219598341522793295429402209327369025502261156022223992025867346338850223514272423157719867002247502521398693600304,
   1910279201264822934408019144986332807864714270191931424876411213520801924732573098493015415019307571273630859054820193738830481240815888501944623265528560791660019524558504735011891530196087651603465100924701969872290011496805183019794267498352301216110198952002364918242165902000128814706222166083020112264493618493967230202278294875995502748502034765124123656476194,
   1909523368361828611538019068651950388682694710190443745526762351325601902269205452415944529019003896405388797084500189882790110735542908901897612872545644889745018967729776783277636590189633596432923532456601896328689381385433576018967769009736496472470189770502053471177933201899135926401685765994019010907408024290920720190358862199660476847201906646563370552042097,
   1962606032941306657788019595283786191611338230195634720517223436279401953072966899599642795019497176366721506702570194629472143757880474201942819265560001759018019393078413141410773330193577852595197602278501932250864867664725924019287458205032811061240192528570676250460118501921894108830642511601019185957884359856041630191541657472813559568301912383241092168486188,
   1994373880929774081693019933358275830525223710199218762196704950685601990923923732903786069019895397648017127929250198803063180110786784101986392551149127227859019846221760748211453350198271687479623077973801980674819013290706239019784950718168965754770197617767406688202866401973723728251922551204019711354788143034444050196841638790283050556701965571205508588845322,
   2000751874704065109053020006991905304299037660200062227717632278999702000517322318035411857020003802113324313924950200020653213477772476701999991584155711186113019997303917829862185110199941772256356401168501999048110424840175005019986158841304655514690199811520113649675451901997540086957837114926019968844800935238540360199614228249292205201901995307415473944622196,
   2000326387679200753248020003638718068752385050200040348461454274523802000444927710272537256020004877963573710824850200053156449937666463402000575569081718592563020006189938123105602560200066085253149876966402000699972390257922882020007349770638326316150200076427025562883535902000786019772508014085020007981424771416627590200079829044514667699802000783838673743386813,
   2000029357316647569692020000353893367094692860200004244922413763815902000050667946264918522020000601844276533560930200007114420044252275402000083697558797886033020000979971487267098380200011419492343079407902000132438394616573710020001528661119825662020200017560230664030306802000200750639669693541020002283870045126284200200025855134159012246002000291238435474153111,
   2000000685026980248377020000009106166648111530200000120087925924085802000001571739326978452020000020423734082067340200000263571522170836302000003379003956125254020000043043712663744450200000544946016517171502000006858066167198973020000085807877975964400200001067566992165541302000013208819306565884020000162549674216181020200001989795076979579702000024231074088610314,
   2000000000036105795960020000000008741751647150200000000229185694947002000000004566856782089020000000080842776269250200000001337127049759002000000021140932258448020000000323473913707250200000004825429388837602000000070519177224951020000001012964879270650200000014336224878369202000000200263593869880020000002764965481153630200000037771550793098602000000510977855280682,
   1999999999967292950252019999999999540595238790199999999993620659994001999999999912473930258019999999998814327830790199999999984156698685001999999999791437246966019999999997299737385980199999999965696015703801999999999573796341374019999999994846576457810199999999939820897776701999999999330081601393019999999993063833215420199999999936858954373501999999999580256012507,
   1999999999999964319089019999999999999411331990199999999999990385467601999999999999844530243019999999999997510825700199999999999960537695901999999999999380491275019999999999990369167930199999999999851735282501999999999997739692969019999999999965877464240199999999999489921266301999999999992450461450019999999999889378080410199999999998395528228201999999999976969466052,
   1999999999999999997308019999999999999999946740199999999999999998959801999999999999999979941019999999999999999617960199999999999999992811801999999999999999866355019999999999999997544180199999999999999955389001999999999999999198744019999999999999985768060199999999999999749969201999999999999995654616019999999999999925280800199999999999998728649201999999999999978591658,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999960199999999999999999999301999999999999999999984019999999999999999999660199999999999999999992701999999999999999999846019999999999999999996790199999999999999999933901999999999999999998657,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2258644195357148877856022701093694936485185220228103580563529796522202291374233838422794247023010776943112325002970231010181965882077455202318405102865467619059023259491491056737487050233269890958567827766102338622895741574747492023436933722575825475870234788652751748098329802351182620262506524212023535661013988989816950235502571007643244661202355554543344289350191,
   2046300580675785633326020590002508295513413780207201095518309265574602085288244062165864018020987852580824107278260211245295169928980868602126240334772461937483021400947306780672469350215396204936146439740202167787073593824439776021815137565797588081770219508552896084107352302208445613172356436670022215373430386389820640223430448643656449087602246691568817652035743,
   1910018889289219548433019141988787613821846050191897451320199231376501924352513469727847882019303366049671202182120193692739295568086577001944122255957020918657019519152584762244319480196029708415008421880201969254990277890796995019787727845374801893610198883082452549140870101999406040589638356322020104719822437121166650202199888827450275422602033953780465411180553,
   1909708066838547914550019070355575170017718340190459155413611237098201902405097223425131961019005053783949127736210189892154802274271085901897682514894390348127018968167392332859646330189635202055131501365001896315281892014210513018967323520991523709260189762774780761179142901899024456901281958463019009437252153727108830190340484827762701418501906424969883995995035,
   1962807301281746769294019597368832145657769480195656230246630598724401953293912933050730661019499435856348312596300194652472500524194303901943052273064276155252019395427007881149687650193601398608694537673101932485577909120224897019289783461061684962010192551451681726648174701922117593262618205028019188122619714972520520191562428461111613519601912580375725587792880,
   1994439304539672801188019934083971794449431710199226770484989624211401991011865238172326768019896358829157718864280198813521157514589531601986505838958400879263019847443737723024005900198284813381464122461601980815234473518999344019786446767043168155980197633643354006125049401973891534150563092002019713121444349550641870196860164311187953529001965764692262246793382,
   2000754613177589516838020007034161699349871600200062823334224137667102000525272601212658102020003904393703326098180200021934116394392116902000007296277846468913019997493469238293175670199944027710591008238301999074635499736225855019986467635536935687360199815082898096570524201997580864756403864071019969308136710215905910199619457843075383394401995366077215452990918,
   2000323969953837299052020003613038958715773880200040078298131681262302000442115394926690946020004849039470515144450200052863114990370917202000572643581987850358020006161356811105877850200065813313449918355002000697476063023187305020007328022248454853970200076253049149965446402000784844875840651253020007976794159619651370200079870424141702426102000785313167325112363,
   2000028988684871315968020000349566235221774090200004194400607585103302000050081232283305179020000595067331144075400200007036565177155206802000082808033317222435020000969864542991871160200011305302257610363302000131155677701293956020001514337239126953910200017401253119179415102000198997345166986104020002264661539983630900200025646156991408718702000288981694861533473,
   2000000671951031442648020000008937245375847190200000117921341677078302000001544142290947004020000020074556785940950200000259182022008409602000003324170208154612020000042362921868681350200000536544198324485302000006754984730775811020000084550452257270220200001052315232920796102000013024857107193155020000160343000187800150200001963469776821336602000023918715494755950,
   1999999999995628566990020000000008028320784980200000000217425152469002000000004381470682907020000000078014467976290200000001295060737872002000000020528074099673020000000314699368959540200000004701677225659302000000068796874956528020000000989279420003060200000014014019841829702000000195924170782911020000002707064766610940200000037005708413974002000000500931479227859,
   1999999999968038105554019999999999550726372280199999999993756477058501999999999914266959892019999999998837599003560199999999984452926493201999999999795123241961019999999997344348396740199999999966217076203301999999999579592170674019999999994906431846820199999999940362208356301999999999333599604071019999999993058503551480199999999936063923195901999999999559796859132,
   1999999999999965502813019999999999999430476830199999999999990691928301999999999999849385854019999999999997586976790199999999999961719868601999999999999398657287019999999999990645482390199999999999855895284601999999999997801679469019999999999966791507850199999999999503257630901999999999992642957307019999999999892126002870199999999998434311013201999999999977510388191,
   1999999999999999997429019999999999999999949080199999999999999999004801999999999999999980793019999999999999999633880199999999999999993105801999999999999999871721019999999999999997640950199999999999999957114301999999999999999229154019999999999999986298110199999999999999759106501999999999999995810419019999999999999927908940199999999999998772511101999999999999979315996,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999985019999999999999999999680199999999999999999993101999999999999999999854019999999999999999996940199999999999999999937001999999999999999998718,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2257861941004452159469022693612280948963220300228032513684144921045402290704253637702256354023004514557542734387300230952219446436871530102317874764037445351232023254705546855737901830233227428765644739517802338254230790446053862023433823929957619472590234763469624428068065602350991123850519406107023534358439652098223890235495730739275568405602355548319026403288018,
   2045466035317200638642020581434523533918730840207113477610554612853002084395725028712777216020978795936381179392120211153747480965395053802125318500187293385333021391700972406913514690215303826137455820082702166867841361426256988021806028362523142416690219418670181651914160902207562664473228428373022206740406046137454230223346455908317923893702245878684805898605731,
   1909761183064727364273019139017726060539452330191863745592664615677001923975148731122041947019299187801907314585860193646916709975068662401943623906030997734417019513772847352107560620195972021389617192909801968640180209255543631019781212215967260173730198814392520989926446801998685448697583122965020097195650434737131150202121673109390587364802033144179713081317816,
   1909893653125901699353019072069354533715128420190474679759940494597201902542263400732965626019006225202883920375990189901672753546669214501897753816408655005175018968622835867846789160189636997931027279827801896303891814853332695018966899296796188805900189755270378258471843401898915310605763708751019007991186654605700700190322355986162170824601906205927542233658157,
   1963008066743956162171019599449243149939503760195677698227248618768001953514494232654998638019501692294373530364690194675448982487718616401943285115032957626087019397774746415366445840193624944705960705255301932720384566983572174019292110641375111539890192574362379382422902701922341484374198148015019190292567280147616920191583263449654772784401912778272778738151368,
   1994504265250450457285019934804787366492464130199234727583192911117501991099272610368849026019897314466595976608950198823921911460752680401986618539428148200703019848659721766827577750198297878513141220411901980955037759962619042019787936692670545761270197649458523287866374901974058741866952478185019714882268638206948110196878633582587072566101965957643208451276566,
   2000757260664280295305020007075353177932864390200063406616248534887802000533081338928125157020004005063374252679750200023196830989899086402000022804475577842510019997680749496387335360199946258029476103495901999100884059675174150019986773405263132853670199818612783828563851201997621286628416041489019969767642023863130260199624646426968842230401995424302142693466519,
   2000321562682477051595020003587455524491850530200039808962391832825002000439309595629248660020004820157586067314370200052569912419418762902000569715831878268892020006132709754642424850200065540201424052264502000694961964227720931020007306025929642147430200076075786901208761502000783627943916706473020007971639691380497040200079905407289537257302000786710841328002097,
   2000028624040567746806020000345284378880196820200004144389544814815402000049500241467609968020000588354074864263400200006959413974906966202000081926223705842184020000959841531366627790200011192017413944817802000129882634284919171020001500115688215220910200017243345910838730002000197255103635382348020002245565492101129240200025438303927695657302000286735947973606636,
   2000000659099790533224020000008771145732088980200000115789945594000902000001516981149125633020000019730743824601030200000254858114402770802000003270133431306122020000041691754233267710200000528257861061069002000006653280641916538020000083309354561154260200001037255866651218902000012843148169525093020000158162555904941900200001937447950363809702000023609846435742573,
   1999999999956780675459020000000007339678803370200000000206032227612702000000004201423634739020000000075262344093660200000001254065000384902000000019930057310279020000000306128069089290200000004580677463196902000000067111463440337020000000966083668375710200000013698256762094902000000191668764868081020000002650250886625440200000036253815384565802000000491062795432336,
   1999999999968767808429019999999999560656366550199999999993889727386401999999999916027987322019999999998860482291220199999999984744620090501999999999798758806133019999999997388439388720199999999966733456173801999999999585358117829019999999994966348439490199999999940910704219101999999999337300047479019999999993056763866280199999999935331946886401999999999540374146469,
   1999999999999966648775019999999999999449023720199999999999990989021001999999999999854096251019999999999997660900730199999999999962868246901999999999999416315992019999999999990914263640199999999999859944647401999999999997862059128019999999999967682480800199999999999516266637401999999999992830864639019999999999894810426500199999999998472226869301999999999978039644628,
   1999999999999999997544019999999999999999951330199999999999999999047901999999999999999981609019999999999999999649160199999999999999993388201999999999999999876877019999999999999997734030199999999999999958774901999999999999999258448019999999999999986809070199999999999999767921101999999999999995960827019999999999999930447880199999999999998814914501999999999999980016739,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999986019999999999999999999690199999999999999999993401999999999999999999861019999999999999999997090199999999999999999939901999999999999999998777,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2257077535054281749692022686107065005077111750227961186812696788693102290031463977502249349022998222096442149255050230893937626465852306102317341060518340251307023249884387003791634030233184600305852490382002337881778702293356658023430675195287324782420234737888175724603690102350795573824821027283023533014815616859416790235488476774455431585602355537945308796689052,
   2044633071268512391083020572880499877785592730207025979625681300091702083504197562109036592020969747033069627907960211062254585671142049102124396979782709427458021382455378581398102270215211430221633584672602165948188951513369829021796912443238049864120219328695062626163594602206678539681942293818022198093118651258270140223262295848269760173302245063885310401447310,
   1909506079315978654379019136073123613846236830191830307535103123043101923600478201699539739019295036532935488918960193601362847385200680501943128217972442696771019508419324820453485360195914590952459138908201968027865081144569042019774720673093413488700198745933300958911835201997967047331022059638020089692070318322225540202043648742756967514602032336332976882115515,
   1910080118786076650707019073793202830633981220190490317701816205972901902680695326186320038019007410576005420800900189911343112651259364401897826768731338302442018969096026071130066390189638983276411139584501896294511662297622637018966496266463586319020189747988187369861031801898808481474592887849019006569157184418170310190304475197924583114701905989432296653104711,
   1963208326933992298631019601524990904580697190195699124131483086919101953734707069832579977019503945638952950801030194698401125670910518601943517786375285248798019400121573410715385720193648490290663480804201932955278464780611851019294439678288464522380192597302055721613257901922565774693714089277019192467649311901633040191604161634555223656201912976923990329159614,
   1994568764775288192060019935520738946843754200199242633645719855345101991186147273690504060019898264573127460573170198834265552891421185801986730653471676568577019849869719789284840590198310882918895119865701981094229040534583777019789420493731607815900197665212868902023935501974225350597078099151019716637249273337627090196897046448161661740901966150056376423393236,
   2000759818150024566384020007115490495827632990200063977680264883319302000540749786058546101020004104135759693700180200024441499911996067002000038110255072794834019997865774403018377820199948463377623751567801999126857807949902123019987076167981114263850199822109949241567876501997661354378033821225019970223334963714117060199629794180586304528001995482092020433649101,
   2000319165911263416789020003561968476421750880200039540464231087214502000436510445572054799020004791319629864016150200052276863567869985102000566786092172588164020006104000084718526530200065265954113807732002000692430526560418257020007283786679924990000200075895295972195751202000782369624384306304020007965968643537135100200079934075074291873702000788032593221799666,
   2000028263349212239185020000341047425294939770200004094885242729197602000048924931759718287020000581704069341877020200006882961937145677702000081052084575982881020000949902004477801020200011079633512324609402000128619224597627759020001485996118561183930200017086506241501676702000195523896224694539020002226581829667120300200025231575701512768102000284501219820041283,
   2000000646469817379827020000008607825810907560200000113693230768633202000001490249812275663020000019392222553657000200000250598938646893202000003216883497598172020000041030091400515970200000520085631173358202000006552938072037552020000082084403781813280200001022386836290237702000012663669303525569020000156008081962469880200001911726719301731502000023304435245358595,
   1999999999919515484434020000000006675162528690200000000194997636505002000000004026587467146020000000072584657268010200000001214116288894502000000019346567916520020000000297755869598300200000004462375908719202000000065462240407027020000000943368601809080200000013388820673947402000000187495922897942020000002594505613308270200000035515644789816602000000481368999822354,
   1999999999969482337862019999999999570388610070199999999994020450647101999999999917757454105019999999998882982245520199999999985031820341601999999999802344197435019999999997432009741700199999999967245091081301999999999591092557752019999999995026294372880199999999941465827156501999999999341173777827019999999993058470604870199999999934660847070301999999999521955661588,
   1999999999999967758129019999999999999466990520199999999999991277019001999999999999858665569019999999999997732659400199999999999963983746201999999999999433480777019999999999991175705150199999999999863886132801999999999997920870872019999999999968550924580199999999999528955713801999999999993014283831019999999999897432686200199999999998509293233001999999999978557458548,
   1999999999999999997655019999999999999999953480199999999999999999089201999999999999999982392019999999999999999663820199999999999999993659301999999999999999881833019999999999999997823540199999999999999960373301999999999999999286663019999999999999987301600199999999999999776423901999999999999996106020019999999999999932900560199999999999998855906001999999999999980694625,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999986019999999999999999999710199999999999999999993801999999999999999999868019999999999999999997230199999999999999999942701999999999999999998833,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2256290993028974453965022678578196891058566650227889601383754048662602289355878484616421604022991899688068775999860230835337700691723969402316804003304178233292023245028111278392460720233141406469032095031002337505547241575955171023427487584392347647840234711908941681894873302350595974290454851554023531630170125918818990235480809265783598973402355523422409771142760,
   2043801700440574167528020564340564522539439770206938602910818005074702082613675822496199606020960706018694693994150210970818016772221042802123475789354336817819021373210687118070781190215119018836765977174602165028133054977967506021787789976031670165660219238629222312952257702205793255560466734624022189431734151848928020223177970096731246374902244247186305350991693,
   1909253574714496064933019133154955177284634810191797136982905726929001923228501138946170006019290912244715293218010193556077824179296354601942635193936529791054019503092048806064096230195857417521882115148401967418050100871662708019768253279038793153000198677705516480876532701997250844725339265395020082209174157253518820201965816742342269804002031530251308289464419,
   1910267455391527743942019075527034480322922610190506068375630673403701902820384341102462678019008609817081057767120189921165026829850513901897901363492582750211018969586881455396671150189641157304950828717201896287133921103897598018966114359007568527740189740927546087273989701898703963428955199531019005171108977947307850190286841981505873526201905775480048920615379,
   1963408079486555595484019603596047403828731830195720507634737126559701953954547746318695395019506195848546526572820194721328469122718778901943750282030347575480019402467433825452551510193672034769289200114501933190253252969992963019296770504370991707510192620269999603420100601922790456770932604735019194647788257121337340191625122213561947149001913176321112510765107,
   1994632804831463091569019936231842991434317850199250488827688494774301991272490661086860764019899209161652022114750198844552193963380886201986842182016182181298019851073738856457770270198323826644704778404901981232808502244607477019790898169114506538820197680906347453679292501974391359560805206523019718386374772103680610196915402754248838202401966341929823069591439,
   2000762286614765495326020007154584348807823530200064536642233540520302000548279191574119653020004201624224833402830200025668265259469700702000053215117355481449019998048559710071451830199950643919230883656801999152558444355958283019987375941161402061820199825574572545322938601997701069808538253431019970675233619420061030199634901283682274895201995539448616145733706,
   2000316779684817217308020003536578507026471970200039272813439838992902000433718075593188094020004762527284779801930200051983989480560384702000563854620342986149020006075230895904271200200064990608163103968702000689882178406240885020007261309451126860180200075711633026277617902000781070559691135196020007959788238438424870200079956508046027261402000789279314648144251,
   2000027906576468428205020000336855003474773030200004045883734748772502000048355261237721377020000575116877238262320200006807204569064145002000080185570537267879020000940045513666768870200010968146236843775202000127365408604779639020001471978177778446780200016930731261141657402000193803703400593381020002207710472238311060200025025972940237953202000282277534127969681,
   2000000634057717656181020000008447244244983200200000111630696577032902000001463942263849402020000019058921162970110200000246403643528333402000003164410386175745020000040377816211301540200000512026148375861402000006453941338049747020000080875420391775830200001007706101692891002000012486397498228487020000153879320822488610200001886303224470480902000023002450449635374,
   1999999999883787466565020000000006034123841510200000000184312297087302000000003856836685162020000000069979695244930200000001175191510898402000000018777297810418020000000289578700774460200000004346719314627702000000063848515430031020000000921125344885820200000013085598425992002000000183404213822360020000002539810987789600200000034790972952449002000000471847326991188,
   1999999999970181968942019999999999579926451130199999999994148686149001999999999919455799531019999999998905103423970199999999985314568687201999999999805879688282019999999997475059118460199999999967751921342401999999999596793946389019999999995086239052280199999999942027038158401999999999345211924435019999999993063484298140199999999934048503267101999999999504509998807,
   1999999999999968831995019999999999999484394570199999999999991556188001999999999999863097832019999999999997802313080199999999999965067258901999999999999450164702019999999999991429995770199999999999867722438801999999999997978152763019999999999969397369140199999999999541332136501999999999993193313322019999999999899994092470199999999998545527243401999999999979064049644,
   1999999999999999997761019999999999999999955540199999999999999999128701999999999999999983143019999999999999999677880199999999999999993919701999999999999999886595019999999999999997909630199999999999999961911501999999999999999313839019999999999999987776330199999999999999784625601999999999999996246173019999999999999935269780199999999999998895530801999999999999981350370,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999987019999999999999999999720199999999999999999994101999999999999999999874019999999999999999997360199999999999999999945401999999999999999998887,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2255502330483874027700022671025826783699105940227817758836376291705202288677510836364273029022985547461239475259990230776420869926202334102316263603456549263740023240136820155571985010233097848152397422225402337125544249913636074023424261163901343563960234685532466604180688102350392329437033679245023530204532282094239460235472728374554209366802355504750634940456294,
   2042971934688453562138020555814844141519239240206851348808271040630302081724173926162746420020951673040670393598190210879439303588571329302122554944669103570238021363967059600166451680215026593629217878580402164107690351547098253021778661128943706120660219148474344152682885702204906828878488778871022180756418639170925070223093480288971014313802243428603791742605562,
   1909003665878910459702019130263195094100210280191764233765576420153801922859216738964880025019286814938570877994030193511061750206006947501942144836011732687757019497791050271136609430195800501509415995712701966810740407499385916019761810095410300395330198609709884879707721101996536849050232516421020074747053381946072080201888178116775025920202030725945699843530703,
   1910455654525196990840019077270763973353275800190521930918127065924801902961321786527114009019009822839836122295460189931137642495132475101897977592310055887379018970095320365988809630189643519228210332936501896281751052678047033018965753503145587639890189734087789015661020701898601750352031603837019003796986849881979950190269455850777133832201905564066651215303992,
   1963607322064931233330019605662384935603561190195741848415408317177601954174012594148265552019508442881918381918130194744230554920402196401943982596967118753987019404812272909982043610193695577551150515810601933425302609035922440019299103052446935100680192643265502255533001301923015523177205126620019196832906754744036000191646144386079330158701913376455911076218089,
   1994696387140252632995019936938116010926032330199258293284919268994901991358304214149906052019900148245172672498450198854781948036514453901986953126002633438951019852271786189641016340198336709738275813403501981370776351086036311019792369717913944003880197696538917773977669201974556768001779183642019720129633903594119800196933702349833517761701966533261632911599255,
   2000764667032508255381020007192645372658944080200065083617515519764002000555670798530465965020004297542077303756610200026877268580223420702000068120558280655040019998229121122115202880199952799818075319368801999177987665144591542019987672742246630583610199829006831757236148301997740434722262365069019971123356081989057970199639967916143746689901995596373699917040143,
   2000314404046253309320020003511286291185642090200039006019604423579202000430932614197042855020004733782207276661060200051691310906264840402000560921670573150510020006046405246558915720200064714199820459284102000687317343867811962020007238599149065099100200075524854236517274502000779731387102131998020007953105644099117030200079972786190027746802000790451891430214515,
   2000027553688188643749020000332706744220906530200003997381070575659102000047791188117882964020000568592062254850100200006732137381752150902000079326636200995660020000930271609582327290200010857551256077914002000126121146014339255020001458061509709770560200016776018068201657902000192094504955823258020002188951330865456340200024821496166380825002000280064913357280927,
   2000000621860142345787020000008289360199957190200000109601848614945502000001438052559304687020000018730768669241460200000242271387250205102000003112704182481141020000039734812695819360200000504078065565058602000006356274901514232020000079682226433915780200000993211639564013502000012311309921141333020000151776016810074560200001861174625825810102000022703860766930126,
   1999999999849552181251020000000005415929379090200000000173967325279502000000003692048420347020000000067445780250360200000001137268022050202000000018221944653694020000000281592566510740200000004233655364070202000000062269609751862020000000899345167271940200000012788478655999002000000179392228478660020000002486149316842180200000034079579393998002000000462495049751680,
   1999999999970866972890019999999999589273197810199999999994274472835101999999999921123460492019999999998926850387290199999999985592907099701999999999809365564823019999999997517587453530199999999968253892153801999999999602460818225019999999995146153115310199999999942593816906001999999999349405892695019999999993071669466540199999999933492851590101999999999488006542367,
   1999999999999969871460019999999999999501252730199999999999991826786301999999999999867396956019999999999997869920450199999999999966119654401999999999999466380501019999999999991677319830199999999999871456200901999999999998033942016019999999999970222333050199999999999553403032801999999999993368049635019999999999902495931720199999999998580945745801999999999979559634152,
   1999999999999999997862019999999999999999957510199999999999999999166601999999999999999983862019999999999999999691370199999999999999994169601999999999999999891171019999999999999997992410199999999999999963391901999999999999999340012019999999999999988233900199999999999999792536301999999999999996381453019999999999999937558270199999999999998933832701999999999999981984666,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999401999999999999999999988019999999999999999999740199999999999999999994401999999999999999999880019999999999999999997490199999999999999999948001999999999999999998938,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2254711563006921990943022663450105246373573070227745660614075719513402287996374760224907752022979165545326296068900230717188341037569689102315719872102307362865023235210614807165666470233053926260510711568302336741777645872165943023420996001242390900300234658759303040804467502350184643538624460683023528737932047574975850235464234270750334174402355481930377222236940,
   2042143785811209008462020547303464883463585870206764218655496561899702080835705945241209266020942648246016257330290210788119971999356815702121634461464872838810021354724657376382957530214934156243593120098402163186877509374287321021769526069960031938570219058232111677751202402204019276412987565405022172067338341386862380223008828062264680883602242608153796958745554,
   1908756349375179949826019127397817149244294780191731597706750162862901922492624136632542623019282744615192300177480193466314728792462022901941657146219903770321019492516359501787963010195743843319774762011801966205941071829622151019755391183135803108840198541947116771249754201995825068409610516977020067305798782514811270201810733868503000211502029923427084954336296,
   1910644707780731168972019079024305873642838200190537904466423983227701903103499003491786619019011049557956440960950189941260105258222481401898055446789231904129018970621260983760579970189646068255678632308101896278355493362217454018965413627301540633190189727468247400938312101898501836089270319883019002446735197439252460190252316315049620748901905355187906464784213,
   1963806052360930134327019607723976081037931690195763146154885518804401954393097975639466551019510686698136811156420194767106928171230806501944214726184493433425019407156036207389877120193719118048393626967501933660420237579634744019301437255596638223660192666287857287120053501923240966505616728103019199022927637429580770191667227353185661071801913577320165663932603,
   1994759513426839520951019937639574569704397840199266047173924457120401991443589383004290947019901081836794452700460198864954929662269060601987063486385654367079019853463869164194931440198349532249028940622701981508132811922582665019793835139430076102560197712110540909668860801974721575187327340267019721867015687921570050196951945086540284729401966724049918015609059,
   2000766960371326253442020007229684143199139810200065618720872233524402000562925844060940275020004391902567051839400200028068650869351658202000082828068508032207019998407474296078406210199954931237511835816101999203147162976268904019987966588651008546470199832406904696269144001997779450920522742941019971567720443030408610199644994257981953945401995652869044360965751,
   2000312039037197112614020003486092486315476500200038740092109014132602000428154187574345678020004705086027613061030200051398848299856759102000557987493780329157020006017526159053231830200064436764941202032802000684736442787055109020007215660633758797880200075335015287642065402000778352738717316105020007945927974356468910200079982988928102432502000791551203582599935,
   2000027204650414321305020000328602280135328610200003949373316327243402000047232670756563617020000562129189159163300200006657755892533310102000078475236184368571020000920579842232496240200010747844223706306102000124886396284220857020001444245754512523570200016622363710575224602000190396280021328282020002170304308218132100200024618145798967108002000277863378715824441,
   2000000609873787241686020000008134133368823980200000107606198635618902000001412574825423296020000018407694908635520200000238201337352454402000003061755077426918020000039100966065051860200000496240048733277402000006259923367796100020000078504645513425350200000978901443385763202000012138383917639210020000149697916108877810200001836338102421894002000022408635107987741,
   1999999999816766252225020000000004819960243100200000000163954031209202000000003532102382615020000000064981268381320200000001100323618526702000000017680211783028020000000273793543140110200000004123132656738502000000060724856112530020000000878019481662190200000012497351766519302000000175458579304806020000002433503169538140200000033381246796201902000000453309478694599,
   1999999999971537617074019999999999598432117920199999999994397849277601999999999922760871358019999999998948227697030199999999985866878040801999999999812802126252019999999997559594942320199999999968750953328001999999999608091783850019999999995206008396820199999999943165661276201999999999353747357179019999999993082894525670199999999932991883471601999999999472415449425,
   1999999999999970877579019999999999999517581370199999999999992089064901999999999999871566749019999999999997935538650199999999999967141780201999999999999482140596019999999999991917857240199999999999875089993801999999999998088275014019999999999971026323770199999999999565175383701999999999993538587405019999999999904939466640199999999998615565295101999999999980044424880,
   1999999999999999997958019999999999999999959390199999999999999999202901999999999999999984551019999999999999999704320199999999999999994409601999999999999999895567019999999999999998072010199999999999999964816601999999999999999365219019999999999999988674880199999999999999800166201999999999999996512024019999999999999939768690199999999999998970854001999999999999982598188,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999988019999999999999999999750199999999999999999994601999999999999999999886019999999999999999997610199999999999999999950401999999999999999998987,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2253918706218247775598022655851183225055069760227673308164778709927702287312484033469567187022972754070252996112960230657641326918074695202315172820433268906629023230249597098060484880233009641705257894120502336354255424746711611023417692164641142840650234631590011771043794202349972920953630796718023527230400243097311360235455327133039296877902355454962116827070010,
   2041317265551668205659020538806552370015007380206677213785072945799702079948285907406910866020933631781354085173490210696861544408384897102120714355450077991461021345483641557063999790214841708322694882229902162265711184631838587021760384967008526579000218967904208470263647802203130614947808243095022163364659619295900430222924015055852461981902241785852374350638940,
   1908511621716810100085019124558794571389778060191699228624210975079901922128722405758330567019278701274636863847110193421836856755087993401941172126516355027721019487268006108578707540195687443350858791049201965603657096396169198019748996602463753306260198474417916056361982201995115510841492230362020059885500507457003920201733484993776947033702029122706337709311460,
   1910834606762698529062019080787574820770325770190553988158039935738601903246907333270395903019012289885091043084020189951531559956163556701898134918523672918062018971164621327932811510189648803594798452412601896276939654722094386018965094659608616626530189721068249157971870201898404214448659397461019001120298002993771520190235422879099852384101905148839568581867321,
   1964004268094829114090019609780793714008532560195784400537545598144301954611800283376232826019512927256574266052530194789957137014070245801944446664711320456810019409498669553965368520193742655676005381653601933895599870409578556019303773047157640591570192689336360701690569701923466779371133661343019201217773933220283920191688370317651509441801913778905669958250764,
   1994822185420216915411019938336235284874811540199273750651897645985601991528347626197826287019902009949723305100910198875071254572136227301987173264133408089627019854649995308378314180198362294228088401712501981644878128374862163019795294433167413648190197727621180112610471101974885780408360238641019723598509395312270230196970130818625196605601966914292817920721500,
   2000769167593367614399020007265711176302888900200066142066465269426402000570045559369302437020004484718886211073430200029242552567255253302000097339133477096097019998583634840931159640199957038340468283906601999228038626874676159019988257497759786126480199835774968976874745701997818120203551599694019972008344794003626970199649980489324168412201995708936424528363094,
   2000309684697801053870020003460997732545914580200038475040137510966602000425382919622106892020004676440350052454030200051106621824463610902000555052337637358456020005988596619991821930200064158338989683432002000682139890766876177020007192498719637376410200075142171378006237002000776935241489741200020007938262289028451230200079987195119905811002000792578125321397266,
   2000026859429376387297020000324541245628838360200003901856554666237602000046679667652103193020000555727823810345340200006584055625296516102000077631325114661363020000910969761035663130200010639020779126830402000123661118629556396020001430530548743310000200016469765186578831402000188709007077289295020002151769298708600760200024415922154913925702000275672950174523531,
   2000000598095392450207020000007981523966363970200000105643264488022802000001387503259633268020000018089630529439290200000234192670633438002000003011553366571106020000038476162702249420200000488510776882556702000006164871485216368020000077342502789748990200000964773523344510202000011967597010349550020000147644766756596920200001811790852387728902000022116742575981818,
   1999999999785387345529020000000004245611712250200000000154263915501702000000003376880812830020000000062584549006000200000001064336529507602000000017151808116664020000000266177778285980200000004015100694847702000000059213598580060020000000857139841749460200000012212109900769502000000171601900055584020000002381855373938860200000032695760962751402000000444287961750799,
   1999999999972194165037019999999999607406439070199999999994518853674201999999999924368463867019999999998969239913210199999999986136524420501999999999816189684125019999999997601082030460199999999969243059131601999999999613685527582019999999995265777894620199999999943742086857101999999999358228254896019999999993097031693840199999999932543644412701999999999457707633367,
   1999999999999971851378019999999999999533396400199999999999992343268201999999999999875610920019999999999997999223310199999999999968134461901999999999999497457098019999999999992151783590199999999999878626332201999999999998141187324019999999999971809837830199999999999576656026401999999999993705019412019999999999907325936490199999999998649402159401999999999980518631245,
   1999999999999999998051019999999999999999961200199999999999999999237601999999999999999985212019999999999999999716730199999999999999994640001999999999999999899792019999999999999998148560199999999999999966187501999999999999999389493019999999999999989099880199999999999999807524801999999999999996638044019999999999999941903590199999999999999006636001999999999999983191586,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999989019999999999999999999760199999999999999999994901999999999999999999891019999999999999999997720199999999999999999952701999999999999999999034,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2253123775769758217982022648229212044321443960227600702940787279172002286625852482792955118022966313166491548206820230597781046451178369102314622459705909239435023225253869583424325070232964995405823717667702335962985658343195274023414349723118957700300234604025161788716112002349757166124673130035023525681968547096431930235446007148767753523002355423846421245292540,
   2040492385596208453890020530324231693242535730206590335524673343380702079061927795578319868020924623792904716108930210605665539709660665702119794642303358887005021336244173010392481910214749251507486181189802161344208021103831867021751237987954912204340218877492318119787259202202240861273235998019022154648548962068534660222839042910896759962702240961715602819503498,
   1908269479365075302138019121746100034959960430191667126329910173004801921767510559243650553019274684916330477672440193377628224410603832701940689778789940806479019482046019027056234890195631301993757343081601965003893415459370483019742626412962825265470198407122979914184873401994408184317908290646020052486248062355357860201656432482634570827402028323794272682823579,
   1911025343086804475033019082560485532280403250190570181130917740286901903391538117635134682019013543734854821741380189961951150679373789201898215999095309894545018971725319258945767560189651724450995008934501896277495923834271140018964796527912146676740189714887118898601471301898308879200999846923018999817618836714299130190218775043194791708601904945017342702281185,
   1964201967015310213314019611832811000658126610195805611250750056881101954830115940189711849019515164516907332072640194812780732620849608601944678407606435343560019411840119079710070040193766189851820252520201934130835266630320977019306110360725759354250192712410310909830542401923692954410749646927019203417368867188711550191709572483957989362001913981204231889105688,
   1994884404853094053725019939028114825262383090199281403876703229065701991612580410592231840019902932597264947107020198885131039666144322901987282460227480356047019855830172302180918770198374995728270381178801981781012562706739579019796747598833720681840197743070800829234087301975049382979272557039019725324104545190527090196988259402967524221101967103988499566655046,
   2000771289654861921979020007300736927927596830200066653767856198443402000577031169722740265020004576004168976293850200030399113557797902202000111655233382333386019998757618317370623720199959121289441751728601999252663742181200994019988545486928726922770199839111202002982525601997856444370429323386019972445247225472163700199654926790405541868201995764577617819344574,
   2000307341066760922792020003436002652896934570200038210872675423438402000422618931963506036020004647846753071240460200050814651353618445702000552116446594667875020005959619580435390600200063878957041492095502000679528099192886123020007169118175749835300200074946377221562961202000775479517243574518020007930115594073524890200079985483064277337602000793533525074529899,
   2000026517991495619228020000320523276928775290200003854826884927165602000046132137446661783020000549387533184213390200006511032110822022902000076794857633329898020000901440914871067610200010531076548063713502000122445272029886358020001416915525441780130200016318219445915662002000187032663964072001020002133346188614769280200024214825450395968602000273493646482398931,
   2000000586521741898679020000007831492723617070200000103712570055474402000001362832129335122020000017776506984757560200000230244573071810802000002962089449294754020000037860290154423730200000480888941938508302000006071104144202231020000076195624968479760200000950825906257103302000011798926898527715020000145616318640329270200001787530092901906002000021828152466535200,
   1999999999755374147891020000000003692292959970200000000144888665632502000000003226268436153020000000060254044172960200000001029285409765202000000016636448062313020000000258741489728190200000003909509869297502000000057735192383093020000000836697940217870200000011932646918786302000000167820845521773020000002331189013817630200000032022910781394402000000435427883757184,
   1999999999972836876514019999999999616199348590199999999994637523843601999999999925946667009019999999998989891592150199999999986401889557601999999999819528561712019999999997642049403500199999999969730168128901999999999619240805156019999999995325435736080199999999944322626473401999999999362840778686019999999993113956901530199999999932146232758001999999999443854747426,
   1999999999999972793851019999999999999548713270199999999999992589633501999999999999879533075019999999999998061028620199999999999969098504101999999999999512341818019999999999992379270230199999999999882067672301999999999998192713714019999999999972573361060199999999999587851656801999999999993867436609019999999999909656557520199999999998682472323801999999999980982459305,
   1999999999999999998139019999999999999999962920199999999999999999270901999999999999999985846019999999999999999728640199999999999999994861201999999999999999903850019999999999999998222150199999999999999967506701999999999999999412868019999999999999989509440199999999999999814621301999999999999996759665019999999999999943965450199999999999999041218401999999999999983765496,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999770199999999999999999995201999999999999999999897019999999999999999997830199999999999999999955001999999999999999999078,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2252326787344726409561022640584343403353455330227527846398740442333002285936493983943366444022959842965058633097030230537608724478647195202314068801241057607072023220223535505917171400232919988288666677432302335567976494757591360023410968746491007680580234576065330286560450502349537383578466631116023524092669494834790850235436274513956534395702355388583945231363192,
   2039669157574538903825020521856627413182603830206503585197038405777602078176645547619031183020915624426484812743760210514533473253077410002118875337673199366050021327006412358594396470214656787437050443833002160422384649779828025021742085300598597869940218786998124181132982402201350032185570221589022145919172982980822310222753913270439725925302240135759586397319597,
   1908029918729241305207019118959705662170376320191635290629984748210801921408987549243628938019270695539069028998490193333688915587193319301940210104863142416643019476850426518317299580195575419632751248320501964406654895002783100019736280673521574350710198340062998795614393801993703096744804495816020045108130308601759370201579577318884689210502027526701644747686061,
   1911216908380106211406019084342952805979239490190586482523448830682901903537382699111604273019014811020831188514940189972518020799045636501898298680074723202017018972303272481309614870189654830027704744679801896280016663573694088018964519159772455896400189708924177959703577601898215824080179316817018998538640859207298740190202372303117116026201904743716885423400518,
   1964399146899399214713019613880001398908715010195826777984841562653501955048041399138675082019517398439116693571540194835577269197913128601944909949958691564513019414180331208834271750193789719996527185562601934366120212730169732019308449130156158098970192735509008741810754801923919484283630912737019205621635863073326820191730833058314906167601914184207673830578577,
   1994946173461802269106019939715229910415320470199289007006865936451501991696289211254142653019903849792823746749050198895134403001364172801987391075662763127566019857004407976155784580198387636804071413378201981916536395711489463019798194636338910039610197758459370689975001001975212382237843496957019727043790905257686120197006330699061427933701967293135157220726927,
   2000773327506127213836020007334771794143067180200067153938006415128902000583883894445244678020004665771491482631380200031538473166503467702000125777843148904143019998929440237511297150199961180246494774936601999277024190509897914019988830573483584805620199842415780962033310601997894425219017511188019972878445826361854440199659833341560993843201995819794403895515880,
   2000305008181332140862020003411107853454041860200037947598511744261202000419862343967710683020004619306789566180800200050522956473407290502000549180061902259892020005930597956122958360200063598653785670133802000676901475255163371020007145523725974663060200074747687049845718902000773986182692299597020007921494841751966210200079977930500599742602000794418265492287891,
   2000026180303382980987020000316548012086449750200003808280423239313202000045590038928019544020000543107885397840530200006438680887102204402000075965788400060471020000891992852128631690200010424007143168150802000121238815236273891020001403400314213625070200016167723390630831602000185367227893086380020002115034856202240850200024014855802202544202000271325485181502159,
   2000000575149662847111020000007684000882396800200000101813645194669902000001338555771232017020000017468256525244240200000226356239748725202000002913353827981869020000037253237123855180200000473373248664186202000005978606376435719020000075063840293219660200000937056635496531902000011632351457423702020000143612323491799370200001763553060165788102000021542834267720331,
   1999999999726686345494020000000003159426776930200000000135820152339702000000003080152416133020000000057988208029410200000000995149332362702000000016133851426368020000000251480964284340200000003806311446010402000000056289003745555020000000816685606759530200000011658858373845002000000164114091252288020000002281487425414950200000031362488186394702000000426726666026442,
   1999999999973466007463019999999999624813993620199999999994753897222201999999999927495906926019999999999010187284260199999999986663017141501999999999822819093358019999999997682497976930199999999970212243029501999999999624756441461019999999995384957145440199999999944906829723901999999999367577370765019999999993133549702640199999999931797798493901999999999430829168620,
   1999999999999973705964019999999999999563546980199999999999992828391601999999999999883336721019999999999998121007320199999999999970034690601999999999999526806273019999999999992600484380199999999999885416412901999999999998242888172019999999999973317368740199999999999598768831801999999999994025928156019999999999911932523240199999999998714791493601999999999981436111791,
   1999999999999999998223019999999999999999964570199999999999999999302801999999999999999986453019999999999999999740060199999999999999995073501999999999999999907749019999999999999998292910199999999999999968775901999999999999999435377019999999999999989904110199999999999999821464901999999999999996877035019999999999999945956680199999999999999074639901999999999999984320530,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999790199999999999999999995401999999999999999999902019999999999999999997930199999999999999999957101999999999999999999121,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2251527756657379918694022632916729371924743730227454739999575473298102285244422461351631265022953343597512118705210230477125591767494410802313511856423590419643023215158698792884200770232874621287493753033802335169236158153172215023407549305364366121310234547711102640395765502349313577925696782765023522462536477506949020235426129433295247050702355349175430785828905,
   2038847593059484725152020513403863555398326750206416964119949184442202077292453056041379062020906633827503661028850210423466856810244359702117956457177565966013021317770519974153362830214564317748552172237602159500257688449293913021732927072668528576080218696423310132173690602200458144486698832601022137176698415148191460222668627779360798153202239308000453827167536,
   1907792936166788894643019116199583025083498270191603721324775888887101921053152267330141363019266733141019774501500193290019007635853176501939733106492154586243019471681256169589787100195519796645315792312501963811946332731879919019729959442348116493570198273238656416984591701993000255961947382912020037751235462141667700201502920480091599360002026731439148888651192,
   1911409294281226352806019086134891522220527430190602891474497482524101903684432421233194506019016091656574721897580189983231312994494391301898382953021422793044018972898398546452563510189658119526404058020901896284494212901174208018964262482467717787950189703178744431292162601898125042783446308735018997283306824167466800190186214150190571421301904544933805043978471,
   1964595805552403350909019615922338657965789060195847900433140383191301955265573143488889674019519628983487087950690194858346303987256023501945141286886990612221019416519252660241092080193813245533676322187201934601448522667513928019310789289564402811840192758631757460067435801924146361671259980295019207830498544901955670191752151248678786105201914387907832798345531,
   1995007492986201407989019940397597309611914750199296560201560396211301991779475511346376380019904761549901600291020198905081463780428238401987499111447338227583019858172710310251438570198400217511656780095701982051449926597777268019799635545793936241210197773786859498666085701975374777545136740067019728757558490565679970197024344569007570480201967481731012404111343,
   2000775282091577228637020007367826111163826760200067642689277009668602000590604946911334583020004754033871688190190200032660770158793980502000139708432408743026019999099116064579814680199963215373251594041401999301121649702934347019989112774719585646080199845688882819062629201997932064545892487771019973307958683224103140199664700323217144901401995874588564592640190,
   2000302686077345942461020003386313923542927080200037685226240816185702000417113272769627929020004590821987061247580200050231556484612324202000546243421631663984020005901534627694004340200063317463526930669802000674260421970053963020007121720049230380250200074546154613958850302000772455849457040459020007912406930788719620200079964614610175862102000795233203458086421,
   2000025846331839933616020000312615090984277680200003762213302646178502000045053331031335803020000536888449733670970200006366997499657029302000075144072096760136020000882625120758139110200010317808164611834802000120041706778342566020001389984541312759000200016018273876058070302000183712675457557568020002096835171845461080200023816013229085505102000269168482621758570,
   2000000563976025403825020000007539010189845090200000099946025675122302000001314668590663838020000017164812191870370200000222526874770347602000002865337107201801020000036654893459614780200000465962414573972702000005887363354000917020000073946978537405330200000923463770917003302000011467848737640151020000141632534882467340200001739857009375115502000021260757660039702,
   1999999999699284603120020000000002646449298390200000000127050426096802000000002938422309541020000000055785526248460200000000961907781460902000000015643743324392020000000244392556706160200000003705457552448702000000054874409723366020000000797094806114550200000011390641489144302000000160480333279259020000002232734194226330200000030714288121343402000000418181765920551,
   1999999999974081810087019999999999633253481180199999999994868010860801999999999929016606811019999999999030131532100199999999986919951195101999999999826061623871019999999997722428886410199999999970689250539801999999999630231328342019999999995444318411940199999999945494262528301999999999372430716401019999999993155693187590199999999931496542070401999999999418603981980,
   1999999999999974588653019999999999999577912120199999999999993059766801999999999999887025273019999999999998179210740199999999999970943785201999999999999540861692019999999999992815589220199999999999888674896701999999999998291743915019999999999974042325850199999999999609413972401999999999994180581444019999999999914155004770199999999998746375098301999999999981879788143,
   1999999999999999998304019999999999999999966150199999999999999999333301999999999999999987034019999999999999999751020199999999999999995277301999999999999999911495019999999999999998360940199999999999999969997101999999999999999457049019999999999999990284410199999999999999828064201999999999999996990298019999999999999947879610199999999999999106937901999999999999984857286,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999800199999999999999999995601999999999999999999907019999999999999999998030199999999999999999959101999999999999999999162,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2250726699452488396252022625226522386383726450227381385208489065374202284549651887758886038022946815195947525922140230416332884976770514702312951636702122854228023210059464053530863820232828895343234952504402334766772948535709753023404091471136073312510234518963072393056404002349085753860892667199023520791603741320919500235415572120136640864602355305621707134888825,
   2038027703566773198916020504966063608557226070206330473606200206340902076409364167711690683020897652140959985153060210332467198540452623202117038016403547870500021308536655976035924960214471844077197699097202158577843741296759153021723763471819039806300218605769559331698185502199565214983672766175022128421292107258963260222583188084334218011902238478454358143143148,
   1907558527983638708803019113465703147676230100191572418208847642271501920700003544656378319019262797719722747343390193246618571441916466101939258785366973758640019466538534894833682490195464433402123799630001963219772458074783100019723662776969828317530198206650629753958331901992299669742831885680020030415651092239181700201426462937559647954502025938017420017890701,
   1911602492440565490374019087936216646181908970190619407123424951558601903832678628794705268019017385555613809275020189994090169280454942901898468809484128001961018973510614855566580740189661592146638021771901896290920887150954615018964026422996810690030189697650133184656393401898036528971684918863018996051559081035105760190170300071305411158701904348663661804869601,
   1964791940807848208904019617959796817813722230195868978291940724109101955482707686691455397019521856110607248827190194881087397267644845601945372413540310869315019418856830447998177760193836765889685594721101934836814037955883979019313130773327504996130192781777862771555353801924373579277578196753019210043880738603047650191773526264770788614901914592296560646009675,
   1995068365169586648591019941075233840871151770199304063620600727468601991862140802019465326019905667882096811897880198914972342340063824301987606568602361061115019859335087432644023260198412737908848899262701982185753472875466795019801070327509685759520197789053239221896439601975536568285399961091019730465397562585215690197042300877504667087901967669774313817380803,
   2000777154349728902919020007399910155384282880200068120133428671535702000597195534540129449020004840804269260501570200033766142738268158102000153448465477090330019999266661212614254950199965226830894458508401999324957793786517278019989392107900913923880199848930684310833111501997969364146279308878019973733803879503809750199669527915884295623401995928961883833734992,
   2000300374789225468133020003361621435903290310200037423764264190999702000414371833289587872020004562393847913908920200049940470404850732802000543306760697863535020005872432440910524360200063035420187876619702000671605338202007886020007097711779686702870200074341833186577079402000770889124085005205020007902858706537756270200079945612017623769002000795979190099440445,
   2000025516043858721886020000308724155342623140200003716621673221462002000044521972840867842020000530728796663172380200006295977501844296702000074329663431488446020000873337268317768100200010212475200673430502000118853904971238122020001376667829722692100200015869867711757895702000182068982643208368020002078746998147959570200023618297653098057302000267022653975720017,
   2000000552997742045027020000007396482893027630200000098109253119007502000001291165060945241020000016866107808728790200000218755691190694902000002818029992894139020000036065150149101580200000458655169847492602000005797360388529840020000072844870996100720200000910045388778449302000011305396964481851020000139676708218519960200001716439214690066802000020981892516386701,
   1999999999673130543681020000000002152809736250200000000118571713643802000000002800970021915020000000053644515465090200000000929540645230802000000015165854092879020000000237472688591020200000003606901164305202000000053490798043179020000000777917636134350200000011127895134750902000000156918287846049020000002184913151822340200000030078108502320502000000409790676428038,
   1999999999974684532861019999999999641520878200199999999994979901421501999999999930509186817019999999999049728868320199999999987172736039801999999999829256507931019999999997761843478370199999999971161161218401999999999635664422454019999999995503496858660199999999946084506684601999999999377393737731019999999993180273898220199999999931240713246201999999999407152965085,
   1999999999999975442828019999999999999591822850199999999999993283977101999999999999890602049019999999999998235688880199999999999971826531901999999999999554519023019999999999993024743960199999999999891845411601999999999998339313413019999999999974748687270199999999999619793365201999999999994331482125019999999999916325151210199999999998777238294901999999999982313684546,
   1999999999999999998381019999999999999999967660199999999999999999362501999999999999999987592019999999999999999761520199999999999999995472901999999999999999915093019999999999999998426340199999999999999971172001999999999999999477916019999999999999990650840199999999999999834427501999999999999997099592019999999999999949736490199999999999999138148801999999999999985376339,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999810199999999999999999995801999999999999999999911019999999999999999998130199999999999999999961001999999999999999999200,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2249923631504950577962022617513875245627550210227307783494898393806802283852196283843183560022940257892994481064880230355231846624204054502312388153588698807117023204925936576080044340232782811404017664172502334360595241526640250023400595315991180927330234489821841238105207802348853916162297959760023519079906386556045790235404602796490733296602355257923690707556215,
   2037209500554821738439020496543350522027454960206244114963572724795302075527392683557187966020888679511438777699860210241536002956780260202116120030906998103214021299304980225927718040214379368056196035069102157655159398497716751021714594665625717675980218515038554977302454302198671260488280642550022119653121019307718140222497595833786524620402237647137476249864749,
   1907326690434377184606019110758036507920097850191541381071005717413001920349540152122938710019258889272092180752410193203487671436750589901938787143111488227172019461422288935361192210195409330267048915496901962630137932185026258019717390734233067888820198140299589035626114301991601345794591075174020023101464120262794060201350205656318004935902025146447032792467737,
   1911796494520513709925019089746843230131745190190636028610113524936301903982112668105202181019018692631453282403400190005093731034325970401898556241001046949933018974139838662450583280189665247086049091497701896299288978318323862018963810908082176231480189692337655900534116901897950276269690095665018994843339577660234080190154629548943917007701904154901968130734225,
   1964987550527413836790019619992350208702356220195890011260506970854701955699441572360111376019524079781369838253940194903800112355622684701945603325097735277763019421193011881797034670193860280493847195506301935072210627747731338019315473516084951945880192804946632839973256201924601129829127010695019212261706473604705600191794957318094500874501914797365724260314285,
   1995128791758595722993019941748156369966978740199311517424430165520801991944286582303456926019906568803102975400490198924807160139640767001987713448161944408247019860491547618569402940198425198055115705368701982319447370241259723019802498981995864730700197804258483978335401001975697753865963902710019732167298628268661900197060199491840973450401967857263337265336493,
   2000778945213210115479020007431034143416690730200068586381621624535302000603656858789767513020004926095585466734350200034854728545020264802000166999401329451304019999432091046167945200199967214780159977561401999348534292927299728019989668590260204210690199852141361940015851601998006325813986250583019974155999494812051540199674316300148451424301995982916147542603376,
   2000298074350001769752020003337030946861827750200037163220792480794702000411638138252958425020004534023849520835670200049649716970709145302000540370310881194502020005843294206878991370200062752557311220592802000668936618685449907020007073503506976307030200074134775563953821402000769286608068046972020007892856961147917490200079920998792289984502000796657070799153328,
   2000025189406622636980020000304874848726352090200003671501702181630802000043995923591649728020000524628497870029210200006225616455164669802000073522517142331027020000864128842021981360200010108003828318036002000117675367922514542020001363449799237097000200015722501662447297702000180436124838853598020002060770190061687920200023421708900924447702000264888013253226986,
   2000000542211767138311020000007256381733569630200000096302874941415702000001268039722707666020000016572077975875840200000215041910934795802000002771423291556156020000035483899309596070200000451450257243563002000005708582930347092020000071757350477757990200000896799581670481802000011144974537296965020000137744600735746680200001693296969203801102000020706208901987152,
   1999999999648186728115020000000001677970115830200000000110376414576702000000002667689763831020000000051563722720990200000000898028208871102000000014699919202277020000000230717847308140200000003510596092368402000000052137566943124020000000759146325867860200000010870519804805902000000153426691138167020000002138008372700680200000029453750181405902000000401550925744964,
   1999999999975274420561019999999999649619211630199999999995089605175101999999999931974063970019999999999068983813860199999999987421416260701999999999832404109505019999999997800743300810199999999971627949335901999999999641054743173019999999995562470812180199999999946677159436501999999999382459587704019999999993207181744440199999999931028609956801999999999396450572880,
   1999999999999976269372019999999999999605292930199999999999993501234401999999999999894070279019999999999998290490380199999999999972683655401999999999999567788940019999999999993228103960199999999999894930191601999999999998385628395019999999999975436897910199999999999629913165501999999999994478714147019999999999918444089930199999999998807395971501999999999982737993960,
   1999999999999999998455019999999999999999969110199999999999999999390401999999999999999988126019999999999999999771600199999999999999995660601999999999999999918549019999999999999998489200199999999999999972302401999999999999999498006019999999999999991003900199999999999999840563101999999999999997205051019999999999999951529510199999999999999168307701999999999999985878252,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999820199999999999999999996001999999999999999999916019999999999999999998220199999999999999999962901999999999999999999238,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2249118568619380696391022609778941107068224030227233936332402081426602283152069717844953561022933671821813155109180230293823725052693751102311821418658479205468023199758222324911387740232736370425140817235202333950711488134199558023397060912900775138880234460288019003324778802348618069691739633414023517327480366597444380235393221693018698043202355206082385110419051,
   2036392995424527843491020488135846703492581210206157889494808146633702074646552358274545259020879716083108145151910210150674770892337428002115202516212175976549021290075652324480612120214286891316719809220802156732221235815279482021705420821581264814960218424231980063319453302197776297816623628680022110872352218328637090222411852677854029606802236814066008501584451,
   1907097419722483622134019108076553039874046420191510609694316427399901920001760800545443383019255007794417947957030193160626365609629244601938318181283570101391019456332543860475971410195354487597169084966901962043047347946342459019711143370302916075990198074186197738812905601990905291757907983659020015808760818491847500201274149595105641348202024356738501433803877,
   1911991292195661056765019091566686415686173260190652755074990484684501904132725887240099079019020012797577046302540190016241139023360710501898645239100155548347018974785987076351012060189669083540405802265301896309590755347264782018963615864172679688940189687240621097320096501897866278266443403194018993658589862973328600190139202061206002465101903963644188872714154,
   1965182632600870058383019622019973450624834670195910999041069835314801955915771374247517184019526299956971368031760194926484015606399572901945834016768477811913019423527744567400011680193883788778333919726901935307632188916928765019317817452739724174000192828137378297861559101924829006075187990017019214483899984421457830191816443621953614261601915003107205755232623,
   1995188774503116545038019942416381809446253290199318921774110719320901992025914358999986319019907464326707858199520198934586039749734057901987819751173042296447019861642099289155300180198437598011559022119401982452531972464172984019803921509959884164430197819402570028022544301975858333717141018659019733863252439107697360197078040281885712171101968044196385581133554,
   2000780655608767677040020007461208232131908540200069041544415593021002000609990115152167537020005009920663067642580200035926664653999136102000180362693578982210019999595420880017750020199969179381335517592401999371852813389266399019989942238998037525150199855321091969420733801998042951341339784680019974574563604203527010199679065656663393343601996036453143557801603,
   2000295784791329727378020003312542996504377350200036903603847201450702000408912298209690815020004505713444523023790200049359314639873552402000537434300849214715020005814122702272205200200062468908062005760802000666254654046683309020007049099776407177200200073925034067938082302000767648897861340255020007882408433730221930200079890850449680552802000797267685206717209,
   2000024866387506255613020000301066816551100910200003626849573995096502000043475142671131602020000518587126272881210200006155909929561551202000072722588001215389020000854999388788777400200010004389613769664502000116506053538944811020001350330066539572080200015576172448920962102000178814076846906429020002042904595005455280200023226246705200532202000262764573315980123,
   2000000531615096470084020000007118669942332230200000094526444291012002000001245287183245322020000016282658062210280200000211384764722179502000002725507909432878020000034911034179830500200000444346432014189602000005621016567613430020000070684251295948200200000883724458435813802000010986560028810144020000135835971494302670200001670427584909508402000020433677074321819,
   1999999999624416635651020000000001221405017240200000000102457097994602000000002538478007878020000000049541724917850200000000867351147730302000000014245679171236020000000224124584939560200000003416496969559002000000050814125015541020000000740773233670520200000010618417594987902000000150004299017072020000002092004171170170200000028841016910537202000000393460076859644,
   1999999999975851714290019999999999657551468540199999999995197157999101999999999933411652084019999999999087900876120199999999987666036674001999999999835504801302019999999997839130094410199999999972089592738101999999999646401370551019999999995621219572910199999999947271833050701999999999387621644164019999999993236309922570199999999930858577204901999999999386471922794,
   1999999999999977069141019999999999999618335710199999999999993711744801999999999999897433104019999999999998343662610199999999999973515861901999999999999580681848019999999999993425820780199999999999897931418001999999999998430719871019999999999976107392990199999999999639779399701999999999994622359772019999999999920512926890199999999998836862750901999999999983152906159,
   1999999999999999998525019999999999999999970490199999999999999999417201999999999999999988638019999999999999999781260199999999999999995840801999999999999999921868019999999999999998549640199999999999999973389701999999999999999517348019999999999999991344050199999999999999846478801999999999999997306804019999999999999953260770199999999999999197448701999999999999986363566,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996201999999999999999999920019999999999999999998300199999999999999999964601999999999999999999273,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2248311526629694315443022602021873482591059430227159845198741068650902282449286305191325727022927057116090689810020230232109774396653026502311251443549428688325023194556427937682889640232689573369048851845302333537130214522536047023393488335619978484400234430362223633987436402348378219394494378228023515534362486947042210235381429049026515285502355150098881100000124,
   2035578199519060992339020479743674016584984680206071798497581636320502073766856900040110493020870761999716168828350210059884999466652533302114285487811390804944021280848831607570940590214194415487866303713902155809045814197603970021696242107091372107820218333351517338788687702196880343788690505574022102079152874128948500222325960268340273259502235979256178280916924,
   1906870712000558358619019105421222135789750100191480103856125770186101919656664140823660581019251153282367018399360193118034705519777673001937851901375169099173019451269324568131408290195299905742770229267901961458505229979475177019704920740662938499400198008311112582592905601990211515206929512131020008537626808943706980201198295706356511496902023568902279549144710,
   1912186877153006942120019093395661436056391580190669585659051982749001904284509636292459970019021345967450701485530190027531533431803443201898735795299476091435018975448977064799694250189673100703631452843801896321818464418128661018963441217446472144000189682358334159307948401897784528515389279459018992497251089662594790190124017081834896845101903774885741552069782,
   1965377184946011001462019624042641452786738600195931941338822407580901956131693696220512903019528516598912110154380194949138676414628447101946064483791908758238019425860976407074959890193907290178205382120701935543072646139991875019320162518459299994560192851349412258572206301925057200787921580177019216710385712228747790191837984391469482393901915209512902664930254,
   1995248315156195246276019943079927117650402230199326276831312861641601992107025646574624669019908354466792287349090198944309104840701849801987925478695333956632019862786751010253515040198449937840902927891501982585007651270859747019805337912305742713520197834485475761624263201976018307292123691138019735553249990185782020197095823120080438281701968230571788549707197,
   2000782286457275562972020007490442518702918420200069485731769799066702000616196493148132051020005092292286215230970200036982087573407190802000193539790454301533019999756665978876830570199971120794255646071601999394915017491097734019990213071282442556120199858470050416275727601998079242519120040637019974989514277458770990199683776166142794937701996089574661547044725,
   2000293506143503877593020003288158108847219920200036644921262608289602000406194421553795122020004477464061010324300200049069281593254612302000534498956178542659020005784920669551018390200062184505229827552202000663559830825824895020007024505089175520420200073712660547999760302000765976584902170554020007871519810526615150200079855241952909759402000797811867249922887,
   2000024546954075655905020000297299706089262980200003582661490488040902000042959589620779793020000512604256047611070200006086853503715839502000071929830817669390020000845948455286307200200009901628113076788502000115345919533256724020001337308245282604630200015430876748964058702000177202812893796941020002025150052982462360200023031910705825226602000260652345892021062,
   2000000521204766776898020000006983311234129150200000092779519991103702000001222902115865161020000015997784198389690200000207783491990696302000002680274851709806020000034346449111576790200000437342461818617002000005534647025468334020000069625409261063160200000870818144093161202000010830132184447758020000133950581373361410200001647828392665992002000020164267483030191,
   1999999999601784644435020000000000782601321240200000000094806499202802000000002413233446323020000000047577128279250200000000837490520530302000000013802879482098020000000217689517235560200000003324559238136102000000049519891051685020000000722790845335860200000010371492180232802000000146649886756844020000002046885098266390200000028239715305712302000000385515727141064,
   1999999999976416651505019999999999665320596270199999999995302595375201999999999934822361686019999999999106484547260199999999987906642295101999999999838558964224019999999997877005783890199999999972546072712501999999999651703443337019999999995679723386120199999999947868154403701999999999392873504058019999999993267554835400199999999930729005972201999999999377192780128,
   1999999999999977842968019999999999999630964160199999999999993915708501999999999999900693579019999999999998395251670199999999999974323839201999999999999593207892019999999999993618042300199999999999900851220801999999999998474618144019999999999976760598160199999999999649397967001999999999994762499615019999999999922532747030199999999998865652994201999999999983558607765,
   1999999999999999998593019999999999999999971810199999999999999999442801999999999999999989128019999999999999999790530199999999999999996013701999999999999999925056019999999999999998607720199999999999999974435701999999999999999535967019999999999999991671750199999999999999852182101999999999999997404977019999999999999954932330199999999999999225604801999999999999986832809,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996401999999999999999999924019999999999999999998390199999999999999999966301999999999999999999307,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2247502521398693600304022594242826234505544490227085511575759389070102281743860208119327029022920413910037610823320230170091254548208000002310678239962000666960023189320660722434836490232642421205305499542602333119860021778808680023389877658685930540570234400045081175904402502348134370299152740127023513700590404211241210235369225112458384232202355089974356552717547,
   2034765124123656476194020471366953778537924790205985843264475897718902072888319970221797327020861817404587781339150209969168182052200315102113368961164646893050021271624677142568920970214101942196618583862002154885649679376094358021687058689470596414990218242398849265466855102195983415227932954294022093273690255022611560222239920258673463388502235142724231577198670,
   1906646563370552042097019102792012648229344080191449863328078647142701919314248764112135208019247325730984930154150193075712736308590548201937388304812408158885019446232655285607916600195245585047350118915301960876516034651009247019698722900114968051830197942674983523012161101989520023649182421659020001288147062221660830201122644936184939672302022782948759955027485,
   1912383241092168486188019095233683618286115380190686519503886826947101904437455267623513256019022692054524159445290190038964053887970845001898827901107355429089018976128725456448897450189677297767832776365901896335964329235324566018963286893813854335760189677690097364964724701897705020534711779332018991359264016857659940190109074080242909207201903588621996604768472,
   1965571205508588845322019626060329413066577880195952837861916113382301956347205172234362794019530729668995996427950194971763667215067025701946294721437578804742019428192655600017590180193930784131414107733301935778525951976022785019322508648676647259240192874582050328110612401925285706762504601185019218941088306425116010191859578843598560416301915416574728135595683,
   1995307415473944622196019943738809297740816930199333582758305252237101992187621967049506856019909239237329037860690198953976480171279292501988030631801107867841019863925511491272278590198462217607482114533501982716874796230779738019806748190132907062390197849507181689657547701976177674066882028664019737237282519225512040197113547881430344440501968416387902830505567,
   2000783838673743386813020007518747040651090530200069919053042990376602000622277176322789997020005173223180354118570200038021133243139249502000206532134777724767019999915841557111861130199973039178298621851101999417722563564011685019990481104248401750050199861588413046555146901998115201136496754519019975400869578371149260199688448009352385403601996142282492922052019,
   2000291238435474153111020003263876792007532480200036387180687523850502000403484614542745238020004449277102725372560200048779635737108248502000531564499376664634020005755690817185925630200061899381231056025602000660852531498769664020006999723902579228820200073497706383263161502000764270255628835359020007860197725080140850200079814247714166275902000798290445146676998,
   2000024231074088610314020000293573166475696920200003538933670946928602000042449224137638159020000506679462649185220200006018442765335609302000071144200442522754020000836975587978860330200009799714872670983802000114194923430794079020001324383946165737100200015286611198256620202000175602306640303068020002007506396696935410200022838700451262842002000258551341590122460,
   2000000510977855280682020000006850269802483770200000091061666481115302000001200879259240858020000015717393269784520200000204237340820673402000002635715221708363020000033790039561252540200000430437126637444502000005449460165171715020000068580661671989730200000858078779759644002000010675669921655413020000132088193065658840200001625496742161810202000019897950769795797,
   1999999999580256012507020000000000361057959600200000000087417516471502000000002291856949470020000000045668567820890200000000808427762692502000000013371270497590020000000211409322584480200000003234739137072502000000048254293888376020000000705191772249510200000010129648792706502000000143362248783692020000002002635938698800200000027649654811536302000000377715507930986,
   1999999999976969466052019999999999672929502520199999999995405952387901999999999936206599940019999999999124739302580199999999988143278307901999999999841566986850019999999997914372469660199999999972997373859801999999999656960157038019999999995737963413740199999999948465764578101999999999398208977767019999999993300816013930199999999930638332154201999999999368589543735,
   1999999999999978591658019999999999999643190890199999999999994113319901999999999999903854676019999999999998445302430199999999999975108257001999999999999605376959019999999999993804912750199999999999903691679301999999999998517352825019999999999977396929690199999999999658774642401999999999994899212663019999999999924504614500199999999998893780804101999999999983955282282,
   1999999999999999998657019999999999999999973080199999999999999999467401999999999999999989598019999999999999999799410199999999999999996179601999999999999999928118019999999999999998663550199999999999999975441801999999999999999553890019999999999999991987440199999999999999857680601999999999999997499692019999999999999956546160199999999999999252808001999999999999987286492,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999993019999999999999999999840199999999999999999996601999999999999999999927019999999999999999998460199999999999999999967901999999999999999999339,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999]]

theorem exactDA : check gridDA 287133975 0 (602635496879) = true := by
  decide +kernel
#print axioms exactDA

def gridFB : List (List ℕ) :=
  [[
   2495554189604422444013025275241245313215156420255968063536182341644902591926057066037639646026241579606008282245840265626932398542870516602688148726773368206986027196805680350237910560275074530787095903219202781219732377485472551028109772418830168866700283988816216726975099702867820078265755689385028946381903499322867160292020569105950148968102944384163548391400530,
   2069197283327209990196020891070408203560488480211006321018502132425802132050141940885261367021550474912213850180700217903008628123934369202203967810103209640646022298254960096793069820225656283817051716590202284134317880922663574023124891464612525292110234157122560492406463302371319125970108611021024016660847758118289250243254002312284595798302463863583714919658935,
   1890115896182390727825018943235002806376001300189933310062287310401901905179174503239138416019118946390999057134900191951063454901540768801928056305816803284533019375585841765461636660194804196911599275504201959528311518462647662019720365989768803981310198558274411462028669602000179376800151620312020158356411540505986100203255699825692086732702050345035475058998337,
   1900856982891663934218018974122228503988897450189416678705812754502701891154341342101070225018884097384426076615260188596890837771719774401883868738600378487749018821469442247825050950188084192864568355913701879992634919320368253018796383883176527370330187981873050880141438201880573245855842102094018819413803634687155600188396225383752796284901886674465856069274242,
   1961334000284235213242019580497066735155929510195463589679943349749601951100936534509026475019474547205403981731300194370872076458583077001939876027482594505676019359713823280586023050193201120279610397450701928013597751895576580019239983735254594834130191998703022543882458601916002747957806623949019120703626902505653440190821633155850807091801904468687466937038886,
   1994321458822224726399019932678709870753633760199210055302421620688201990813516293790053696019894010579447989639560198785783707813354275401986178954001968142353019843600320691946429990198239730154005911071801980287684871368225324019780288827970642099240197561946053406399783701973058933422368504127019703478512898275243900196748788081975822303701964481885193930933846,
   2000753225461208859722020007006001046286547980200062368252806074318802000518628932809499145020003812836743105925640200020718198451442936601999991556501686926158019997293479066964384850199941521993760307385301999043579021704724045019986085987263615114580199810424918725191734001997524331625636723792019968625180152338947820199611239590502891976601995267518347418563269,
   2000326458860619619962020003639637948982386590200040360258355050351502000445077821245228872020004879858459739084840200053180173332668740902000575863567564109979020006193561252950633980200066129413432419070102000700505297133402178020007356132950287229510200076502101470044216002000786894263273542191020007991462603164259820200079942321517749621202000785091314890150244,
   2000029357741639505125020000353899572248039310200004245012249195007102000050669236224805883020000601862651499480220200007114679743181997902000083701201008811286020000980022181473027570200011420192648445484502000132447997061070614020001528791816071651260200017561996481726259602000200774322704575317020002284185354938044810200025859301301187581102000291293102238810021,
   2000000685026900624796020000009106167192904830200000120087957439559902000001571740112264481020000020423750028412580200000263571816551837502000003379009095504654020000043043799111387910200000544947431845413602000006858088859111661020000085808235648317890200001067572549029277902000013208904554994613020000162550967257276790200001989814486457594502000024231362620275666,
   2000000000036098378689020000000008741651770570200000000229184359903002000000004566839070195020000000080842543113450200000001337124005777402000000021140892871334020000000323473409116190200000004825422998215202000000070519097390257020000001012963898843950200000014336213104289002000000200263456782882020000002764963956889330200000037771535086124502000000510977715924351,
   1999999999967292927775019999999999540594894700199999999993620654776401999999999912473851866019999999998814326663490199999999984156681453501999999999791436994740019999999997299733724390199999999965695962975201999999999573795588030019999999994846565777670199999999939820747511701999999999330079502993019999999993063804127470199999999936858554090101999999999580250543922,
   1999999999999964319086019999999999999411331920199999999999990385466101999999999999844530215019999999999997510825180199999999999960537686401999999999999380491108019999999999990369165010199999999999851735232501999999999997739692127019999999999965877450280199999999999489921037901999999999992450457759019999999999889378021460199999999998395527297501999999999976969451514,
   1999999999999999997308019999999999999999946740199999999999999998959801999999999999999979941019999999999999999617960199999999999999992811801999999999999999866355019999999999999997544180199999999999999955389001999999999999999198744019999999999999985768060199999999999999749969201999999999999995654616019999999999999925280800199999999999998728649201999999999999978591657,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999960199999999999999999999301999999999999999999984019999999999999999999660199999999999999999992701999999999999999999846019999999999999999996790199999999999999999933901999999999999999998657,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2493431794834765691547025253859383803133672590255753299569046671068702589775624849363337983026220117093502296030160265413452761752086066102686032945914522930088027175916347568353536680274869130885831986875102779208990537666266626028090182964111227227570283798974709064777737102865991099497320969082028928877012879141300510291854286677874606807202942818273636038410362,
   2067907469226348029842020877470218525625766340210863386615468222005802130552660699174473235021534833778757863459930217740117156426550250702202276257839528984470022280738096216784494750225475386616337934633102282271258249605437987023105755499633227275580233961099784507126949802369316528244328405402023996257336257434276540243046688855358080644902461762986032781451187,
   1889863034175689415532018940184318851934439890189897347716034184448001904762743634357518592019114192592241181718040191897428931241047178301927457118675294238825019368948329599118046790194731210053717310207401958730955571380707908019711705831650347051940198464710745176511184501999173383523554748765020147587940900958105080203140905177820849961402049126007987659304915,
   1901092919869320367145018976360375800759810120189437627984278966733101891347229713521516312018885836641015698918460188612144482339265294101883997399432126821583018822491920964381433750188091518484933014177501880034289572615934447018796458111259559255840187978928207066355271701880504289477871763382018818302943481430861370188380644420521736587601886471379460355035070,
   1961548171134983402132019582727729660874210490195486735384711755334801951340179627152544795019477010414606565224700194396130478032498918601940133950854064079426019362336103657112829750193227658850195531305101928280881074129653935019242661812526256938630192025387654308634102701916267035686799007664019123303852223248289970190847027550091991844201904714636004294501047,
   1994387805206618831799019933415808274872701590199218203392437860918901990903159428301289212019894992331031006057610198796488748540402725701986295190949196133108019844857293879497570480198253268996043780801601980432946304221775326019781841445838816392260197578478970975941270201973234331037688793956019705332468411389846360196768312683458110431801964686752020767473770,
   2000755958392211916869020007048234839429457600200062964152103861795502000526589504026390790020003915325336951152660200022002629084777893002000007323302700152410019997483832966146710840199943788791497299012101999070260032683036031019986396878813190816420199814015414153503297401997565470118592847815019969093150651171659930199616528066110922938101995326920604481478780,
   2000324039909888566545020003613943461470367710200040089903801757594702000442263150273328529020004850905628455918110200052886491749660571202000572933933173182704020006164931240844674520200065856908127382221702000698002505360922798020007334312047347949840200076327329926844226002000785710894064282415020007986745102770551190200079982858014537764502000786558330452614207,
   2000028989099146230975020000349572287378221120200004194488276715176502000050082491817778289020000595085282195285710200007036819016348210202000082811595164411419020000969914143641222450200011305987798082202902000131165082344951338020001514465306153299580200017402984262430163702000199020574522835096020002264970961287559950200025650248323618076002000289035393698720595,
   2000000671950945968012020000008937245798987430200000117921370915536502000001544143036088546020000020074572051709300200000259182305171366902000003324175166578333020000042363005448049700200000536545568857065002000006755006732099279020000084550799406690680200001052320631151342402000013024939988114021020000160344258230015580200001963488673609874802000023918996582085922,
   1999999999995621297277020000000008028222847800200000000217423842702602000000004381453297532020000000078014238996900200000001295057746715202000000020528035371936020000000314698872466090200000004701670932405202000000068796796259246020000000989278452309380200000014014008200774102000000195924034914330020000002707063250198520200000037005692684761002000000500931337656136,
   1999999999968038083714019999999999550726037720199999999993756471982201999999999914266883578019999999998837597866520199999999984452909698901999999999795122995997019999999997344344824110199999999966217024728401999999999579591434859019999999994906421409850199999999940362061438601999999999333597551399019999999993058475083470199999999936063531253801999999999559791501920,
   1999999999999965502810019999999999999430476760199999999999990691926901999999999999849385828019999999999997586976290199999999999961719859601999999999999398657126019999999999990645479580199999999999855895236301999999999997801678656019999999999966791494350199999999999503257409701999999999992642953731019999999999892125945720199999999998434310110101999999999977510374074,
   1999999999999999997429019999999999999999949080199999999999999999004801999999999999999980793019999999999999999633880199999999999999993105801999999999999999871721019999999999999997640950199999999999999957114301999999999999999229155019999999999999986298120199999999999999759106501999999999999995810419019999999999999927908940199999999999998772511001999999999999979315994,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999985019999999999999999999680199999999999999999993101999999999999999999854019999999999999999996940199999999999999999937001999999999999999998718,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2491310670080623540070025232486114394078713240255538578254452860129902587625165244469807828026198649563221744575600265199873546464219863102683915656606743219035027155006627757522666770274663472446958923325202777195101503615434255028070556281584934157310283608702135555731816302864157211476910833988028911316953356821690020291687391068818722160302941245631564899081111,
   2066622359371629818187020863916591896328492240210720911029836723802002129059678668726228799021519236533582805353780217577651334127311029702200588807316225208746022263260473983556067430225294861759036585960102280411697907879357020023086652050146639753830233765375019744030038302367316615480307972854023975877486443514774320242839577787857146766402459664046743711138752,
   1889613566994710052573018937169179695413726930189861756191742613599701904350167855817646143019109478734763774432490191844206843902755040401926862176358138749237019362354362848647007640194658668450882503484001957938137520071387672019703091769885433544810198371613763302765769001998172098864949581769020136866811041101026410203026584767367586878202047911713190253062780,
   1901329588932397089235018978607279418299726100189458679755388230486601891541297615595934709018887589287209915242440188627548395516731584801884127730397458451169018823532806541985522300188099045473864269866301880078132660808036169018796555981333140870620187976237384073105457501880438048759462051432018817220980528015252980188365369610154774114001886271523264432993539,
   1961761733389650834373019584952608456199376510195509826919826725632901951578924521416827079019479469146802192201190194421349877748505375301940391549222942734165019364955858623041874140193254180164562921220001928548079360487375566019245339990043134060800192052083542162651982201916531545884934493192019125907473526851888020190872468319310083225801904961179218701694938,
   1994453675499651891530019934147869355637724030199226298437630976612401990992246645508371115019895968284595273647760198807133614231636064401986410806496906316703019846107883297746452840198266742607718137003101980577544940124579065019783387368972709789820197594944693353693370801973409058796286915726019707179795716485461610196787772236039205143201964890986326269824130,
   2000758600169943782427020007089401022543535750200063547676228462004902000534407945283095581020004016195082939236830200023268760871218913502000022884708618886607019997671896471806638920199946030205688085205601999096661367395993286019986704706037715867010199817572514350439628601997606246550621521700019969557215543603652900199621774618617913488601995385875032213880795,
   2000321631431951022853020003588344876588500370200039820379535491370702000439455027157002184020004821995384372356410200052592946737101523402000570002095168052057020006136235992644080080200065583235845307911202000695481995839334034020007312243721474177090200076149276776595496302000784485516465062379020007981503763995690080200080016994427782720502000787948435881244584,
   2000028624444380095022020000345290281589645040200004144475096755337702000049501471250468375020000588371611168616210200006959662078070800202000081929706844718914020000959890060427340150200011192688478595600102000129891844899317124020001500241174806175370200017245043005109041102000197277887259099152020002245869124930232860200025442320696995326402000286788694273081564,
   2000000659099699519225020000008771146038903510200000115789972643881602000001516981855558583020000019730758432691360200000254858386707371002000003270138214349488020000041691835029752740200000528259188091484602000006653301972042336020000083309691475496860200001037261110481250802000012843228744606458020000158163779838738630200001937466347208212502000023610120259593209,
   1999999999956773550598020000000007339582771050200000000206030942687802000000004201406570451020000000075262119224080200000001254062061252002000000019930019232547020000000306127580588010200000004580671266197902000000067111385870013020000000966082713341700200000013698245254082802000000191668630233246020000002650249378497520200000036253799642334102000000491062651820248,
   1999999999968767787209019999999999560656041270199999999993889722447901999999999916027913032019999999998860481183700199999999984744603722801999999999798758566284019999999997388435903020199999999966733405924601999999999585357399160019999999994966338240490199999999940910560579001999999999337298039603019999999993056736005900199999999935331563123901999999999540368898531,
   1999999999999966648772019999999999999449023650199999999999990989019701999999999999854096226019999999999997660900250199999999999962868238201999999999999416315836019999999999990914260930199999999999859944600901999999999997862058342019999999999967682467740199999999999516266423301999999999992830861174019999999999894810371080199999999998472225993001999999999978039630921,
   1999999999999999997544019999999999999999951330199999999999999999047901999999999999999981609019999999999999999649160199999999999999993388201999999999999999876877019999999999999997734030199999999999999958774901999999999999999258448019999999999999986809080199999999999999767921101999999999999995960827019999999999999930447880199999999999998814914401999999999999980016738,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999986019999999999999999999690199999999999999999993401999999999999999999861019999999999999999997090199999999999999999939901999999999999999998777,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2489190841937080787619025211121717829298947430255323902543785306684002585474709158172510512026177177337629997962260264986198105224892637702681796893587226663120027134076879663656226380274457559163546896524602775178103173994061506028050892758968271561060283418002450517180322102862318454411136755899028893702132489717010130291519886397232530534302939666278822102128300,
   2065341956257972606524020850409566483726560800210578894779940995144702127571202440595201242021503683257051176753460217415612112719252562802198905469556137431787022245822218951684785560225114710655948754495502278555652531218006208023067581288678557593780233569950149586129223102365319408091553458044023955521518173156099220242632671464204619529502457566790930559583166,
   1889367483808729174192018934189480635770528890189826534484789125301501903941437609231431057019104804728506165066700191791396353985705356301926271471158141581860019355803871905546401980194586571488049592635801957149852087797667873019694523761067078288830198278983131481137723701997175520537378042420020126193010235130946350202912738594078968442902046702152303679360599,
   1901566980725318732412018980862841824919075010189479833006815910904801891736534585644317335018889355215324712972480188643101473562620813101884259720229559625852018824591984442721907590188106772671796444893701880124152494051763362018796677376057968729540187973799409336601576001880374512037759346878018816167799338089690140188350399816029800182301886074886139262113563,
   1961974685261730215786019587171680995559398140195532864019672034131901951817168101901285552019481923366109193885790194446529868388268963801940648818024218694748019367573037537704875020193280683666049560772801928815186541103845587019248018202096905172490192078789979455352590601916796270998423126908019128514410517970685450190897954614449810716601905208308176521795437,
   1994519071569393584802019934874911287177052430199234340612592781557001991080779597868270579019896938455501067743280198817718444464104567001986525801876082289212019847352099358041385010198280151071616412179701980721481364121126540019784926600559207253360197611343223245348139901973583116408775379971019709020488513892352760196807166640340321685901965094586730696480061,
   2000761151786123370093020007129510429722751240200064118942770996105302000542085524829844026020004115459574610319590200024516738616490634902000038242252551957552019997857685715750269400199948246405020435601001999122784778593857646019987009487030257737050199821096404818831666301997646662810107108261019970017393908125166910199626979439215689826901995444383529743303282,
   2000319233472708387706020003562842901933110350200039551695522178489802000436653584760118557020004793129433579107160200052299559604489717702000567068314027044047020006107478636993571560200065308433616142153402000692944201330831506020007289932974235449630200075967999249934132002000783218779420897355020007975745883978776640200080044812173066433102000789262532887836573,
   2000028263742810813577020000341053182030264520200004094968725552896402000048926132450874922020000581721199883253660200006883204425572665502000081055490630554089020000949949483512956910200011080290385060334802000128628244889048987020001486119072684300020200017088169902151183902000195546241939566284020002226879772560624020200025235519137145356202000284553028762213304,
   2000000646469721126831020000008607826006541860200000113693255715500602000001490250481391091020000019392236526277690200000250599200442306902000003216888110678039020000041030169497145950200000520086915960203102000006552958749846674020000082084730741535060200001022391929846216502000012663747632924697020000156009272657004150200001911744628649623302000023304701982462504,
   1999999999919508501763020000000006675068367250200000000194996375992502000000004026570718593020000000072584436442480200000001214113400993702000000019346530479509020000000297755388984430200000004462369806863002000000065462163953101020000000943367659358230200000013388809298928402000000187495789510848020000002594504113873440200000035515629043371902000000481368854338002,
   1999999999969482317244019999999999570388293830199999999994020445842701999999999917757381790019999999998882981166800199999999985031804390401999999999802343963559019999999997432006340940199999999967245042030401999999999591091855853019999999995026284406760199999999941465686725501999999999341171813834019999999993058443340040199999999934660471329001999999999521950520860,
   1999999999999967758126019999999999999466990460199999999999991277017801999999999999858665545019999999999997732658940199999999999963983737801999999999999433480627019999999999991175702530199999999999863886087901999999999997920870113019999999999968550911960199999999999528955506601999999999993014280474019999999999897432632470199999999998509292382801999999999978557445240,
   1999999999999999997655019999999999999999953480199999999999999999089201999999999999999982392019999999999999999663820199999999999999993659301999999999999999881833019999999999999997823540199999999999999960373301999999999999999286663019999999999999987301600199999999999999776423901999999999999996106021019999999999999932900560199999999999998855906001999999999999980694624,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999986019999999999999999999710199999999999999999993801999999999999999999868019999999999999999997230199999999999999999942701999999999999999998833,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2487072336899359348325025189766473877490661990255109275378968831971002583324287406008351321026155700738315432843980264772429782254164045702679676691514624158002027113127461298926496970274251394721892048494802773158033385811482958028031192783427067207840283226879603452349361502860474868465869178721028876032957505887504560291351776779093820839602938080256878636826861,
   2064066262293834164528020836949179560365573170210437338374872092890902126087238510779531458021488174028551141766720217254000433741759515902197226255480757401197022228423455647258321060224934934707473094922102276703137690237926589023048543386701461959360233374827046873224859002363324926386426038412023935189650258590596420242425972228487931685402455471243574351492348,
   1889124773765208949449018931245116711964064770189791681587526092598801903536543301686059723019100170483019345356280191738996618273648872301925684995320641752987019349296786643756800480194514918544572724012101956366093937623474543019686001761145119369680198186818508517568162601996183646181621823874020115566525996762638460202799366649732710738702045497326465611164195,
   1901805085919917041314018983126965745778881620189501086728612651107801891932930182600319886018891134317868800471090188658802614408778286001884393357675620538540018825669340239583239630188114698919964065776501880172337387248715861018796822178108077587270187971613110070488986201880313667643989216896018815143284377904080180188335733900157640143601885881456938101378741,
   1962187024992449914680019589384925443078884290195555846421639684471401952054907284266326661019484373036964839901350194471670045990426412301940905752725958474415019370187590094535713940193307168801348150641501929082196579625620380019250696383311919357980192105506262818000219101917061203505636634889019131124583214194425910190923485589477117146801905456013973034552278,
   1994583995286579586585019935596952283741634940199242330092458876766501991168759944772918252019897902859193609363170198828243379825531973701986640178329468207308019848589952606173764160198293494471840589235001980864756178106951010019786459143970666898410197627674565378630036401973756503607622511914019710854540738334817340196826495799478345863201965297551880699398671,
   2000763614226407694321020007168573833579684400200064678068705281836302000549623504786988173020004213132345381859820200025746706544896270102000053397462077942763019998041216778228240610199950437557713519748501999148632014908541905019987311239849381446430199824587270793476107101997686720783625609458019970473704814875034370199632142719119809800001995502447997603103495,
   2000316846076541670178020003537438227301534740200039283861521966560902000433858953594076889020004764309455548514110200052006351362995084202000564132846914818186020006078662266044695110200065032538071227539702000690389550278507239020007267384760768048900200075783554082191153402000781911326634575333020007969478704814314400200080066392092663047402000790501517262969255,
   2000027906960096477869020000336860617633369110200004045965195509766002000048356433483464872020000575133610819940720200006807441561674139202000080188901100660071020000940091963841263190200010968789196485074402000127374242215200048020001472098646596403740200016932362093563840502000193825618907898290020002208002822259806000200025029844253832555502000282328420686039642,
   2000000634057616453585020000008447244334406490200000111630719503661802000001463942896994847020000019058934521658410200000246403895153501802000003164414834554726020000040377891688802690200000512027392143709202000006453961381925265020000080875737670114340200001007711048997563902000012486473640626224020000153880479126087920200001886320658478255802000023002710272689194,
   1999999999883780623466020000000006034031517500200000000184311060564302000000003856820247066020000000069979478398560200000001175188673447202000000018777261004932020000000289578227943900200000004346713306803502000000063848440081850020000000921124414938610200000013085587183849502000000183404081695718020000002539809497433270200000034790957210197202000000471847179795971,
   1999999999970181948911019999999999579926143690199999999994148681475301999999999919455729141019999999998905102373340199999999985314553142501999999999805879460237019999999997475055800680199999999967751873462701999999999596793260892019999999995086229314060199999999942026900869301999999999345210003430019999999993063457617000199999999934048135391101999999999504504963261,
   1999999999999968831992019999999999999484394510199999999999991556186801999999999999863097809019999999999997802312640199999999999965067250801999999999999450164557019999999999991429993250199999999999867722395401999999999997978152030019999999999969397356930199999999999541331935901999999999993193310071019999999999899994040390199999999998545526418601999999999979064036723,
   1999999999999999997761019999999999999999955540199999999999999999128701999999999999999983143019999999999999999677880199999999999999993919701999999999999999886595019999999999999997909630199999999999999961911501999999999999999313839019999999999999987776340199999999999999784625601999999999999996246173019999999999999935269780199999999999998895530801999999999999981350369,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999987019999999999999999999720199999999999999999994101999999999999999999874019999999999999999997360199999999999999999945401999999999999999998887,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2484955181362673633555025168420661331052840480254894699692448199076502581173930712000196773026134220085988768637360264558571913416793599502677555084968711520347027092158729938174785090274044982801477499667202771134929914005347729028011456741571499734720283035337539002513691802858626493765731199802028858309835298767990850291183066327852230842602936487607188769515660,
   2062795279801426268579020823535467505273593990210296242314497197530902124607793280388619888021472708926498029110830217092817228793695260102195551175910340784791022211064307568776421380224755535303612620375502274854168850743152013023029538514634721943740233180007573901384460802361333190568110435795023914882100466900149870242219482414450462393702453377429554170126293,
   1888885425990073840686018928335982705765549240189757196489310158416101903135475306030519550019095575907468846599260191687006789263838803101925102741043799526470019342833036422510955930194443708994233629303501955586857672691098089019677525725428937147850198095119546410113611501995196473366459678719020104987345081711171510202686468918161358515902044297236730781591634,
   1902043895215538138247018985399554164104522240189522439913217901839901892130473987160221757018892926487545230084440188674650717677917991001884528631497023089098018826764759618467889790188122823060422984437201880222675660269038782018796990270173162412850187969677313290013410301880255503903706749892018814147320018891082430188321370723208579583001885691224496781212907,
   1962398750850687699420019591592320251792744960195578773866122896002101952292139015172514615019486818124124830689040194496770009846588413001941162348829278366351019372799466320905850780193333635020506710748501929349103473219870917019253374468645421745370192132231692167341088701917326335917158756228019133737911946693310500190949060401387034004701905704287732529323817,
   1994648448524524809741019936314010598782013590199250267052898914730301991256189352447348719019898861511202007967680198838708561903425582601986753937111457468264019849821453721248733830198306772893995831864401981007370000715061787019787985002763794819170197643938726492243390001973929220147044874077019712681946557894496730196845759619055953606401965499880449231003752,
   2000765988470399632465020007206601945284690600200065225170387795055302000557023141139877062020004309226868445836870200026958808297735706702000068351859223464276019998222505687656830610199952603831514474730401999174204820812661945019987609982518672584200199828045297235684863801997726422355883369222019970926167324960708300199637264649562110202401995560070337651654822,
   2000314469286328106261020003512131524870997010200039016887091130858402000431071261837934994020004735537103344876650200051713342727633901902000561195947704600436020006049789935680413490200064755585445542148902000687818466828339063020007244603989987284950200075595997515400293202000780563796585169564020007962709413717324220200080081814456944767902000791666278887149200,
   2000027554062083988503020000332712219126204810200003997460555329332502000047792332551135552020000568608407502817000200006732368995134627602000079329892835984253020000930317051669443110200010858180576440782702000126129796522406411020001458179539592066390200016777616667961407602000192115997836420879020002189238183620910170200024825296552152067002000280114892299374073,
   2000000621860036472367020000008289360187967810200000109601869601404502000001438053157785408020000018730781434882340200000242271629034120402000003112708471271724020000039734885632675770200000504079269505327602000006356294329353636020000079682534297063640200000993216444538859502000012311383933776061020000151777143550704360200001861191596364989102000022704113844680281,
   1999999999849545475152020000000005415838859600200000000173966112329702000000003692032287505020000000067445567319110200000001137265234275102000000018221908470625020000000281592101360090200000004233649449169302000000062269535498688020000000899344249746030200000012788467546553102000000179392097623950020000002486147835927470200000034079563663958802000000462494901000520,
   1999999999970866953430019999999999589272898930199999999994274468288701999999999921123391978019999999998926849364070199999999985592891951601999999999809365342473019999999997517584216830199999999968253845419201999999999602460148771019999999995146143600100199999999942593682693101999999999349404013798019999999993071643357440199999999933492491426501999999999488001610009,
   1999999999999969871457019999999999999501252680199999999999991826785101999999999999867396933019999999999997869920030199999999999966119646701999999999999466380362019999999999991677317400199999999999871456159001999999999998033941308019999999999970222321240199999999999553402838601999999999993368046486019999999999902495881230199999999998580944945601999999999979559621608,
   1999999999999999997862019999999999999999957510199999999999999999166601999999999999999983862019999999999999999691370199999999999999994169601999999999999999891171019999999999999997992410199999999999999963391901999999999999999340012019999999999999988233900199999999999999792536401999999999999996381453019999999999999937558270199999999999998933832701999999999999981984665,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999401999999999999999999988019999999999999999999740199999999999999999994401999999999999999999880019999999999999999997490199999999999999999948001999999999999999998938,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2482839401622087906151025147084558004362309010254680178407167834740202579023669708423444847026112735700480424357980264344627826192708426102675432108450063165710027071171042115339583880273838327074934571816402769108830471023678517027991685019451623153960282843380196899352006002856773370393594086057028840533172421852783300291013759154373510499202934888371189461687775,
   2061529011016929080699020810168465805965630930210155607089478142648302123132873055812052554021457288028335845645470216932063419546661028802193880241564019831218022193744897188066761130224576513823981641953102273008761373771335129023010566841844812763460232985493582422595033202359344220734585208580023894599085519448056500242013204345483064993002451285373647043935927,
   1888649429587986943029018925461973144565082560189723078176530640976301902738223961162003664019091020910637616777320191635426015195825833401924524700478883507599019336412550089185014850194372942205269826657501954812137836498938464019669095608590177323070198003885890375514035301994213999588925273039020094455453490180084120202574045375276141446902043101884071210997148,
   1902283399339148842355018987680510322390125290189543891555473359035701892329155601930984404018894731617253012368010188690644684701063095001884665530469527828962018827878128380169779790188131143936071424582601880275155638172756229018797181534960893806290187967990845836124843301880200009137046335436018813179790540243313720188307309144538846282301885504177633974518332,
   1962609861132883998912019593793844162854496210195601646096509030152101952528860272219089863019489258592662782980610194521829362497269289201941418601868315152392019375408616577951533610193360081776928107026901929615901252582662759019256052393387770377400192158965570709144987301917591660775834637435019136354317360853470190190974678210211461541001905953120608397159513,
   1994712433159037032024019937026104524028873860199258151670106895719301991343069493848125995019899814427138206584020198849114133274205223701986867079487981526796019851046613514556656710198319986425179117292901981149323467202340075019789504180678518922010197660135715324803622301974101265802899462495019714502700372970781580196864958007151695160101965701571135450774215,
   2000768275491655926860020007243605414607770710200065760363557661333102000564285683734061396020004403756556669513920200028153186931761656702000083106960441886675019998401568420343265940199954745393695016329901999199504936579035135019987905733026264854220199831470668827879940101997765769409656227064019971374800489782713290199642345421783296918701995617252452991948918,
   2000312103143457688370020003486923449376659370200038750781583973658602000428290635358471163020004706814003834221730200051420554119439243802000558257867000391408020006020864665739635050200064477611579939915902000685231370851217549020007221595524800407470200075405385300314729102000779176822546668819020007955445143189931520200080091158965805496702000792757701742162904,
   2000027205014809464133020000328607619038285070200003949450870149775602000047233787997134667020000562145154525372750200006657982240988809702000078478420423899215020000920624296620388380200010748460173681774002000124894867206220397020001444361391047034900200016623930663544994602000190417357737235366020002170585757873763720200024621876433913038902000277912464607115853,
   2000000609873676965936020000008134133260054630200000107606217759350802000001412575390503502020000018407707101480030200000238201569614432502000003061759211595478020000039101036537563990200000496241214005074302000006259942197023354020000078504944220700890200000978906109853385802000012138455856340066020000149699012094598590200001836354621085354102000022408881605314531,
   1999999999816759680593020000000004819871495720200000000163952841422402000000003532086549899020000000064981059302000200000001100320879663402000000017680176213360020000000273793085566700200000004123126833654402000000060724782943548020000000878018576472610200000012497340789530002000000175458449732329020000002433501698406730200000033381231086022502000000453309328536152,
   1999999999971537598170019999999999598431827390199999999994397844855401999999999922760804674019999999998948226700530199999999985866863279801999999999812801909462019999999997559591784830199999999968750907712601999999999608091130085019999999995205999099820199999999943165530075001999999999353745519529019999999993082868977170199999999932991530869901999999999472410618296,
   1999999999999970877577019999999999999517581320199999999999992089063901999999999999871566728019999999999997935538240199999999999967141772801999999999999482140462019999999999991917854900199999999999875089953401999999999998088274330019999999999971026312350199999999999565175195801999999999993538584354019999999999904939417690199999999998615564518801999999999980044412702,
   1999999999999999997958019999999999999999959390199999999999999999202901999999999999999984551019999999999999999704320199999999999999994409601999999999999999895567019999999999999998072010199999999999999964816601999999999999999365219019999999999999988674880199999999999999800166201999999999999996512024019999999999999939768690199999999999998970854001999999999999982598187,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999988019999999999999999999750199999999999999999994601999999999999999999886019999999999999999997610199999999999999999950401999999999999999998987,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2480725023872375605285025125758440732068928420254465714436551754354402576873534935574647124026091247900737896098270264130600839647677854502673307796379727850244027050164753619905238810273631431208004213768302767079772706408926124027971878002552910894440282651011511917492359402854915538390074629370028822703375083398286170290843859366883953753602933282590299789673025,
   2060267458090706412641020796848209060457782400210015433181290049192502121662484048889655942021441911410538801992530216771739917758383813602192213463059917395239022176465345951215194340224397871637812859554802271166930515641457398022991628536645550470550232791286913644587013502357358036878594820486023874340821091329228710241807140334615783191302449195100527835132294,
   1888416773642625999729018922622982304175943630189689325632637919909701902344779572312191052019086505400928897135210191584253440080254910301923950865730557828574019330035255982151395900194302617540402846105801954041928913179571060019660711364665477992610197913117178875808759801993236222274565599763020083970836469355962240202462095989090902551202041911269376434858440,
   1902523589045442042514018989969737723593608160189565440652636309196201892528964651577406710018896549600088721514860188706783418534901204501884804043383460084737018829009332442360352510188139660390670953385001880329765651430400395018797395855199226825670187966552534399520450101880147171658970885906018812240580131485517440188293548022217047552901885320305151467327491,
   1962820354162954690005019595989476204739245610195624462859172457967301952765068063881845944019491694407969708354380194546847709727742872201941674507410196031541019378014991560392826690193386508527369493015701929882583981946355496019258730093162644035740192185707204941654523101917857170656819288721019138973720416902963530191000338179026853679901906202503783221930899,
   1994775951068330909752019937733252388577167850199265984120791496393301991429402048562052852019900761622695929332920198859460237492351449601986979606736398852336019852265442928445440930198333135153967871753001981290617229335901952019791016681636861809790197676265542603752648901974272640372575680807019716316796815238355820196884090874310044300401965902622664631420360,
   2000770476257695424768020007279594829963128040200066283763336677415302000571412376270825563020004496734762499744100200029329984917673701902000097664276592416017019998578420900215226290199956862411048093666501999224534098240624406019988198509324372143910199834863569968233726301997804763825729122854019971819623350363526110199647385227025578018501995673996247891608610,
   2000309747687849607427020003461814638288848430200038485554154715990202000425517197730179205020004678141757893520400200051128005667627230602000555318852159148630020005991889440241667250200064198651923392310202000682628677965008906020007198364182320125020200075211772698432568002000777751032606723418020007947692971189406450200080094504750102048702000793776663922635986,
   2000026859784498624659020000324546451709395890200003901932221673784402000046680758306938453020000555743417575924230200006584276820877438802000077634438462363509020000911013247733750490200010639623622759574102000123669413420366474020001430643836747719980200016471301069073383202000188729676973241314020002152045438008617970200024419584199012742702000275721157379355835,
   2000000598095278030663020000007981523765286810200000105643281823922902000001387503792537299020000018089642169122460200000234192893683384302000003011557350941821020000038476230784591120200000488511904613500202000006164889732793692020000077342792593763010200000964778055030976902000011967666929568941020000147645832776011800200001811806930495806402000022116982653981866,
   1999999999785380905874020000000004245524705110200000000154262748474102000000003376865275185020000000062584343716260200000001064333838801002000000017151773151469020000000266177328187870200000004015094962477002000000059213526484390020000000857138948808750200000012212099055939502000000171601771774508020000002381853912911750200000032695745279719602000000444287810327666,
   1999999999972194146673019999999999607406156650199999999994518849372801999999999924368398966019999999998969238942780199999999986136510037301999999999816189472765019999999997601078950350199999999969243014610201999999999613684889162019999999995265768811140199999999943741958604101999999999358226457645019999999993097006694730199999999932543299225301999999999457702901540,
   1999999999999971851376019999999999999533396350199999999999992343267201999999999999875610900019999999999997999222920199999999999968134454801999999999999497456969019999999999992151781330199999999999878626293201999999999998141186663019999999999971809826790199999999999576655844601999999999993705016457019999999999907325889050199999999998649401406401999999999980518619424,
   1999999999999999998051019999999999999999961200199999999999999999237601999999999999999985212019999999999999999716730199999999999999994640001999999999999999899792019999999999999998148560199999999999999966187501999999999999999389493019999999999999989099880199999999999999807524801999999999999996638044019999999999999941903590199999999999999006635901999999999999983191586,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999989019999999999999999999760199999999999999999994901999999999999999999891019999999999999999997720199999999999999999952701999999999999999999034,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2478612074207880639436025104442585367410812500254251310684483689992602574723556841542181720026069757004823155141570263916494264404194831802671182183098906476835027029140219493371129680273424298859498630064902765047794206384021936027952036075791819408680282458235413827248115202853053037753034345743028804820849141143308520290673371070914999382402931670305920365919243,
   2059010623087521869699020783574730979290999110209875721062240064024302120196632377082675364021426579148612850190020216611847625286232481002190550850915262322534022159225774279510357770224219610103964603577502269328691428003118532022972723766298343138190232597389398230829411102355374658887623482086023854107521810838689020241601292684509755351602447106634769130183128,
   1888187447216959089087018919818904211636242470189655937838171802601801901955132411333397527019082029286369098171070191533488203727663342501923381228857169420576019323701081933633284510194232734356866478787001953276225327778128098019652372947059200650490197822813043644999756601992263138777699945956020073533478515909364950202350620719746098244102040725393453732461915,
   1902764455116941123435018992267140132322342050189587086204392882463101892729890782968375975018898380329348091969340188723065823979054194301884944159043895258580018830158257841562659980188148371268867378197701880386494036142933104018797633113638703193380187965361205544626115801880096979779520496288018811329572895041659010188280086213050562549301885139595834429064335,
   1963030228292203415812019598179195692441396870195647223903467369191101953000759429450368174019494125535753484907270194571824660563824881901941930061055007770987019380618542296344480510193412914731941666494801930149145759086123391019261407503927241033560192212455904658942106701918122858167625102944019141596042390528304160191026039473961807754201906452428468870510886,
   1994839004132942379917019938435472557973832290199273764582166430953401991515188702705166727019901703113649631386630198869747019079573271401987091520145384030277019853477953035193757320198346219170408609097901981431251955279432568019792522509741812758780197692328221034258884301974443343674887096466019718124230746601921770196903158133531413007201966103033788064652115,
   2000772591730007554129020007314580718456391600200066795484229362352002000578404456303045154020004588174777870802270200030489344138650078902000112025312919598251019998753078998554533770199958955049884587208101999249294037550927402019988488329328825112930199838224184765354719401997843407482836153120019972260654936680893380199652384256525339910801995730303627703312947,
   2000307402957968607285020003436805711989450410200038221213759381747202000422751070255195973020004649521940619340270200050835717211758993002000552379147312941773020005962867207610581630200063918741535231180902000680010799556652236020007174914734078715340200075015214484030898902000776287049685505122020007939459921297637230200080091930373112737102000794724037647797057,
   2000026518337567149290020000320528353297298800200003854900708294704302000046133202110088382020000549402763462614580200006511248263372787502000076797901564022739020000901483453516335230200010531666544629623102000122453394083920221020001417026508974875060200016319724824825406302000187052933269070303020002133617108898968520200024218420046801554702000273540989166391919,
   2000000586521623584241020000007831492434548690200000103712585675966502000001362832631248613020000017776518090315730200000230244787210479202000002962093288553418020000037860355918697930200000480890033225533102000006071121826641594020000076195906115298570200000950830306794233202000011798994851373138020000145617355463022280200001787545741508377102000021828386282602292,
   1999999999755367837766020000000003692207661720200000000144887520966502000000003226253188597020000000060253842611290200000001029282766469002000000016636413692756020000000258741047004210200000003909504226539902000000057735121349795020000000836697059436250200000011932636205763702000000167820718540182020000002331187563195940200000032022895132451002000000435427731206112,
   1999999999972836858676019999999999616199074070199999999994637519660001999999999925946603845019999999998989890647130199999999986401875543101999999999819528355652019999999997642046398980199999999969730124676801999999999619240181741019999999995325426861520199999999944322501106701999999999362839021005019999999993113932440790199999999932145894840001999999999443850113009,
   1999999999999972793849019999999999999548713220199999999999992589632601999999999999879533055019999999999998061028250199999999999969098497201999999999999512341694019999999999992379268050199999999999882067634701999999999998192713076019999999999972573350380199999999999587851480801999999999993867433748019999999999909656511530199999999998682471593301999999999980982447830,
   1999999999999999998139019999999999999999962920199999999999999999270901999999999999999985846019999999999999999728640199999999999999994861201999999999999999903850019999999999999998222150199999999999999967506701999999999999999412868019999999999999989509440199999999999999814621401999999999999996759665019999999999999943965450199999999999999041218401999999999999983765495,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999770199999999999999999995201999999999999999999897019999999999999999997830199999999999999999955001999999999999999999078,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2476500578622380644969025083137266780549550960254036970045287421306602572573765781978975902026048263329910066706190263702311402612564162302669055302868631966166027008097794025741380100273216933681263112760502763012932493440430768027932159623511371376100282265055827347544782302851185908437080522598028786886000097047151480290502298369248001461802930051559432761878692,
   2057758507986755868777020770348064387564405120209736471195486202192202118735324063646071454021411291317097233327120216452387434100861586402188892415546506188949022142026301570402575540224041730570928226978702267494059157887400708022953852697012458475950232403802856300695723802353394106543870761142023833899401258958320770241395663687449306542302445020000841132233934,
   1887961439353519978779018917049632648007888530189622913770789870332101901569272716984592896019077592474610674990230191483129441777279720101922815781871035367516019317409955272560693460194163292006435049454601952515021446530990316019644080308546165074970197732973109715761756601991294746381679408645020063143363378502044930202239619519532869467402039544257028356380402,
   1903005988364103444507018994572621576009437140189608827212871213283501892931923665322213148018900223698527606209940188739490807593262407701885085866270843303151018831324790735117544160188157275416211568035101880445329134260956901018797893193054746850060187964415685733516315501880049421804060538604018810446652848796910450188266922572611889172601884962038451682411017,
   1963239481899233438960019600362982226667112060195669928981720523253001953235931438964637634019496551942038322075190194596759827267582112701942185258435765082336019383219220147118668100193439299854108341368301930415580715325599043019264084561972468990940192239210982954174775901918388715948168438064019144221204873481523220191051781264204559077901906702885906582001226,
   1994901594235643452473019939132783433309122400199281493231940845084001991600431148822024948019902638915853451388510198879974623513995773601987202821014817010749019854684155035885185450198359238566005572942501981571228329479495635019794021669276198829970197708323765288102277401974613375549962983380019719924997258148149050196922159700262132011201966302803282966543367,
   2000774622864061033037020007348573545934485190200067295640123038098302000585263155231368103020004678089834115724990200031631405888917045602000126191569033215781019998925558533735015080199961023476030050070801999273786481944810089019988775210918612298740199841552697033018666601997881702257601079233019972697914267005592850199657342701505866660401995786176498785635819,
   2000305068990841251244020003411897273947472190200037957769157674114402000419992371983160716020004620956101535926180200050543708303898246602000549438993391079683020005933800880899477480200063637915087392624702000677378142804289580020007151251906242709650200074815764946208232002000774785491554678944020007930752962892016530200080083513832013125702000795600689273444203,
   2000026180640621009791020000316552961785134930200003808352445219153402000045591078181986824020000543122760137944460200006438892104298776702000075968764360251309020000892034461991843420200010424584547250859502000121246767888410682020001403509036586460670200016169198823553770802000185387103721930971020002115300647423468310200024018384077438799702000271371977313654017,
   2000000575149540877353020000007684000509503000200000101813659169780402000001338556243303019020000017468267115132070200000226356445267970002000002913357526679609020000037253300640148140200000473374304574327402000005978623509810081020000075064113022524330200000937060908424134202000011632417495688876020000143613331868764590200001763568290063728602000021543061975624664,
   1999999999726680162492020000000003159343156710200000000135819029643702000000003080137453758020000000057988010135120200000000995146735740002000000016133817643703020000000251480528834070200000003806305891769602000000056288933763641020000000816684738045030200000011658847792226102000000164113965577226020000002281485985480690200000031362472578145802000000426726512478521,
   1999999999973465990136019999999999624813726800199999999994753893153301999999999927495845455019999999999010186364040199999999986663003486601999999999822818892473019999999997682495046260199999999970212200622601999999999624755832720019999999995384948475290199999999944906707182701999999999367575651839019999999993133525769450199999999931797467702901999999999430824629754,
   1999999999999973705962019999999999999563546940199999999999992828390701999999999999883336703019999999999998121006960199999999999970034684001999999999999526806154019999999999992600482280199999999999885416376601999999999998242887555019999999999973317358420199999999999598768661601999999999994025925385019999999999911932478660199999999998714790785101999999999981436100652,
   1999999999999999998223019999999999999999964570199999999999999999302801999999999999999986453019999999999999999740060199999999999999995073501999999999999999907749019999999999999998292910199999999999999968775901999999999999999435377019999999999999989904110199999999999999821464901999999999999996877036019999999999999945956680199999999999999074639901999999999999984320530,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999790199999999999999999995401999999999999999999902019999999999999999997930199999999999999999957101999999999999999999121,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2474390563008952207755025061842758856925416220253822695403707309125002570424192019877277197026026767192281829313100263488055547922197561502666927189869451193228026987037830752035105450273009339318138076523102760975225025928206421027912249029476758532650282071476672099038115902849314190353069118595028768899233092045518420290330645361859170026902928426392198932506026,
   2056511114682623525262020757168241226978123960209597684035056292400402117278565037801929425021396047989566047107280216293360226299982366002187238167269441389068022124867046198477015140223864234376835647228302265663048647759302906022935015493945307829950232210529097429800210202351416399524228957800023813716671968861838310241190255625334228022302442935223111555450583,
   1887738739074683143358018914315061151172831430189590252405295803754201901187190695217279701019073194872935001975070191433176285725823171201922254516738730336508019311161802827428038850194094289835451711755301951758311577144783756019635833401274388051710197643596995446198660801990331042299146953835020052800474060300409050202129092332917183357202038367860743762737890,
   1903248179625422870944018996886086346080640340189630662682654508557601893135052990351110936018902079601326073684720188756057277714483040401885229153899432368978018832508817403141886100188166371679180199551101880506259293803212781018798175976249952825120187963714801349771970401880004486033529187444018809591703928654487110188254055955264945177201884787621755972776007,
   1963448113389859033794019602540815693021570260195692577849223942533301953470581193151003951019498973593164218634350194621652825332968721701942440095218378225773019385816976807019611870193465663360685335011401930681883015541641870019266761203923125608210192265971756222786982301918654736670815263918019146849129774177771780191077562722010380377801906953867367056008010,
   1994963723261357394536019939825203450311582010199289170248309742921601991685131085785282000019903569045240166364630198890143197219367934001987313510655672508435019855884060259283325570198372193433709382724901981710547052551822265019795514164701555156540197724252191992544798701974782735859139655213019721719091669094889860196941095492384397639301966501929952382496526,
   2000776570609312810881020007381583717038122020200067784344287939388602000591989698300717564020004766493101881141200200032756310872355671502000140164538888580768019999095875270964524950199963067854821492514201999298013154499784180019989059171935425735530199844849290284945130901997919650024478287762019973131420347243645110199662260753170102568101995841616768424299509,
   2000302745822072100441020003387089910893764620200037695228914844253402000417241219731005597020004592445764802700680200050251998210764382602000546498628142208106020005904693338014631460200063356206866661732602000674731110699427171020007127380379828133840200074613477890935141302000773246970856484980020007921579011317721030200080069332559368742102000796407479304111997,
   2000025846660456779234020000312619916988533870200003762283564586145202000045054345445652038020000536902976722836340200006367203887045831202000075146981505135286020000882665820749961970200010318373226178221102000120049493304846429020001390091045099696970200016019719911430347302000183732164812365530020002097095922586934500200023819476293239457802000269214137976538391,
   2000000563975900009292020000007539009737145580200000099946038072552302000001314669034003913020000017164822283977280200000222527071953369702000002865340669758705020000036654954796049070200000465963436145132302000005887379953955197020000073947243082647430200000923467919685064802000011467912911835483020000141633515546529080200001739871831102641502000021260979410005579,
   1999999999699278544874020000000002646367325830200000000127049324985302000000002938407627508020000000055785331961670200000000961905230783602000000015643710119966020000000244392128430010200000003705452085632302000000054874340781805020000000797093949373180200000011390631038476002000000160480208916777020000002232732765243100200000030714272560072402000000418181611501404,
   1999999999974081793257019999999999633253221850199999999994868006903501999999999929016546991019999999999030130636050199999999986919937891301999999999826061428040019999999997722426027880199999999970689209154301999999999630230733950019999999995444309941780199999999945494142752801999999999372429035432019999999993155669771340199999999931496218266501999999999418599536839,
   1999999999999974588651019999999999999577912080199999999999993059765901999999999999887025255019999999999998179210400199999999999970943778901999999999999540861577019999999999992815587200199999999999888674861701999999999998291743320019999999999974042315880199999999999609413807701999999999994180578759019999999999914154961570199999999998746374411101999999999981879777332,
   1999999999999999998304019999999999999999966150199999999999999999333301999999999999999987034019999999999999999751020199999999999999995277301999999999999999911495019999999999999998360940199999999999999969997101999999999999999457049019999999999999990284410199999999999999828064201999999999999996990298019999999999999947879610199999999999999106937901999999999999984857285,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999800199999999999999999995601999999999999999999907019999999999999999998030199999999999999999959101999999999999999999162,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2472282053159838045256025040559334495632532280253608489634889031584302568274865725345471807026005268907328434770460263273729985453115511502664797878201108989718026965960682448817209980272801519407921297207602758934709197648052302027892304676870964156780281877501862557423843902847437923367609520298028750860952900824298000290158416145864682492302926794845560642374114,
   2055268444984393403257020744035292557885555410209459360025867025125702115826361134913975713021380849238629813286410216134766874122260382002185588116299320568980022107748125516441044940223687122849467037662602263835674735571740704022916212321202746523360232017569920650504095502349441557400262240701023793559545425437940110240985070769672243825802440852325845521280487,
   1887519335382938440759018911615083018626530660189557952713667687269801900808876519461228963019068836388255246723830191383627862956302472201921697425381374080117019304956550929153181340194025727184856765768401951006089969075676460019627632176767825879940197554684312546645716201989372023672298013319020042504792821495165380202019039096564044905302037196205161842255861,
   1903491019767531356774018999207438999111838210189652591620794023165701893339268472404663455018903947931646200883070188772764144473902515301885374010780091622056018833710224250478899530188175658905196427250101880569272869074361675018798481346056369392930187963257378722275960201879962160764684373100018808764609991087299550188241485214191323092901884616334484237359592,
   1963656121197016421559019604712676261191061460195715170264227548276901953704705823357530369019501390455786413916210194646503273481389923101942694567101619844902019388411764303130125600193492004721839671296301930948046858168233265019269437366738070452350192292737544165561456901918920913040425874212019149479739318283468540191103383022708886102901907205364150539965088,
   1995025393097074308182019940512751078446670670199296795809944447290401991769290218695561518019904493517820149156940198900252887554290975901987423590389909556961019857077680160707913960198385083867905684077501981849208841167583222019797000000656994448900197740113519719186803701974951424484851593651019723506509525737703260196959965430206185377301966700412625091811456,
   2000778435909217239059020007413621575256904320200068261709377352687202000598585304597114649020004853397691045575970200033864199201145890302000153945710767223752019999264044922031119010199965088351104209538501999321975773897727716019989340230183211083060199848114147729619474101997957252655694203310019973561192170282982060199667138602693458115001995896626344753844509,
   2000300433485859803877020003362384192994904510200037433601403552201402000414497728102676742020004563992429421176600200049960605915880979502000543558286156377007020005875547421939520430200063073650776918075502000672070102069126349020007103304790916289740200074408406643112932202000771672095122928349020007911944928061364270200080049463424644548502000797145262405436965,
   2000025516364061916591020000308728860562430720200003716690215582754402000044522962973432895020000530742983530236640200006296179162880500602000074332507679396757020000873377076994809050200010213028165148103402000118861528590665717020001376772156772307760200015871284888982953702000182088092414917920020002079002795640450080200023621696600011732702000267067486135151295,
   2000000552997613447527020000007396482364400540200000098109264004202202000001291165476630530020000016866117420395020200000218755880312280902000002818033423602788020000036065209371887700200000458656158089186302000005797376470291632020000072845127584654430200000910049416749274602000011305459323864249020000139677661884744200200001716453638535959002000020982108455168700,
   1999999999673124607865020000000002152729381480200000000118570633737202000000002800955615457020000000053644324726760200000000929538139779902000000015165821458132020000000237472267390170200000003606895783825402000000053490730130905020000000777916791270250200000011127884814533402000000156918164801242020000002184911734036040200000030078092993999602000000409790521258002,
   1999999999974684516516019999999999641520626160199999999994979897573001999999999930509128606019999999999049727995840199999999987172723078401999999999829256317031019999999997761840690300199999999971161120831201999999999635663842094019999999995503488584160199999999946084389616401999999999377392093934019999999993180250988490199999999931240396292101999999999407148611872,
   1999999999999975442826019999999999999591822810199999999999993283976201999999999999890602031019999999999998235688550199999999999971826525801999999999999554518913019999999999993024742010199999999999891845377901999999999998339312838019999999999974748677620199999999999619793205801999999999994331479526019999999999916325109350199999999998777237628401999999999982313674053,
   1999999999999999998381019999999999999999967660199999999999999999362501999999999999999987592019999999999999999761520199999999999999995472901999999999999999915093019999999999999998426340199999999999999971172101999999999999999477916019999999999999990650840199999999999999834427501999999999999997099592019999999999999949736490199999999999999138148801999999999999985376339,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999810199999999999999999995801999999999999999999911019999999999999999998130199999999999999999961001999999999999999999200,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2470175074766316146467025019287265607813984020253394355604360522619702566125816975386949100025983768789544148767860263059337991767655902602662667401882234212733026944866701130749743050272593477581330354066502756891422337445389358027872326948290405240970281683135308006939380602845557147302571159954028732771563926611269570289985614815465966395902925156960838893414034,
   2054030500616607123723020730949248561355048630209321499603743102842202114378718096663196650021365695135937064933010215976608239961339299802183942272750977398130022090669655856125743270223510397306258667756302262011952154821106863022897443341839390492550231824927114452591286502347469599638187540013023773428232064831607950240780111381571664112202438771333205456629322,
   1887303217261165443620018908949591310268611040189526013665086291851001900434320330910068293019064516927119243211210191334483296766814528701921144499674919005469019298794125413937882170193957603390215997293201950258350813808969875019619476585929120609010197466234666106516924801988417687573141613944020032256301181827102250201909459739361778072502036029290763152075739,
   1903734499685299579289019001536584357977157970189674613036821942771601893544559848612486106018905828583596152527770188789610319813862662601885520425778733229547018834928897808640444680188185135942650477666901880634358220882046827018798809185337773483570187963042244148945961901879922434290350158802018807965254815684383820188229209201416498577601884448165357873812700,
   1963863503780674252599019606878544384119954630195737705987931739526301953938302491488714627019503802496874832268890194671310793657193390001942948669817091035032019391003534995090096350193518323411088599512201931214066475199500279019272112987710387771880192319507669791618278101919187237794398664588019152112956049294998480191129241344711241635901907457367586915505301,
   1995086605631767103523019941195444820019067770199304370095983093439401991852910258781625698019905412349680328408100198910303842801467578001987533061550361221340019858265026320911978720198397909964403803899801981987214427939648623019798479181958075759210197755907768972809696401975119441330522375865019725287246600393731140196978769436451130576501966898250155511862935,
   2000780219701235469218020007444697402987007590200068727847427784015002000605051187044819120020004938816650641209720200034955210394447653902000167536567257976191019999430083145053364030199967085129228651488101999345676054387048121019989618403427722261410199851347452265160252101997994512021189154101019973987248715344578240199671976441216659365801995951207136679716944,
   2000298132015013099882020003337780674026231920200037172894805719933602000411762009508785195020004535597569441273790200049669550121719641002000540618198887076363020005846365940958704960200062790280341381786902000669395511598222573020007079029730870059600200074200604048640150602000770061466795075321020007901857520926002940200080023982735730965202000797814887416719454,
   2000025189718615027463020000304879436007594830200003671568564556363702000043996889988683723020000524642352088259560200006225813491249888402000073525297594260106020000864167777592737660200010108544936656810902000117682831796611055020001363551990682958860200015723890512023656402000180454861808713798020002061021120200561350200023425044808385485702000264932035608961805,
   2000000542211635551196020000007256381132755940200000096302884377632802000001268040111779921020000016572087123908060200000215042092261550902000002771426594585069020000035483956483082800200000451451213137650102000005708598508737131020000071757599331068780200000896803492120785302000011145035129898998020000137745528101843790200001693311005213014802000020706419172944787,
   1999999999648180912442020000000001677891349470200000000110375355501402000000002667675628251020000000051563535472870200000000898025747936402000000014699887128737020000000230717433084610200000003510590797142102000000052137500049045020000000759145492783390200000010870509614494902000000153426569415218020000002138006966340210200000029453734731707002000000401550769939273,
   1999999999975274404687019999999999649618966690199999999995089601432601999999999931974007326019999999999068982964370199999999987421403633401999999999832403923421019999999997800740581560199999999971627909924401999999999641054176532019999999995562462729100199999999946677045018301999999999382457980310019999999993207159331010199999999931028299717601999999999396446309832,
   1999999999999976269370019999999999999605292890199999999999993501233601999999999999894070262019999999999998290490060199999999999972683649601999999999999567788834019999999999993228102090199999999999894930159001999999999998385627839019999999999975436888590199999999999629913011401999999999994478711630019999999999918444049350199999999998807395325101999999999982737983776,
   1999999999999999998455019999999999999999969110199999999999999999390401999999999999999988126019999999999999999771600199999999999999995660601999999999999999918549019999999999999998489210199999999999999972302401999999999999999498006019999999999999991003900199999999999999840563101999999999999997205051019999999999999951529510199999999999999168307701999999999999985878251,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999820199999999999999999996001999999999999999999916019999999999999999998220199999999999999999962901999999999999999999238,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2468069653418570867076024998026823115076844660253180296168013112640902563977075753681010897025962267152525012072830262844882834842389440402660535794850027880147026923756238047163824330272385217461965275755402754845401708806433583027852316225740594377790281488380912494057882702843671901934591998624028714631470195985780080289812245461895154023002923512779333354285480,
   2052797283219299825066020717910138541240917070209184103195436491812602112935641571224553782021350585752175943457020215818885176379990272702182300646638948675101022073631752529501508700223334059054310891825602260191895534604387995022878708717858949173980231632602456784113170602345500545598857193398023753322941274003515040240575379711734224942102436692269250993950290,
   1887090373672907421236018906318478851190660710189494434225963335863601900063512238806717817019060236395712364123500191285741706399341744601920595731450437805294019292674451626129624010193889917781749038375301949515088245138979798019611366579042349952910197378247654621197154501987468031003762033947020022054979923118945640201800354182446375808602034867117947148352031,
   1903978610301936624550019003873427512987659340189696725942764173801801893750916879025924369018907721451491103871570188806594717504700517401885668387776933511457018836164724737741338800188194801640920167253401880701503716753234203018799159376991939317620187963068223920404285901879885294899662538587018807193522107692073420188217226767835991815501884283103083008485069,
   1964070259627743639628019609038400797182578940195760184784479915447901954171368389939589174019506209683713520798090194696075011023088671901943202399129186647684019393592241574866931150193544618905298529401601931479936132191869713019274788004467540355860192346281459421312263801919453703702712977695019154748702829107968240191155136869517277431801907709869035783879485,
   1995147362756307868729019941873303209278673750199311893286021156514201991935992923300844760019906325556983151127330198920296212156972264801987641925480624471957019859446110444960072920198410671820425410519701982124564561308839132019799951713595672546630197771634962180205314301975286786320455405478019727061298890342968530196997507436248376722901967095441423601890789,
   2000781922916845076919020007474821421591428940200069182869859155454202000611388552403786142020005022762968779074950200036029483377119027202000180938585238445464019999594005544234773370199969058353047337565001999369115705745287042019989893709396080587830199854549386474232012201998031429988559690556019974409608947338051010199676774459838640926801996005361053800774892,
   2000295841440966728802020003313279891544039350200036913117114376542202000409034174186187144020004507262634167032370200049378849251839068402000537678594673239360020005817151668881561130200062506128704860102702000666707729851571000020007054559746550716950200073990122476486756202000768415683242453765020007891323544207476800200079992966240486243202000798417197363679806,
   2000024866691486101282020000301071288676873600200003626914795123527602000043476085867399654020000518600655162876780200006156102440080929702000072725305995260620020000855037469119501310200010004919102532042002000116513360773528551020001350430162810894080200015577533492568616202000178832447687952547020002043150742367572340200023229520635131534402000262807799071363752,
   2000000531614962098526020000007118669272940030200000094526452339387602000001245287546712915020000016282666762896820200000211384938512754802000002725511088829866020000034911089366554090200000444347356515584802000005621031657055807020000070684492629678100200000883728254558765202000010986618901468586020000135836873241021760200001670441242888570702000020433881817492730,
   1999999999624410937873020000000001221327810380200000000102456059382702000000002538464138548020000000049541541102510200000000867348730610602000000014245647650525020000000224124177596190200000003416491758508402000000050814059128543020000000740772412266430200000010618407533997102000000150004178619294020000002092002776448060200000028841001524842902000000393459920528600,
   1999999999975851698873019999999999657551230510199999999995197154359801999999999933411596968019999999999087900049040199999999987666024372701999999999835504619919019999999997839127442380199999999972089554280001999999999646400817325019999999995621211677090199999999947271721226201999999999387620072420019999999993236287995400199999999930858273548201999999999386467748177,
   1999999999999977069140019999999999999618335670199999999999993711744101999999999999897433088019999999999998343662310199999999999973515856301999999999999580681746019999999999993425818980199999999999897931386601999999999998430719335019999999999976107383990199999999999639779250501999999999994622357335019999999999920512887580199999999998836862124101999999999983152896276,
   1999999999999999998525019999999999999999970490199999999999999999417201999999999999999988638019999999999999999781260199999999999999995840801999999999999999921868019999999999999998549640199999999999999973389701999999999999999517348019999999999999991344050199999999999999846478801999999999999997306804019999999999999953260770199999999999999197448701999999999999986363565,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996201999999999999999999920019999999999999999998300199999999999999999964601999999999999999999273,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2465965814605565977192024976778276947927099050252966314172082871213402561828671950365824259025940764308966362321660262630367774040241793802658403090959953372995026902629643678652147280272176742666271390289902752796684509456285273027832272890631821388990281293242574781375000202841782226994588878850028696441075353706441060289638312173360709466902921862342321791383776,
   2051568794348221470731020704917990926263740810209047171218645774903902111497137113444790448021335521157075807354340215661598526124386410702180663247877597762201022056634529829707721600223158109390396285674802258375519399677832619022860008610214574596750231440597715052402069602343534414537743340886023733243881390307505840240370878000448114138502434615157938873242872,
   1886880793562644968013018903721638234461128600189463213359969723448001899696442320728669316019055994699860392321520191237402207068547798901920051112494411145972019286597454421084746340193822669684357748560201948776296339449201668019603302105775780830140197290722870018978421601986523050896580981013020011900809091813240640201691722339225918436802033709687032419610700,
   1904223342569088723576019006217873823020610600189718929353153040502101893958329346758850236018909626429854784082460188823716253161501550701885817885672113256167018837417591828425639470188204654850391343710801880770697731149828103018799531803952900234310187963334144343584384201879850730878314652313018806449295500549876360188205536763241481576401884121136350764258733,
   1964276387251987746113019611192226517350057480195782606420950941425101954403900741529204265019508611983900080420770194720795553955494931701943455750835059834131019396177837066517993780193570890684683882532401931745650128265354531019277462354971514452840192373058242689038815701919720303567971016185019157386902838577024180191181068781722508110601907962859886550423162,
   1995207666363384638590019942546344811530328130199319365560102012996501992018539935439969123019907233155965547866690198930230145719543299001987750183534950223569019860620944361107622240198423369534593179332001982261260005430172681019801417600734840084830197787295123678992459001975453459399724451258019728828662616766970900197016179357122391696101967291985334766406870,
   2000783546481549908670020007504003791462779070200069626887475030131602000617598601267437191020005105249572577672820200037087156478471057502000194153235856880901019999755827669622355290199971008185911812152401999392296433242166248019990166165776338411290199857720132619003483501998068008423001357091019974828291816221735220199681532849609482551001996059090006332214872,
   2000293561793797256722020003288882367056909700200036654276135495486302000406314330217492829020004478989048361714680200049088521453019274502000534739698761211909020005787907345265848160200062221228635994220602000664007143296317087020007029899340535227270200073777013820775781302000766735336782555996020007880349698872062560200079956489128294983502000798953029471406790,
   2000024547250236725299020000297304065781154880200003582725108275490202000042960510139812859020000512617466780156900200006087041586074557802000071932487665995826020000845985697906786060200009902146214497443602000115353073179092397020001337406286114771930200015432210499749503702000177220824172311501020002025391500842937420200023035123704471820402000260694788064146689,
   2000000521204629818154020000006983310499637810200000092779526710716302000001222902454704067020000015997792467515300200000207783658496009902000002680277911405243020000034346502372308780200000437343355855985302000005534661640000479020000069625643285232690200000870821829000386002000010830189382831501020000133951458164876350200001647841682188289502000020164466835201880,
   1999999999601779062340020000000000782525645440200000000094805480692202000000002413219838684020000000047576947840040200000000837488146533302000000013802848505931020000000217689116676030200000003324554110188902000000049519826160641020000000722790035511410200000010371482247935902000000146649767686714020000002046883715379480200000028239699989126302000000385515570390203,
   1999999999976416636534019999999999665320364960199999999995302591836401999999999934822308059019999999999106483742040199999999987906630311801999999999838558787429019999999997877003197520199999999972546035186201999999999651702903227019999999995679715673490199999999947868045117701999999999392871967225019999999993267533384650199999999930728708768001999999999377188692240,
   1999999999999977842967019999999999999630964130199999999999993915707801999999999999900693564019999999999998395251390199999999999974323833701999999999999593207794019999999999993618040560199999999999900851190501999999999998474617626019999999999976760589450199999999999649397822701999999999994762497256019999999999922532708930199999999998865652386301999999999983558598174,
   1999999999999999998593019999999999999999971810199999999999999999442801999999999999999989128019999999999999999790530199999999999999996013701999999999999999925056019999999999999998607720199999999999999974435701999999999999999535967019999999999999991671750199999999999999852182201999999999999997404977019999999999999954932330199999999999999225604801999999999999986832809,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996401999999999999999999924019999999999999999998390199999999999999999966301999999999999999999307,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2463863583714919658935024955541896044224440130252752412453132151564202559680635361823416449025919260570660376396460262415796060082822458402656269323985428705166026881487267733682069860271968056803502379105602750745307870959032192027812197323774854725510281097724188301688667002839888162167269750997028678200782657556893850289463819034993228671602920205691059501489681,
   2050345035475058998337020691972833272099901960208910704082035604884802110063210185021324258021320501419408852613670215504749122138501807002179030086281239343692022039678101032096406460222982549600967930698202256562838170517165902022841343178809226635740231248914646125252921102341571225604924064633023713191259701086110210240166608477581182892502432540023122845957983,
   1886674465856069274242018901158961823907278250189432350028063760013001899333100622873104019019051791745032391384160191189463909990571349001919510634549015407688019280563058168032845330193755858417654616366601948041969115992755042019595283115184626476620197203659897688039813101985582744114620286696020001793768001516203120201583564115405059861002032556998256920867327,
   1904468687466937038886019008569828916639342180189741222285039888974501894166787058127545027018911543413421010702250188840973844260766152601885968908377717197744018838687386003784877490188214694422478250509501880841928645683559137018799926349193203682530187963838831765273703301879818730508801414382018805732458558421020940188194138036346871556001883962253837527962849,
   1964481885193930933846019613340002842352132420195804970667351559295101954635896799433497496019511009365345090264750194745472054039817313001943708720764585830770019398760274825945056760193597138232805860230501932011202796103974507019280135977518955765800192399837352545948341301919987030225438824586019160027479578066239490191207036269025056534401908216331558508070918,
   1995267518347418563269019943214588222247263990199326787098707536337601992100553024216206882019908135162937900536960198940105794479896395601987857837078133542754019861789540019681423530198436003206919464299901982397301540059110718019802876848713682253240197802888279706420992401975619460534063997837019730589334223685041270197034785128982752439001967487880819758223037,
   2000785091314890150244020007532254612088597220200070060010462865479802000623682528060743188020005186289328094991450200038128367431059256402000207181984514429366019999915565016869261580199972934790669643848501999415219937603073853019990435790217047240450199860859872636151145801998104249187251917340019975243316256367237920199686251801523389478201996112395905028919766,
   2000291293102238810021020003264588606196199620200036396379489823865902000403602583550503515020004450778212452288720200048798584597390848402000531801733326687409020005758635675641099790200061935612529506339802000661294134324190701020007005052971334021780200073561329502872295102000765021014700442160020007868942632735421910200079914626031642598202000799423215177496212,
   2000024231362620275666020000293577416395051250200003538995722480393102000042450122491950071020000506692362248058830200006018626514994802202000071146797431819979020000837012010088112860200009800221814730275702000114201926484454845020001324479970610706140200015287918160716512602000175619964817262596020002007743227045753170200022841853549380448102000258593013011875811,
   2000000510977715924351020000006850269006247960200000091061671929048302000001200879574395599020000015717401122644810200000204237500284125802000002635718165518375020000033790090955046540200000430437991113879102000005449474318454136020000068580888591116610200000858082356483178902000010675725490292779020000132089045549946130200001625509672572767902000019898144864575945,
   1999999999580250543922020000000000360983786890200000000087416517705702000000002291843599030020000000045668390701950200000000808425431134502000000013371240057774020000000211408928713340200000003234734091161902000000048254229982152020000000705190973902570200000010129638988439502000000143362131042890020000002002634567828820200000027649639568893302000000377715350861245,
   1999999999976969451514019999999999672929277750199999999995405948947001999999999936206547764019999999999124738518660199999999988143266634901999999999841566814535019999999997914369947400199999999972997337243901999999999656959629752019999999995737955880300199999999948465657776701999999999398207475117019999999993300795029930199999999930638041274701999999999368585540901,
   1999999999999978591657019999999999999643190860199999999999994113319201999999999999903854661019999999999998445302150199999999999975108251801999999999999605376864019999999999993804911080199999999999903691650101999999999998517352325019999999999977396921270199999999999658774502801999999999994899210379019999999999924504577590199999999998893780214601999999999983955272975,
   1999999999999999998657019999999999999999973080199999999999999999467401999999999999999989598019999999999999999799410199999999999999996179601999999999999999928118019999999999999998663550199999999999999975441801999999999999999553890019999999999999991987440199999999999999857680601999999999999997499692019999999999999956546160199999999999999252808001999999999999987286492,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999993019999999999999999999840199999999999999999996601999999999999999999927019999999999999999998460199999999999999999967901999999999999999999339,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999]]

theorem exactFB : check gridFB 287133995 3 (19587) = true := by
  decide +kernel
#print axioms exactFB

def gridDB : List (List ℕ) :=
  [[
   2259424272930303020725022708551071519841715890228174385265603260809002292041384463225451400023017009069668632166930231067823528835862150702318932062239748871110023264242089914614019860233311985765494770482802338987764115067039676023440004495853788173560234813436950971279016302351370058594358798114023536922509256961398830235508997430673491328202355556618131471516524,
   2047136670282458668114020598584081097870538660207288829607682057823802086181717283857631207020996916594361488682990211336893963746948074602127162447104966502735021410194023290191157210215488563106166323580202168705851388822719913021824239720262599500050219598339987780065918902209327354807876730937022223991895095173564330223514271229422460863502247502510592181013260,
   1910279179173142033157019144986104022644422600191931422516168486547701924732548840256929027019307571025219258192030193738827946557809695401944623239757220425375019524558243622110331150196087648967082994721201969872263484845931232019794267232371272620660198951999707205204563102000128788242885693886020112264231048611722180202278292280092942968202034765098552591804640,
   1909523362555291832561019068651882470953165050190443744746147331007801902269196607179722371019003896306346322841890189882789012927963962801897612860484325272018018967729645300097593370189633595009604652239401896328674071515638660018967768846014868832030189770500312093168338901899135907973292225605019010907213927443907290190358860164520795425001906646542123164700548,
   1962606036873984558145019595283823081954543190195634720857158029175001953072969961610982799019497176393478434847850194629472367692193614401942819267312232695320019393078425281053010660193577852657648763906001932250864851885843566019287458197971171393470192528570531701237412201921894106598447788228019185957853717064355280191541657078880767846701912383236237668564754,
   1994373884385309807337019933358312084519956560199218762575499959451201990923927673926664878019895397688840438580900198803063601058621991701986392555469100884091019846221804860690852110198271687927690386892601980674823538873447433019784950763601915086700197617767859801844745501973723732738391016495019711354832210173635110196841639219221580489101965571209640702500408,
   2000751875655336618535020006991915916396890870200062227835546082514802000517323623071104993020003802127712231605950200020653371497308286301999991585884637621264019997303936675332720780199941772461005715342501999048112638907217102019986158865168965174020199811520369909828444201997540089699282653162019968844830152010229060199614228559477876659601995307418754335640039,
   2000326387765065844398020003638719113903916600200040348474072445652602000444927861476515438020004877965373089648020200053156471213033835202000575569331751539682020006189941044756132060200066085287104164342702000699972782815874993020007349775154275970930200076427077265438987102000786020361709536514020007981431455890986170200079829120019934753202000783839523006345584,
   2000029357314899522754020000353893353302678650200004244922333782206302000050667946312121160020000601844288828089890200007114420326878930302000083697563727857097020000979971563738740480200011419493453077217402000132438410043878941020001528661327685217210200017560233399201247002000200750674989922541020002283870494204143390200025855139794188429702000291238505385028957,
   2000000685026592556794020000009106161968056280200000120087869861282702000001571738660748940020000020423726230950230200000263571430466612802000003379002895075820020000043043700512025050200000544945878901477302000006858064628097665020000085807861005667500200001067566808125131602000013208817350005986020000162549653925540990200001989794873280381202000024231072134488073,
   2000000000036098378502020000000008741651708600200000000229184357692602000000004566839010550020000000080842541690380200000001337123974200002000000021140892204577020000000323473395552610200000004825422730393902000000070519092232004020000001012963801610140200000014336211306017002000000200263424092592020000002764963371925350200000037771524770849102000000510977536502345,
   1999999999967292927775019999999999540594894710199999999993620654776601999999999912473851871019999999998814326663580199999999984156681455301999999999791436994775019999999997299733725050199999999965695962987301999999999573795588245019999999994846565781350199999999939820747572301999999999330079503939019999999993063804141130199999999936858554262601999999999580250545506,
   1999999999999964319086019999999999999411331920199999999999990385466101999999999999844530215019999999999997510825180199999999999960537686401999999999999380491108019999999999990369165010199999999999851735232501999999999997739692127019999999999965877450280199999999999489921037901999999999992450457759019999999999889378021460199999999998395527297501999999999976969451515,
   1999999999999999997308019999999999999999946740199999999999999998959801999999999999999979941019999999999999999617960199999999999999992811801999999999999999866355019999999999999997544180199999999999999955389001999999999999999198744019999999999999985768060199999999999999749969201999999999999995654616019999999999999925280800199999999999998728649201999999999999978591657,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999960199999999999999999999301999999999999999999984019999999999999999999660199999999999999999992701999999999999999999846019999999999999999996790199999999999999999933901999999999999999998657,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2258644185590488864516022701093608165050366930228103579801419558885802291374227231911616433023010776886701786017960231010181492675894054102318405098979013666258023259491459949932940900233269890717500827605402338622893949793653309023436933709988245203290234788652670178916118402351182619796520039347023535661011865680867480235502571001975586993902355554543344067796160,
   2046300555546006219466020590002262546499666120207201093124447712490302085288220837047849304020987852356431980290870211245293011300918919602126240314100217796464021400947109745411246140215396203067445999409602167787055963862469964021815137400397256070470219508551353569443068802208445598878891653719022215373298853176416990223430447442340789038302246691557936200681363,
   1910018867252099800673019141988559334172661810191897448964576203943701924352489252995649665019303365801624642208490193692736764007775975601944122230211385265759019519152323849065045850196029705780032991765501969254963759267606021019787727579412735094350198883079794407595617801999406014115829617024020104719559701031056700202199886229279154437302033953754865724825190,
   1909708061096555810243019070355507918647785350190459154639840699695901902405088448135918594019005053685617852203490189892153711660962264701897682502905467683864018968167261574344514940189635200639026402342801896315266653544667519018967323357972357750750189762773046250279188801899024438539562299507019009437058699447888470190340482798765572856901906424948694798043580,
   1962807305229074174937019597368869212563843380195656230588643043639701953293916019061685599019499435883378252179710194652472727524800608401943052274850570259166019395427020395577328180193601398675234138784301932485577937596253419019289783454475678301760192551451542255628027401922117591084306509691019188122589640560627350191562428073140675641201912580370933284492376,
   1994439307983674818984019934084007937244778530199226770862727986441901991011869169330451366019896358869890959183620198813521577663781136401986505843271577391466019847443781781158150280198284813829141904495701980815238996924230966019786446812473308021710197633643807299072093101973891538641072912366019713121488481279776720196860164741030393517901965764696406133311143,
   2000754614121814848295020007034172235672327930200062823451326890157302000525273897608948769020003904407999664871620200021934273448025536602000007297996637656282019997493487977979325990199944027914142327761901999074637702472616634019986467659285035065940199815083153172601056201997580867485868252801019969308165806681888950199619458152063132566601995366080484027083011,
   2000323970038558340662020003613039990531962050200040078310595353317802000442115544351064503020004849041249509745910200052863136033507075002000572643829388871378020006161359703079839260200065813347071246192802000697476451863651596020007328026723097593600200076253100395707638102000784845460013908894020007976800789003702730200079870499046186826202000785314010066600435,
   2000028988683104945840020000349566221124118800200004194400522976792402000050081232264418202020000595067342530904410200007036565447668921602000082808038089119662020000969864617437570880200011305303342031678202000131155692809858924020001514337443059021200200017401255806441819402000198997379908114784020002264661982119630430200025646162544008904302000288981763797163560,
   2000000671950648688958020000008937240753073610200000117921286271560702000001544141632169880020000020074549018198350200000259181931222838302000003324169157048232020000042362909822284760200000536544061794551502000006754983202471108020000084550435388939960200001052315049767409302000013024855157223029020000160342979927984940200001963469572924617202000023918713531670517,
   1999999999995621297300020000000008028222792060200000000217423840647902000000004381453241445020000000078014237650480200000001295057716720302000000020528034736786020000000314698859516830200000004701670676250302000000068796791318076020000000989278359041820200000014014006473770902000000195924003485091020000002707062687229480200000037005682747956602000000500931164663458,
   1999999999968038083715019999999999550726037730199999999993756471982501999999999914266883582019999999998837597866610199999999984452909700701999999999795122996032019999999997344344824750199999999966217024740101999999999579591435066019999999994906421413400199999999940362061497301999999999333597552318019999999993058475096840199999999936063531424701999999999559791503546,
   1999999999999965502810019999999999999430476760199999999999990691926901999999999999849385828019999999999997586976290199999999999961719859601999999999999398657126019999999999990645479580199999999999855895236301999999999997801678656019999999999966791494350199999999999503257409801999999999992642953731019999999999892125945720199999999998434310110201999999999977510374075,
   1999999999999999997429019999999999999999949080199999999999999999004801999999999999999980793019999999999999999633880199999999999999993105801999999999999999871721019999999999999997640950199999999999999957114301999999999999999229155019999999999999986298120199999999999999759106501999999999999995810419019999999999999927908940199999999999998772511001999999999999979315994,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999985019999999999999999999680199999999999999999993101999999999999999999854019999999999999999996940199999999999999999937001999999999999999998718,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2257861931164167274880022693612193460702143550228032512915114684765202290704246964997028499023004514500505333963330230952218967360521222202317874760096721490626023254705515254695392900233227428520157772889702338254228960028012779023433823917042260575420234763469540192178522702350991123364181602437023534358437389998955850235495730732877916741702355548319025517079481,
   2045466010153414825412020581434277389230929620207113475212205967327902084395701753719276013020978795711443637731590211153745316454188374502125318479452338689701021391700774710184401960215303824261844247457302166867823659885509054021806028196387535678460219418668631643286006102207562650103962039086022206740273751884517770223346454699418102052102245878673849433276608,
   1909761161082422542980019139017498289243879760191863743241691418479101923975124556216454910019299187554229218387850193646914181573434213501943623880311441884341019513772586642530288090195972018756088268936201968640153699065980553019781211950028263107540198814389862461149354301998685422213713889311020097195387536517121880202121670508990986521302033144154085164111561,
   1909893647448305430594019072069287947395694990190474678993003309095601902542254695300620522019006225105263168362910189901671670123272391901897753804492110814901018968622705834072754720189636996522139415050401896303876647846102936018966899134480384573050189755268650626495869201898915292310864185499019007990993844635343610190322353963327741912101906205906411453198266,
   1963008070705737096740019599449280391366279620195677698571317773894401953514497342448113061019501692321674259297860194675449212532061588701943285116853087478877019397774759302302741910193624944776566120970701932720384639491442489019292110635262557110410192574362244968482158901922341482249566977017019190292537772196677450191583263067627750772501912778268048466455024,
   1994504268682895928727019934804823397770097800199234727959870484871101991099276531610666477019897314507238524816010198823922330803977705001986618543734442934824019848659765769653392950198297878960418659760201980955042281070255650019787936738096556339750197649458976745745214801974058746361348433489019714882312832862859040196878634013315733069001965957647363923831297,
   2000757261601494688400020007075363638835257890200063406732543783436302000533082626720022514020004005077579353606890200023196987080902177602000022806184264595441019997680768130572576160199946258231931957355501999100886251102524352019986773428895194806820199818613037721701426801997621289345905906975019969767671000026138380199624646734757992801201995424305399436159851,
   2000321562766065925902020003587456543105716220200039808974702486317002000439309743290400809020004820159344857954080200052569933232295745002000569716076668814437020006132712617171799620200065540234714914712102000694962349377353681020007306030363261124720200076075837693126537702000783628523093042349020007971646266000679370200079905481596614341202000786711677582651769,
   2000028624038783761110020000345284364486069850200004144389455696536302000049500241384097410020000588354085361517500200006959414233529575902000081926228322352820020000959841603818633410200011192018473173294602000129882649079271520020001500115888272828260200017243348550809210902000197255137804531660020002245565927376964990200025438309398651159802000286736015944542302,
   2000000659099412667005020000008771141166051630200000115789890840002802000001516980497741707020000019730736139648760200000254858024530407402000003270132390096629020000041691742291871230200000528257725615778102000006653279124427409020000083309337795393840200001037255684396391302000012843146226331661020000158162535678733390200001937447746308840602000023609844464228376,
   1999999999956773550813020000000007339582721140200000000206030940780102000000004201406517739020000000075262117950590200000001254062032766602000000019930018627607020000000306127568226910200000004580671021228402000000067111381137244020000000966082623886210200000013698243595651302000000191668600018540020000002650248836731790200000036253790070699902000000491062485036140,
   1999999999968767787209019999999999560656041280199999999993889722448101999999999916027913037019999999998860481183790199999999984744603724501999999999798758566317019999999997388435903630199999999966733405935801999999999585357399359019999999994966338243920199999999940910560635801999999999337298040497019999999993056736018980199999999935331563293101999999999540368900193,
   1999999999999966648772019999999999999449023650199999999999990989019701999999999999854096226019999999999997660900250199999999999962868238201999999999999416315836019999999999990914260930199999999999859944600901999999999997862058342019999999999967682467740199999999999516266423301999999999992830861174019999999999894810371080199999999998472225993001999999999978039630922,
   1999999999999999997544019999999999999999951330199999999999999999047901999999999999999981609019999999999999999649160199999999999999993388201999999999999999876877019999999999999997734030199999999999999958774901999999999999999258448019999999999999986809080199999999999999767921101999999999999995960827019999999999999930447880199999999999998814914401999999999999980016738,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999301999999999999999999986019999999999999999999690199999999999999999993401999999999999999999861019999999999999999997090199999999999999999939901999999999999999998777,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2257077525140262062261022686106976798525178840227961186036728353600302290031457238386700774022998222038775397500280230893937141491345969502317341056523037758164023249884354905158623640233184600055909631180102337881776832857819664023430675182040197836510234737888088780577857502350795573317705441041023533014813211616186860235488476767283694161102355537945306802748291,
   2044633046071099022535020572880253341055648130207025977222880033798202083504174237563580037020969746807589669260550211062252415304149343902124396958985289343750021382455180225348181910215211428339129122993002165948171178542420924021796912276368302358730219328693505131287159702206678525236914433405022198092985595992010540223262294631782267205902245063874278849433068,
   1909506057388740855698019136072896353670879190191830305188809737929901923600454068941914458019295036285629266955410193601360322178112916601943128192279340792980019508419064318350118830195914588320416490485001968027838579794155017019774720407181591748710198745930642084174733001997967020837504262790020089691807262053868390202043646140169024063202032336307321125649341,
   1910080113172726244570019073793136908043467640190490316941701105688201902680686690519244790019007410479094501610770189911342036413253030701897826756887152400299018969095896762155641220189638981874743780541001896294496566812916872018966496104852025141490189747986466628435619701898808463246657885977019006568965020479305260190304473181272820236101905989411224516489629,
   1963208330910031368929019601525028318491192430195699124477587854971901953734710203190762276019503945666522249741920194698401358736451474001943517788229023506602019400121586667883245750193648490365312071354001932955278581096987094019294439672647177646190192597301926343577288001922565772622560298225019192467620368485139880191604161258454090351701912976919321923036084,
   1994568768196154856245019935520774866291532580199242634021332564348101991186151184965152952019898264613678702111820198834265971421431514801986730657771005660193019849869763735847099850198310883365761480085201981094233559225335363019789420539152177185000197665213322510538858001974225355095205724297019716637293529264397310196897046879758921867401966150060543295798449,
   2000759819080263229580020007115500881665208000200063977795756176620502000540751065281103352020004104149873898589930200024441655043651709002000038111953686070810019997865792931988009430199948463578986691037501999126859988090087621019987076191497314735550199822110201953077368901997661357083556188911019970223363819581329520199629794487176229200201995482095265331005292,
   2000319165993731914483020003561969481965341790200039540476390192388802000436510591486261413020004791321368629841240200052276884152448403302000566786334373992750020006104002918034129850200065265987076687375702000692430908045762842020007283791072802275000200075895346313267799302000782370198594970850020007965975163719074640200079934148787330254802000788033423024192632,
   2000028263347411332928020000341047410613358740200004094885149215875902000048924931613022853020000581704078967431690200006882962184096121802000081052089039760838020000949902074967979920200011079634546739584902000128619239082246497020001485996314796815480200017086508834790810002000195523929828918883020002226582258163759600200025231581091746982902000284501286836748404,
   2000000646469444350956020000008607821301063460200000113693176660405102000001490249168225782020000019392214950909500200000250598849682255102000003216882466238691020000041030079563785600200000520085496811426102000006552936565380633020000082084387119194380200001022386654945090502000012663667367290406020000156008061772582240200001911726515126940402000023304433265939684,
   1999999999919508502155020000000006675068322790200000000194996374223502000000004026570669079020000000072584435238370200000001214113373948002000000019346529903438020000000297755377186350200000004462369572616902000000065462159420384020000000943367573566360200000013388807706469002000000187495760465798020000002594503592546630200000035515619824054302000000481368693548957,
   1999999999969482317244019999999999570388293840199999999994020445842901999999999917757381794019999999998882981166890199999999985031804392101999999999802343963590019999999997432006341520199999999967245042041101999999999591091856045019999999995026284410070199999999941465686780501999999999341171814704019999999993058443352830199999999934660471496201999999999521950522552,
   1999999999999967758126019999999999999466990460199999999999991277017801999999999999858665545019999999999997732658940199999999999963983737801999999999999433480627019999999999991175702530199999999999863886087901999999999997920870113019999999999968550911960199999999999528955506601999999999993014280474019999999999897432632470199999999998509292382801999999999978557445240,
   1999999999999999997655019999999999999999953480199999999999999999089201999999999999999982392019999999999999999663820199999999999999993659301999999999999999881833019999999999999997823540199999999999999960373301999999999999999286663019999999999999987301600199999999999999776423901999999999999996106021019999999999999932900560199999999999998855906001999999999999980694624,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999986019999999999999999999710199999999999999999993801999999999999999999868019999999999999999997230199999999999999999942701999999999999999998833,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2256290983041112495227022678578107964775257290227889600600829447887102289355871678876521006022991899629770204298360230835337209791272330902316803999253990235936023245028078678833334710233141406214597568943902337505545332743704216023427487570809474559040234711908851988396362202350595973762135729709023531630167573182882860235480809257793710525802355523422406226429987,
   2043801675209913028713020564340317597410585770206938600503598721417102082613652448723812993020960705792675332659090210970815840576982736202123475768494698473006021373210488104868031450215119016947387090039402165028115210727695929021787789808428939666610219238627657339787476102205793241039720024912022189431600335620659410223177968872652824404402244247175198642080743,
   1909253552842575702942019133154728430980131870191797134641321986182701923228477048656476455019290911997784343429580193556075302202514792101942635168270255020400019503091788515298617990195857414891365449851201967418023608765482727019768253013158249860550198677702857301445962801997250818222584981635020082208910947021817360201965814137606175564702031530225625086074167,
   1910267449842272101509019075526969220127341210190506067622326256685101902820375775107607497019008609720879265255840189921163957772550298501897901351720733248445018969586752871262731580189641155910507065617101896287118897200077932018966114198101113030530189740925832247837959101898703945268127235039019005170917461744100950190286839971056562346501905775459035652445913,
   1963408083476657995483019603596084988191194090195720507982856455291801953954550903025223474019506195876382178987540194721328705186937509201943750283917466976393019402467447450574614590193672034847958311616501933190253412871276526019296770499198783888840192620269875240063637201922790454753052416952019194647759876305199090191625121843368587038201913176316505803176554,
   1994632808240729262396019936231878798746257270199250489202232328176401991272494562344169002019899209202111349633440198844552611673003107301986842186308462534388019851073782745809086650198323827091149402372701981232813018399979568019790898214528330681430197680906801198612352401974391364062510793146019718386419087652666900196915403186697145998601966341934001156303287,
   2000762287538063604497020007154594659935718980200064536756924428704502000548280462262432102020004201638248484790430200025668419435071359402000053216805926379614019998048578134112572870199950644119503482023101999152560613231117213019987375964561920055130199825574824076504288801997701072502100544899019970675262355003075230199634901589072395090401995539451849184346091,
   2000316779766177037933020003536579499630866330200039272825448855865102000433718219776617985020004762529003698849030200051984009838789441102000563854859976468269020006075233700235751920200064990640800471821302000689882556253727544020007261313803543436450200075711682919472417402000781071128967285584020007959794704506927550200079956581168388727602000789280138032810403,
   2000027906574651283937020000336854988514605630200004045883636953546902000048355261029264669020000575116886009746080200006807204804558495502000080185574850934038020000940045582226610870200010968147246820302202000127365422784095507020001471978370244046830200016930733808354022202000193803736446881018020002207710894035996870200025025978250666398802000282277600200829086,
   2000000634057349414838020000008447239790791900200000111630643108842502000001463941627074464020000019058913641840540200000246403555465901202000003164409364618712020000040377804478892280200000512026015095841502000006453939842239392020000080875403832839190200001007705921268137702000012486395569127908020000153879300671569400200001886303020213463802000023002448462825559,
   1999999999883780624020020000000006034031478130200000000184311058926102000000003856820200585020000000069979477260440200000001175188647774302000000018777260456448020000000289578216684740200000004346713082836802000000063848435741153020000000921124332667430200000013085585654856802000000183404053777031020000002539808995807360200000034790948330775502000000471847024795508,
   1999999999970181948911019999999999579926143700199999999994148681475501999999999919455729145019999999998905102373420199999999985314553144101999999999805879460267019999999997475055801240199999999967751873473101999999999596793261077019999999995086229317250199999999942026900922601999999999345210004274019999999993063457629500199999999934048135556301999999999504504964977,
   1999999999999968831992019999999999999484394510199999999999991556186801999999999999863097809019999999999997802312640199999999999965067250801999999999999450164557019999999999991429993250199999999999867722395401999999999997978152030019999999999969397356930199999999999541331935901999999999993193310071019999999999899994040390199999999998545526418601999999999979064036724,
   1999999999999999997761019999999999999999955540199999999999999999128701999999999999999983143019999999999999999677880199999999999999993919701999999999999999886595019999999999999997909630199999999999999961911501999999999999999313839019999999999999987776340199999999999999784625601999999999999996246173019999999999999935269780199999999999998895530801999999999999981350369,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999401999999999999999999987019999999999999999999720199999999999999999994101999999999999999999874019999999999999999997360199999999999999999945401999999999999999998887,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2255502320422064795308022671025737136268020270227817758046477792233302288677503963788235296022985547402306636351810230776420373072216882102316263599351170753735023240136787051768165260233097847893435607940302337125542301306796891023424261149978757703220234685532374119967086902350392328887085994035023530204529577521900530235472728365702132642802355504750629401984817,
   2042971909424925366162020555814596831645907890206851346396668473535402081724150503489937696020951672814114660379570210879437121592808564502122554923747496042593021363966859931999665630215026591732983249235902164107672436170677479021778660960609174167270219148472771709433677302204906814282068326019022180756284062057056270223093479057298656953602243428592609809086777,
   1909003644062556261235019130262968864401176450191764231428732005772201922859192691461699471019286814692018585713270193511059231495179104201942144810372657269902019497790790195564966510195800498880464958097101966810713925042076430019761809829565136072150198609707225436843627701996536822538653953873020074746790021839348290201888175509931025948502030725919989586283879,
   1910455649039883895038019077270699374206305690190521930171621796859101902961313290109984253019009822744342734930910189931136580613691673801897977580610519200876018970095192506718633330189643517840993074997201896281736100411628876018965753342945081753370189734086082089465428901898601732258451322045019003796795983100114270190269453846549878986901905564045697038424375,
   1963607326068902748140019605662422688391513740195741848765521199890001954174015773986792468019508442910018174142440194744230793960797632201943982598887392125109019404812286900780753790193695577633817481046501933425302812298266007019299103047741614107700192643265382885580975401923015521212394141563019196832878934586661150191646144021775540202401913376451365899128289,
   1994696390537897196347019936938151705802281020199258293658390281122801991358308105340388632019900148285539485830830198854782364918649696001986953130287782724646019852271830020841834240198336710184288123276201981370780864588330037019792369763319726813680197696539371641188800301974556772506909781759019720129678277123974740196933702783115390490601966533265822027719920,
   2000764667948900952452020007192655609432177870200065083731409554221802000555672060719669073020004297556010744882430200026877421803074919302000068122236840413741019998229139441516684080199952800017260171656001999177989822777121442019987672765531648131210199829007082109424064201997740437403872394996019971123384697303859020199639968220333532248201995596376921084030834,
   2000314404126516061667020003511287270980952410200039006031464801969002000430932756665758074020004733783906525858730200051691331040082344302000560921907659812722020006046408022134756300200064714232134774773202000687317718103757565020007238603461300860110200075524903684793046302000779731951474831476020007953112056378160150200079972858725067160802000790452708431630763,
   2000027553686355931717020000332706728990872290200003997380968609901402000047791187849065712020000568592070189646950200006732137606003639702000079326640367138171020000930271676242947870200010857552241986795402000126121159892735098020001458061698456747410200016776020569935877702000192094537451096730020002188951746043711500200024821501397911184802000280064978496588815,
   2000000621859778842456020000008289355800880850200000109601795781078502000001438051929745647020000018730761229141840200000242271300084424602000003112703170678331020000039734801067375500200000504077933365345402000006356273416562559020000079682209979171800200000993211460069966802000012311307999346479020000151775996700705690200001861174421523343302000022703858773233116,
   1999999999849545475854020000000005415838824990200000000173966110814702000000003692032243897020000000067445566243750200000001137265209911202000000018221907948498020000000281592090616730200000004233649235055602000000062269531342288020000000899344170857930200000012788466078612602000000179392070789867020000002486147353289930200000034079555112431202000000462494751588964,
   1999999999970866953430019999999999589272898940199999999994274468288901999999999921123391982019999999998926849364140199999999985592891953101999999999809365342502019999999997517584217370199999999968253845429101999999999602460148949019999999995146143603180199999999942593682744601999999999349404014619019999999993071643369650199999999933492491589501999999999488001611744,
   1999999999999969871457019999999999999501252680199999999999991826785101999999999999867396933019999999999997869920030199999999999966119646701999999999999466380362019999999999991677317400199999999999871456159001999999999998033941308019999999999970222321240199999999999553402838701999999999993368046486019999999999902495881230199999999998580944945601999999999979559621608,
   1999999999999999997862019999999999999999957510199999999999999999166601999999999999999983862019999999999999999691370199999999999999994169601999999999999999891171019999999999999997992410199999999999999963391901999999999999999340012019999999999999988233900199999999999999792536401999999999999996381453019999999999999937558270199999999999998933832701999999999999981984665,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999401999999999999999999988019999999999999999999740199999999999999999994401999999999999999999880019999999999999999997490199999999999999999948001999999999999999998938,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2254711552871062951577022663450014876402473790227745659817185822737002287996367820603200694022979165485756764129290230717187838202663578702315719867941435205126023235210581195815721840233053925996986141969402336741775657114220827023420995986976137238310234658759207724728746102350184642966623924125023528737929186827733730235464234260992061437302355481930369247088335,
   2042143760515195383516020547303217192511281220206764216239545574603802080835682473995957481020942648018927199428460210788117784230970447702121634440481547148724021354724457055461660890214934154340521650721902163186859523027179948021769525900894903787270219058230531772865109402204019261740940957543022172067203003488886230223008826822995633263002242608142539735409851,
   1908756327614638949372019127397591438869257940191731595374674605849101922492600132233059579019282744369022038039410193466312213383122440801941657120608398947194019492516099645257954900195743840692428932430201966205914599425358729019755390917330115549490198541944457106204177201995825041889620002328020067305535276624571900201810731259591391463402029923401348037018854,
   1910644702359207292422019079024241934185900440190537903726706192347401903103490576556449372019011049463170721882820189941259050547632588701898055435161982755000018970621133849359883840189646066875690608048301896278340612787871544018965413467807809603820189727466547399046462701898501818063076494489019002446544981745908180190252314317063845542101905355167011600278036,
   1963806056378577144126019607724014000230218530195763146506970994852301954393101178394026118019510686726498532456860194767107170165321676101944214728137693697884019407156050561587557520193719118135035766156601933660420483978946296019301437251356008170650192666287742889248429001923240964593669929769019199022900375981961650191667226994753151534601913577315681848315063,
   1994759516812841931868019937639610151851209190199266047546318767230101991443593264079147721019901081877068158845770198864955345709892829801987063490663591022386019853463912936313517890198349532694598437793201981508137322654894795019793835184826529389340197712110994885095982601974721579695730759905019721867060117798263910196951945520638309147201966724054117976890101,
   2000766961280848645026020007229694305972593410200065618833972966733602000562927097786207739020004391916410626627830200028068803142766948502000082829737088026538019998407492511130864420199954931435611558511901999203149309388823861019987966611820710681200199832407153870832799601997779453590188716059019971567748938097338910199644994560970922823901995652872253643982703,
   2000312039116374315126020003486093453430853310200038740103822193697602000428154328344301813020004705087707368232150200051398868211189144402000557987728341158179020006017528906100748370200064436796934912991202000684736813437662935020007215664906092543480200075335064293946722102000778353298217533350020007945934333169193040200079983060879167632702000791552014235189037,
   2000027204648566699614020000328602264644000680200003949373210300579002000047232670428765900020000562129196274415260200006657756105752356602000078475240205543158020000920579907024639830200010747845185914130402000124886409866031998020001444245939591753440200016622366167424007202000190396311972444825020002170304716855763540200024618150952499272802000277863442931792788,
   2000000609873428427157020000008134129024327330200000107606146430379402000001412574203021178020000018407687548976880200000238201251077738302000003061754075329468020000039100954540207340200000496239917612110602000006259921893713038020000078504629163354680200000978901264832342602000012138382003316132020000149697896043576560200001836337898109945802000022408633107897279,
   1999999999816759681430020000000004819871465560200000000163952840023602000000003532086509013020000000064981058286310200000001100320856547302000000017680175716413020000000273793075316950200000004123126628984002000000060724778964016020000000878018500835110200000012497339380315002000000175458423942570020000002433501234069680200000033381222850792902000000453309184520417,
   1999999999971537598170019999999999598431827400199999999994397844855501999999999922760804677019999999998948226700600199999999985866863281301999999999812801909490019999999997559591785350199999999968750907722201999999999608091130256019999999995205999102790199999999943165530124801999999999353745520326019999999993082868989100199999999932991531030601999999999472410620046,
   1999999999999970877577019999999999999517581320199999999999992089063901999999999999871566728019999999999997935538240199999999999967141772801999999999999482140462019999999999991917854900199999999999875089953401999999999998088274330019999999999971026312350199999999999565175195801999999999993538584354019999999999904939417690199999999998615564518801999999999980044412702,
   1999999999999999997958019999999999999999959390199999999999999999202901999999999999999984551019999999999999999704320199999999999999994409601999999999999999895567019999999999999998072010199999999999999964816601999999999999999365219019999999999999988674880199999999999999800166201999999999999996512024019999999999999939768690199999999999998970854001999999999999982598187,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999988019999999999999999999750199999999999999999994601999999999999999999886019999999999999999997610199999999999999999950401999999999999999998987,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2253918696008238867780022655851092131175923370227673307360880152185302287312477026594918192022972754010044366830800230657640818075063646502315172816216601849470023230249562975880241500233009641437135257481902336354253395462512142023417692150027278082050234631589913582055704902349972920359153875084023527230397221842010200235455327122330851413602355454962105972409284,
   2041317240223551682034020538806304301660179160206677211364808529631702079948262387918654589020933631553734766075990210696859350895454479902120714334405287092190021345483440585618368040214841706412805693205302162265693127471790206021760384797214031153810218967902621112431462502203130600200185547863022163364523520740382240222924013808984220763102241785841041774780773,
   1908511600012327634752019124558569383041119030191699226296933654738501922128698444778324810019278701028851991700470193421834344682657266801941172100932791053033019487267746474929874380195687440725157684471601965603630634448654220019748996336701637450770198474415256210377751901995115484313502195601020059885236859877806790201733482382838077030002029122680574526414577,
   1910834601404809441964019080787511539632658680190553987425097820732901903246898975719486574019012289791012240164060189951530512411254802301898134906968684340284018971164494918389790150189648802222042209951001896276924845892648876018965094500822467028150189721066556091259327401898404196489988929670019001120108440037606930190235420887374798493001905148818733249053534,
   1964004272125958598018019609780831797589363040195784400891582753440501954611803508831245188019512927285195708687220194789957381939395731301944446666697220640761019409498684269284295200193742655766600003225201933895600159721530368019303773043379502020990192689336251254527178501923466777511845426684019201217747228526080690191688369965071904723001913778901247334096858,
   1994822188794557195260019938336270754004517260199273751023211438013001991528351497108939700019902009989903318204170198875071669778298241201987173268404051316125019854650039020490749800198362294673204666762901981644882636221085110019795294478553257142950197727621634182269592101974885784919885051411019723598553879909112420196970131253522029234301966914297028543567166,
   2000769168496054770457020007265721265431291980200066142178776254779502000570046804665844277020004484732640264111920200029242703894558188402000097340792108835461019998583652951926931850199957038537485514689401999228040762090163964019988257520814360851980199835775216975217480301997818122861282107749019972008373168847355780199649980791111886384601995708939621915577165,
   2000309684775904135042020003460998687109550240200038475051704921237102000425383058709153370020004676442010488318310200051106641515225954402000555052569693225270020005988599338737164260200064158370665226087502000682140257858235700020007192502952346809350200075142219945277334602000776935796148349674020007938268594697152150200079987266490337513902000792578929659526671,
   2000026859427514502061020000324541229884645290200003901856444686564802000046679667266684665020000555727830122954930200006584055827690754502000077631328993391617020000910969823989706310200010639021717996006002000123661131919071002020001430530730205140920200016469767599129009602000188709038491041254020002151769700883703730200024415927231340035502000275673013477280514,
   2000000598095038275578020000007981519675914440200000105643212905734202000001387502644329174020000018089623249631820200000234192585244167902000003011552374129538020000038476151280628040200000488510646838024902000006164870022009707020000077342486544803080200000964773345741248402000011967595103659292020000147644746737816920200001811790648101470902000022116740569981813,
   1999999999785380906834020000000004245524679090200000000154262747184702000000003376865236878020000000062584342757280200000001064333816874202000000017151772678573020000000266177318410440200000004015094766856502000000059213522674583020000000857138876294310200000012212097703208102000000171601746990225020000002381853466211170200000032695737349584102000000444287671521050,
   1999999999972194146673019999999999607406156660199999999994518849373001999999999924368398969019999999998969238942850199999999986136510038701999999999816189472791019999999997601078950850199999999969243014619401999999999613684889327019999999995265768814010199999999943741958652401999999999358226458419019999999993097006706370199999999932543299383601999999999457702903301,
   1999999999999971851376019999999999999533396350199999999999992343267201999999999999875610900019999999999997999222920199999999999968134454801999999999999497456969019999999999992151781330199999999999878626293201999999999998141186663019999999999971809826790199999999999576655844601999999999993705016457019999999999907325889050199999999998649401406401999999999980518619424,
   1999999999999999998051019999999999999999961200199999999999999999237601999999999999999985212019999999999999999716730199999999999999994640001999999999999999899792019999999999999998148560199999999999999966187501999999999999999389493019999999999999989099880199999999999999807524801999999999999996638044019999999999999941903590199999999999999006635901999999999999983191586,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999970199999999999999999999501999999999999999999989019999999999999999999760199999999999999999994901999999999999999999891019999999999999999997720199999999999999999952701999999999999999999034,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2253123765485501854808022648229120225190461220227600702129863032281202286625845408460357721022966313105641438862350230597780531573081557902314622455433147924541023225253834947146976010232964995133067858839502335962983588158974994023414349708153550417470234604025060685863586602349757165507297058304023525681965361005408480235446007137065191144802355423846407068383289,
   2040492360236372450970020530323983251172452750206590333100130616542302079061904228177945552020924623564758215480920210605663340480443434002119794621197357655360021336243971390673256780214749249590798610376002161344189893290864857021751237817432302046560218877490723317942643402202240846450089760031022154648412103007099830222839041656427073348302240961704194830922263,
   1908269457716895006685019121745875371323853120191667124007460316244801921767486641997489198019274684670934342491400193377625715710387641901940689753234686935282019482045759620119746080195631299369740407920401965003866964371820856019742626147248373072320198407120319928494307301994408157782331259812020052485984277184678250201656429869708836318702028323768483629530411,
   1911025337792394653052019082560422908079138010190570180404739366716301903391529829369863654019013543641482167644030189961950110294815679501898215987612553238651018971725193574231132210189651723085472916295201896277481186800713742018964796369834366422610189714885432777756081201898308861309987764647018999817429928125432190190218773057749518895201904944996567118710163,
   1964201971059729753326019611832849246617119780195805611606718024394801954830119188129989009019515164545786291351810194812780980454969998801944678409624808583155019411840134153872545590193766189946344653883201934130835598630357599019306110357407909318670192712410206391955917601923692952603913754257019203417342717284336200191709572137212828827201913981199870285432796,
   1994884408215752787353019939028150181093366240199281404246932751376301991612584271292164658019902932637350688439010198885131454023968341401987282464490750118560019855830215953371088430198374996172923073830801981781017067551561370019796747644207682041470197743071254979219404701975049387493768097685019725324149082888187270196988259838645891617501967103992720668125542,
   2000771290550748874490020007300746943765512070200066653879380990076402000577032406625800923020004576017833852812070200030399263942322009902000111656882097459065019998757636324603741240199959121485379149195401999252665866222780300019988545509868365184100199839111448826541544201997856447016233342098019972445275480121656660199654927090991622222701995764580803299446574,
   2000307341143801221572020003436003595036067060200038210884098483852202000422619069383386426020004647848394361416900200050814670825714485502000552116676166327830020005959622271103542420200063878988401291062502000679528462750972809020007169122369111557970200074946425352727650902000775480067091351841020007930121846919645660200079985553857409041502000793534323132510600,
   2000026517989620104726020000320523260940002760200003854826771100676102000046132137004961895020000549387538710846080200006511032302596329902000076794861372107579020000901440976017022350200010531077463952503602000122445285031345807020001416915703336035760200016318221814748233902000187032694847187247020002133346584404731530200024214830450600455302000273493708881989342,
   2000000586521392315357020000007831488486684740200000103712519090479702000001362831521070242020000017776499784210670200000230244488562338402000002962088466458997020000037860278835639530200000480888812968552702000006071102691877665020000076195608829081450200000950825729613153202000011798924999626397020000145616298670461490200001787529888675724902000021828150455099866,
   1999999999755367838837020000000003692207639550200000000144887519780002000000003226253152730020000000060253841706210200000001029282745675702000000016636413242831020000000258741037678700200000003909504039591402000000057735117702845020000000836696989922120200000011932634907355502000000167820694723907020000002331187133490830200000032022887496585602000000435427597428094,
   1999999999972836858676019999999999616199074080199999999994637519660101999999999925946603849019999999998989890647190199999999986401875544401999999999819528355678019999999997642046399460199999999969730124685701999999999619240181900019999999995325426864290199999999944322501153401999999999362839021756019999999993113932452150199999999932145894995801999999999443850114777,
   1999999999999972793849019999999999999548713220199999999999992589632601999999999999879533055019999999999998061028250199999999999969098497201999999999999512341694019999999999992379268050199999999999882067634701999999999998192713076019999999999972573350380199999999999587851480801999999999993867433748019999999999909656511530199999999998682471593301999999999980982447830,
   1999999999999999998139019999999999999999962920199999999999999999270901999999999999999985846019999999999999999728640199999999999999994861201999999999999999903850019999999999999998222150199999999999999967506701999999999999999412868019999999999999989509440199999999999999814621401999999999999996759665019999999999999943965450199999999999999041218401999999999999983765495,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999770199999999999999999995201999999999999999999897019999999999999999997830199999999999999999955001999999999999999999078,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2252326776986127481343022640584250857651130740227527845580773714114102285936486841950086814022959842903564682638750230537608203538688136302314068796911904579411023220223500352293385690232919988011242599022302335567974383300978394023410968731170138446990234576065226228990993902349537382937769427401023524092666139586022430235436274501215944948202355388583927289582769,
   2039669132183367717059020521856378601095227100206503582768252612119802078176621932638861492020915624197814226317950210514531268336007255902118875316506244593023021327006210092872801730214656785513584045825302160422366451476235274021742085129349149086990218786996521944452078102201350017286955459808022145919035363590143040222753912008366593657402240135748102938320954,
   1908029897137605107147019118959481525916728590191635288312391428854701921408963676044258583019270695294064964795030193333686410294381469201940210079336566894942019476850167341915842840195575417010457865258601964406628455177918011019736280407858874669950198340060338711437994701993703070202053071750020045107866389939856470201579574704012534840002027526675830219858495,
   1911216903149019043591019084342890837319475980190586481804022132696001903537374480031763578019014810928163900758430189972516987569347499901898298668664168139830018972303147521376633040189654828669418990103101896280001998385174287018964519002403814251800189708922498795225496201898215806256958773935018998538452606597289440190202370323970501855901904743696169804850206,
   1964399150956916999393019613880039805240943490195826778342719522906001955048044669349426404019517398468250967917660194835577519918410468801944909952009311112838019414180346639562698660193789720094958653873601934366120587193515947019308449127296390242830192735508909131758964101923919482529040550138019205621610265988027250191730832717385644980901914184203373075438252,
   1994946176812760601997019939715265152671988460199289007376007501588001991696293061696135672019903849832814644686100198895134816504047828001987391079918580152812019857004451565515367870198387637248250272440601981916540897440393679019798194681699724851250197758459824906458996401975212386755159864859019727043835494444214930197006331135504126953901967293139388618541648,
   2000773328395248955477020007334781737044875210200067154048748567751802000583885122990101133020004665785067528480500200031538622611591725602000125779481979186873019998929458141277459860199961180441355018331501999277026303400975407019988830596308480460030199842416026612279383801997894427852904397215019972878473960850343160199659833640945097081001995819797577457713619,
   2000305008257320907057020003411108783294958580200037947609791864198602000419862479736063007020004619308411883190290200050522975728729444902000549180289010352820020005930600618937737500200063598684832138405102000676901835305838479020007145527880264174140200074747734747820701002000773986727759926926020007921501042096089370200079978000719757631902000794419057304373294,
   2000026180301494459812020000316547995861242320200003808280305670511202000045590038431357761020000543107890154927190200006438681068458725202000075965792001345801020000891992911496148520200010424008036430707302000121238827953873136020001403400488589608590200016167725716321000402000185367258252228722020002115035245683746890200024014860727062173602000271325546687887817,
   2000000575149317806816020000007683996698454500200000101813594841332502000001338555169947634020000017468249403366760200000226356156113374602000002913352854701281020000037253225907512680200000473373120766604202000005978604934996894020000075063824259763740200000937056459820673702000011632349566462602020000143612303573173070200001763552856033297102000021542832251314312,
   1999999999726680163663020000000003159343138130200000000135819028554202000000003080137420202020000000057988009281250200000000995146716026602000000016133817215714020000000251480519940890200000003806305713130102000000056288930272944020000000816684671413050200000011658846546059902000000164113942692827020000002281485572152350200000031362465226093902000000426726383554567,
   1999999999973465990136019999999999624813726810199999999994753893153401999999999927495845459019999999999010186364100199999999986663003487901999999999822818892498019999999997682495046720199999999970212200631101999999999624755832873019999999995384948477970199999999944906707227801999999999367575652568019999999993133525780520199999999931797467856101999999999430824631525,
   1999999999999973705962019999999999999563546940199999999999992828390701999999999999883336703019999999999998121006960199999999999970034684001999999999999526806154019999999999992600482280199999999999885416376601999999999998242887555019999999999973317358420199999999999598768661601999999999994025925385019999999999911932478660199999999998714790785101999999999981436100652,
   1999999999999999998223019999999999999999964570199999999999999999302801999999999999999986453019999999999999999740060199999999999999995073501999999999999999907749019999999999999998292910199999999999999968775901999999999999999435377019999999999999989904110199999999999999821464901999999999999996877036019999999999999945956680199999999999999074639901999999999999984320530,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999501999999999999999999990019999999999999999999790199999999999999999995401999999999999999999902019999999999999999997930199999999999999999957101999999999999999999121,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2251527746224345795518022632916636098355894240227454739174549708090002285244415251497214613022953343535371987825960230477125064739101833702313511852037750137300023215158663118682231800232874621005366616583102335169234005053201851023407549289684127644430234547710995587357846202349313577261257262703023522462532948784201220235426129419472755912002355349175408636683564,
   2038847567637363513011020513403614377002182390206416961686955692238502077292429393815161157020906633598312100495020210423464646233930803402117956435949916347348021317770317064721019430214564315818326717621902159500239419819632459021732926900693540789610218696421700470074722902200458129512673037628022137176560035629972600222668626509682471503502239307988894842564631,
   1907792914631937009415019116199359418865893370191603719012068026986301921053128438489080284019266732896411102238360193290016505785518641201939733080994624640651019471680997227537457940195519794024785273135901963811919904571908624019729959176741254940280198273235996275529748401993000229412434234034020037750971414091451030201502917863313516327802026731413309282816581,
   1911409289113304149523019086134830207695410340190602890761810263578001903684424271237164543019016091564612002915390189983230286914005929301898382941683037322473018972898274311237098950189658118175356650279701896284479619605005527018964262325808965383480189703177072233493890401898125025028148584435018997283119229129300160190186212177361310988801904544913149604450592,
   1964595809622828179246019615922377222671822600195847900792907564748001955265576435755727344019519629012874478958280194858346557571734762201945141288969629846213019416519268445258045860193813245635992135116201934601448939369182701019310789287160507453200192758631662736326913501924146359968707754019019207830473498657899720191752150913546796062401914387903592718831670,
   1995007496325441043398019940397632438024672090199296560569610380640401991779479351484346115019904761589797090294650198905081876421242861401987499115695624002794019858172753836879899880198400217955351623408401982051454425097042948019799635591140348026280197773787313767899617901975374782065124800716019728757603129636529360197024345006197468541001967481735253916652064,
   2000775282973968711475020007367835981483711180200067642799240078396602000590606167133294475020004754047359249822240200032660918667798592202000139710061386080597019999099133865176365370199963215567037382985001999301123751467161919019989112797429935433730199845689127297499793901997932067167871975670019973307986697589054730199664700621398978434601995874591726226655515,
   2000302686152294337141020003386314841210968710200037685237379395004702000417113406901984972020004590823590576515450200050231575525041711102000546243646296714315020005901537262878063000200063317494262469609002000674260778539064358020007121724164722071620200074546201881650328402000772456389775101884020007912413078950559470200079964684258678713302000795233989058471223,
   2000025846329939016830020000312615074530640490200003762213181437900502000045053330481011828020000536888453737410330200006366997670795205502000075144075562982092020000882625178376510360200010317809035598232802000120041719216230503020001389984712219256940200016018276159175284702000183712705299327165020002096835555094496340200023816018079469419102000269168543244818747,
   2000000563975684858591020000007539006058368420200000099945975927826602000001314667996301340020000017164805148070630200000222526792003416502000002865336143425193020000036654882345309290200000465962287746421702000005887361923449476020000073946962610259090200000923463596217651002000011467846854765784020000141632515017351030200001739856805369165102000021260755639118208,
   1999999999699278546136020000000002646367310590200000000127049323986902000000002938407596138020000000055785331156460200000000961905212099202000000015643709712921020000000244392119950380200000003705451914953402000000054874337441013020000000797093885509650200000011390629842546602000000160480186929409020000002232732367694370200000030714265481732802000000418181487262775,
   1999999999974081793258019999999999633253221860199999999994868006903701999999999929016546994019999999999030130636110199999999986919937892501999999999826061428063019999999997722426028320199999999970689209162501999999999630230734097019999999995444309944360199999999945494142796501999999999372429036139019999999993155669782130199999999931496218417001999999999418599538609,
   1999999999999974588651019999999999999577912080199999999999993059765901999999999999887025255019999999999998179210400199999999999970943778901999999999999540861577019999999999992815587200199999999999888674861701999999999998291743320019999999999974042315880199999999999609413807701999999999994180578760019999999999914154961570199999999998746374411101999999999981879777332,
   1999999999999999998304019999999999999999966150199999999999999999333301999999999999999987034019999999999999999751020199999999999999995277301999999999999999911495019999999999999998360940199999999999999969997101999999999999999457049019999999999999990284410199999999999999828064201999999999999996990298019999999999999947879610199999999999999106937901999999999999984857285,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999800199999999999999999995601999999999999999999907019999999999999999998030199999999999999999959101999999999999999999162,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2250726688944928930437022625226428383677529240227381384376387944541102284549644609845162946022946815133158897134480230416332351833579232402312951632259301698176023210059427855536657080232828895056370079656302334766770753422836957023404091455092570566280234518962962303900839902349085753172290458316023520791600034813893630235415572105188410447602355305621680336028876,
   2038027678114087969830020504965814067571277880206330471169034507057202076409340458574584471020897651911250578047010210332464982333679778702117037995115463997195021308536452425204765520214471842140233173697202158577825402507843755021723763299119836099460218605767942253841056902199565199934295897451022128421152967839927250222583186807049199763102238478442723580257758,
   1907558506505809635007019113465480074131868900191572415901054003428701920699979760483708738019262797475512774847580193246616073069014438901939258759898855586093019466538276190935874230195464430783395386063701963219746041981392738019723662511422887145520198206647969596418021201992299643186969732767020030415386918906077650201426460318916172680202025937991555731228594,
   1911602487335649491255019087936155984372704140190619406417464885142401903832670547779461548019017385464354846477740189994089150343366784601898468798217878451836018973510491344987134180189661590802830790494301896290906365792616950018964026267048679535520189697648467963662816601898036511284439417038018996051372145143175550190170298104812016820101904348643066756585934,
   1964791944890989494029019617959835538899670860195868978653576404067101955482711000800399853019521856140245561322330194881087653693732478401945372415654743296644019418856846585026479810193836765995863021215301934836814496670684380019313130771377269208160192781777772912569732501924373577626856139624019210043856241215407240191773525935417358977401914592292381068266708,
   1995068368497089844680019941075268855176372850199304063987555571326401991862144631808001689019905667921896336494170198914972754112354270201987606572843037832639019859335130895648601700198412738352049623638401982185757968032168316019801070372840445977400197789053693530208833301975536572807911347519019730465442249943258860197042301315424702423401967669778565263694837,
   2000777155225425037125020007399919953476215470200068120242616211722102000597196746474529216020004840817668684949000200033766290314550330302000153450084633505182019999266678910340153760199965227023608512728401999324959884447789209019989392130496917438710199848930927618998372201997969366756361508075019973733831773786896350199669528212863613472301995928965033529800828,
   2000300374863144564038020003361622341522854650200037423775262618071402000414371965801377495020004562395432797767600200049940489232257190002000543306982940280421020005872435048685349490200063035450614875955002000671605691314985856020007097715856653856480200074341880026880715402000770889659683987145020007902864802836151270200079945681098782857602000795979969522259527,
   2000025516041946009164020000308724138668423650200003716621548474895802000044521972238161827020000530728799929533430200006295977662960892302000074329666765045053020000873337324215931010200010212476049729702602000118853917133517951020001376667997207978150200015869869952865889702000182069011974142145020002078747375239814640200023618302429867816302000267022713725251851,
   2000000552997405947203020000007396478813494950200000098109203972159202000001291164473446129020000016866100842414750200000218755609286456602000002818029038569795020000036065139136419450200000458655044087493402000005797358968865465020000072844855175604500200000910045215063657202000011305395089836052020000139676688409122370200001716439010842756402000020981890491395637,
   1999999999673124609209020000000002152729369340200000000118570632824402000000002800955586154020000000053644323967750200000000929538122075502000000015165821071082020000000237472259306090200000003606895620772402000000053490726933915020000000777916730065720200000011127883666909202000000156918143677309020000002184911351690590200000030078086179615102000000409790401541573,
   1999999999974684516516019999999999641520626170199999999994979897573101999999999930509128609019999999999049727995900199999999987172723079501999999999829256317054019999999997761840690720199999999971161120839101999999999635663842235019999999995503488586650199999999946084389658601999999999377392094620019999999993180250999020199999999931240396439901999999999407148613638,
   1999999999999975442826019999999999999591822810199999999999993283976201999999999999890602031019999999999998235688550199999999999971826525801999999999999554518913019999999999993024742010199999999999891845377901999999999998339312838019999999999974748677620199999999999619793205801999999999994331479526019999999999916325109350199999999998777237628401999999999982313674053,
   1999999999999999998381019999999999999999967660199999999999999999362501999999999999999987592019999999999999999761520199999999999999995472901999999999999999915093019999999999999998426340199999999999999971172101999999999999999477916019999999999999990650840199999999999999834427501999999999999997099592019999999999999949736490199999999999999138148801999999999999985376339,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999810199999999999999999995801999999999999999999911019999999999999999998130199999999999999999961001999999999999999999200,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2249923620922778106444022617513780512537579620227307782655705836237102283852188937674276219022940257829555058775610230355231307340055824102312388149088605090913023204925899851097344570232782811112380537836902334360593004032752144023400595299580531284180234489821728072286548602348853915449113515812023519079902497960526210235404602780372964548702355257923658816791168,
   2037209475071959337717020496543100622180976820206244112522270431856502075527368927845754304020888679281214667291980210241533781148505795502116120009558742451973021299304776036029900690214379366112512639186402157655140989718613377021714594492203644539920218515036930493588331102198671245363615125476022119652981120239589180222497594548893569038802237647125766058528332,
   1907326669013807699315019110757813969669741610191541378768154912110801920349516412927299120019258889028284202629370193203485176576117538501938787117673146984685019461422030473414486300195409327650161778045101962630111528559369704019717390468750125864620198140296928903177605701991601319232792678155020023101199825754612400201350203035849717722002025146421144222796595,
   1911796489478444091842019089746783219607916150190636027910868155296701903982104655966322115019018692540897248241010190005092719234670232001898556229806897984895018974139715876408333500189665245749483687495101896299274528941465876018963810752845379730510189692335997666282555301897950258650624344387018994843153302470327170190154627588804718120601904154881433684132955,
   1964987554623081609677019619992389084179913000195890011623990475327501955699444908097596699019524079811256880353410194903800371600970394401945603327243734543687019421193028368559824890193860280603863496551401935072211128250276457019315473514586159638330192804946547824142196901924601128230026590506019212261682523081740810191794956994500839204001914797361605009545373,
   1995128795074345289961019941748191269906980410199311517790286372356601991944290401697820884019906568842805984159330198924807571036825237501987713452394935180118019860491591017065101920198425198497812286530901982319451861943266638019802499027309732782070197804258938312134532301975697758390851016886019732167343362324212910197060199930474155365701967857267598465139803,
   2000778946082245768039020007431043869634416740200068586490037191605602000603658062471970542020004926108897101589640200034854875191949985602000167001010697088141019999432108641323744200199967214971805036623801999348536372509749877019989668612742063871320199852141604079478881201998006328412181642340019974156027269059119840199674316595925053915201995982919285291460754,
   2000298074422902551697020003337031840556373600200037163231652135539402000411638269159503886020004534025415942527310200049649735586951250602000540370530721271949020005843296787464905090200062752587432058410702000668936968367912992020007073507545691091930200074134821979754692202000769287138978337594020007892863005900822830200079921067309408993402000796657844078480656,
   2000025189404698716763020000304874831839321740200003671501573996335102000043995922937822495020000524628500414753580200006225616606453797902000073522520345589648020000864128896228521260200010108004655786205702000117675379813244127020001363449963348935850200015722503862104130502000180436153665425653020002060770561070962730200023421713604934072902000264888072138945899,
   2000000542211435440563020000007256377705462170200000096302826389442702000001268039142013562020000016572071086455190200000215041829887500602000002771422346631857020000035483888398114990200000451450132548503302000005708581521567552020000071757334764225720200000896799408947951602000011144972671016963020000137744580984217660200001693296765546489802000020706206873363241,
   1999999999648180913858020000000001677891340210200000000110375354669002000000002667675600904020000000051563534757740200000000898025731165502000000014699886760774020000000230717425378810200000003510590641393902000000052137496989990020000000759145434132560200000010870508513315202000000153426549122326020000002138006598641840200000029453728171853402000000401550654587353,
   1999999999975274404687019999999999649618966690199999999995089601432701999999999931974007329019999999999068982964420199999999987421403634501999999999832403923443019999999997800740581960199999999971627909931901999999999641054176668019999999995562462731500199999999946677045059001999999999382457980975019999999993207159341260199999999931028299862701999999999396446311592,
   1999999999999976269370019999999999999605292890199999999999993501233601999999999999894070262019999999999998290490060199999999999972683649601999999999999567788834019999999999993228102090199999999999894930159001999999999998385627839019999999999975436888590199999999999629913011401999999999994478711630019999999999918444049350199999999998807395325201999999999982737983776,
   1999999999999999998455019999999999999999969110199999999999999999390401999999999999999988126019999999999999999771600199999999999999995660601999999999999999918549019999999999999998489210199999999999999972302401999999999999999498006019999999999999991003900199999999999999840563101999999999999997205051019999999999999951529510199999999999999168307701999999999999985878251,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999991019999999999999999999820199999999999999999996001999999999999999999916019999999999999999998220199999999999999999962901999999999999999999238,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2249118557962510043010022609778845642372487650227233935486102244022602283152062303227281930022933671757720665693100230293823179601638127902311821414100823184885023199758185069761845340232736370128697082746102333950709207892627830023397060896119108501300234460287902720402685202348618068953554248687023517327476291615445500235393221675687631944802355206082347685732751,
   2036392969911875940223020488135596448525029200206157887049404994187102074646528556326734122020879715852372490335220210150672543511691520002115202494804012900169021290075447497868433630214286889366337956867702156732202757217298730021705420647437692094560218424230348183890343102197776282616734351654022110872211559888124320222411851385352142405702236814054222634139107,
   1907097398359408776270019108076331039521960380191510607396436910336201920001737106634020938019255007551015245505300193160623874295981971701938318155875369895873019456332285644268028330195354484982162321757301962043020957189026209019711143104888048353030198074183537672616467201990905265190586128425020015808496406918648050201274146972853165042502024356712588979567780,
   1911991287216276941817019091566627055005458080190652754382447227555401904132717943871768794019020012707723098327080190016240134355011559201898645227978070173786018974785865014729857620189669082211083697866401896309576377993706353018963615709647912654100189687238969859560357901897866260715683054251018993658404250022610090190139200107439145134801903963623715236446289,
   1965182636708874971507019622020012478511318090195910999406380539913101955915774731400396452019526299987104951201820194926484277648682867201945834018945817706110019423527761401620820840193883788892166349106301935307632730981643603019317817451690156174490192828137298103541581701924829004527500117920019214483876578764601050191816443304100847255301915003103146655707870,
   1995188777807095842232019942416416594769267400199318922138864855839801992025918167956107537019907464366313807713610198934586449765303922001987819755398270828934019861642142622264876730198437598453741514638201982452536460600149836019803921555255627394260197819403024373794922301975858338244257032850019733863297218278530290197078040721215121291401968044200656354813829,
   2000780656471177670490020007461217886828932140200069041652062742307902000609991310617562327020005009933887261038020200035926810374954954502000180364293190105625019999595438372905567850199969179571914340633701999371854881917265399019989942261365958545810199855321332941783576301998042953927659219063019974574591258464567830199679065951237126805601996036456269350696681,
   2000295784863223092663020003312543878396428380200036903614569453373502000408912427526211085020004505714992650703030200049359333046798644402000537434518307131713020005814125255888365240200062468937879048501002000666255000324034136020007049103777140646650200073925080062110636602000767649424113228891020007882414427254702070200079890918406055481402000797268452376564751,
   2000024866385571705250020000301066799458836790200003626849442469019502000043475141967424852020000518587128111485570200006155910071214700402000072722591076513016020000854999441331930830200010004390419987780202000116506065162137044020001350330227325223220200015576174607679057802000178814105175528448020002042904960006063300200023226251337296547602000262764631347520244,
   2000000531614769125396020000007118665965134060200000094526396328364602000001245286609297974020000016282651249090580200000211384684526056102000002725506973855917020000034911023369119790200000444346308381327502000005621015169714619020000070684235689667930200000883724286712900402000010986558171028645020000135835951802734140200001670427381472825802000020433675042492737,
   1999999999624410939352020000000001221327803780200000000102456058625802000000002538464113049020000000049541540429020200000000867348714728402000000014245647300780020000000224124170252120200000003416491609756402000000050814056201785020000000740772356067970200000010618406477469602000000150004159126210020000002092002422860050200000028840995210417702000000393459809388760,
   1999999999975851698874019999999999657551230510199999999995197154359901999999999933411596971019999999999087900049090199999999987666024373801999999999835504619939019999999997839127442760199999999972089554287201999999999646400817456019999999995621211679400199999999947271721265601999999999387620073065019999999993236288005380199999999930858273690401999999999386467749928,
   1999999999999977069140019999999999999618335670199999999999993711744101999999999999897433088019999999999998343662310199999999999973515856301999999999999580681746019999999999993425818980199999999999897931386601999999999998430719335019999999999976107383990199999999999639779250501999999999994622357335019999999999920512887580199999999998836862124101999999999983152896276,
   1999999999999999998525019999999999999999970490199999999999999999417201999999999999999988638019999999999999999781260199999999999999995840801999999999999999921868019999999999999998549640199999999999999973389701999999999999999517348019999999999999991344050199999999999999846478801999999999999997306804019999999999999953260770199999999999999197448701999999999999986363565,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996201999999999999999999920019999999999999999998300199999999999999999964601999999999999999999273,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2248311515898042793148022602021777285092033260227159844345318346810302282449278821933613616022927057051342881682880230232109222752948209002311251438933922570907023194556390149206166490232689573067764318112702333537127891168069322023393488318463437416000234430362104193628054702348378218630890201812023515534358221286955340235381429030438434346702355150098837699565887,
   2035578173977008066280020479743423410245868930206071796048113477996202073766833052195249102020870761768472144006120210059882766542936817402114285466343586522646021280848626146616748980214194413530806621839702155809027265954294411021696241932227692946560218333349878074027009402196880328513644816935022102079011456617728370222325958968228711554502235979244316692216273,
   1906870690695211472398019105421000675923647640191480101563245839615801919656640492502183547019251153039372859525900193118032217787712383401937851875997472977284019451269066601440858860195299903129682864899701961458478852490547268019704920475320216492590198008308452623790512601990211488634496997355020008537362284417666270201198293082360510155402023568876343609400056,
   1912186872236146405636019093395602723764879880190669584973198126083001904284501761587481163019021345878297982414150190027530535888477665401898735784249415658476018975448855727466295730189673099381553942234301896321804159127863401018963441063634410812670189682356689927602389901897784511033058107962018992497066140469593800190124015134458343678501903774865328932995642,
   1965377189066164332417019624042680631105134610195931941705939737889101956131697074576063514019528516629290049269270194949138941231547792501946064486000363221600019425860993586477781720193907290295831187172901935543073229541121217019320162517856734129690192851349336864077517601925057199291436619077019216710362849432687830191837984079338656720601915209508903539994932,
   1995248318448388179307019943079961788110548030199326277194961557445601992107029445049099141019908354506300641212820198944309513968221461901987925482912724764767019862786794277107468880198449938282561465115901982585012135730265851019805337957582136413760197834485930105935108501976018311821322549233019735553294812897149820197095823560089226797901968230576068718326890,
   2000782287313094674142020007490452102232488250200069485838652085646902000616197680432130390020005092305423315818530200036982232371775997702000193541380341293644019999756683369800327180199971120983771011531701999394917074989250201019990213093536632917650199858470290223172499301998079245093574733491019974989541811787888770199683776459513551399601996089577775375725813,
   2000293506214400636410020003288158979058368600200036644931848817016902000406194549295405213020004477465591011060940200049069299792698811802000534499171274363324020005784923196415418680200062184534745430003202000663560173723351021020007024509052197609060200073712706123407777202000765977106525847138020007871525753138836640200079855309351828834102000797812628344239541,
   2000024546952131041801020000297299688799229530200003582661355717539402000042959588868416320020000512604257195389520200006086853635921900002000071929833767312926020000845948506193965070200009901628898378957402000115345930892879880020001337308402788826140200015430878867370246002000177202840730818607020002025150412047634800200023031915266846701702000260652403078935642,
   2000000521204443738573020000006983307307327210200000092779472612255302000001222901548606457020000015997777460978480200000207783412639953702000002680273925427015020000034346438401197610200000437342339245084402000005534645638444319020000069625393762297560200000870817973376879402000010830130335293018020000133950561743788260200001647828189479849002000020164265448414684,
   1999999999601779063875020000000000782525641290200000000094805480006102000000002413219814931020000000047576947206080200000000837488131497202000000013802848173570020000000217689109677820200000003324553968137102000000049519823360759020000000722789981667820200000010371481234334302000000146649748963325020000002046883375383890200000028239693911338602000000385515463315108,
   1999999999976416636534019999999999665320364960199999999995302591836601999999999934822308061019999999999106483742090199999999987906630312801999999999838558787449019999999997877003197890199999999972546035193101999999999651702903353019999999995679715675720199999999947868045155801999999999392871967849019999999993267533394360199999999930728708907401999999999377188693979,
   1999999999999977842967019999999999999630964130199999999999993915707801999999999999900693564019999999999998395251390199999999999974323833701999999999999593207794019999999999993618040560199999999999900851190501999999999998474617626019999999999976760589450199999999999649397822701999999999994762497256019999999999922532708930199999999998865652386301999999999983558598174,
   1999999999999999998593019999999999999999971810199999999999999999442801999999999999999989128019999999999999999790530199999999999999996013701999999999999999925056019999999999999998607720199999999999999974435701999999999999999535967019999999999999991671750199999999999999852182201999999999999997404977019999999999999954932330199999999999999225604801999999999999986832809,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999992019999999999999999999830199999999999999999996401999999999999999999924019999999999999999998390199999999999999999966301999999999999999999307,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2247502510592181013260022594242729303030207250227085510715198417158902281743852656032608090022920413844632254514000230170090696686321669302310678235288358621507023189320622397488711100232642420899146140198602333119857654947704828023389877641150670396760234400044958537881735602348134369509712790163023513700585943587981140235369225092569613988302355089974306734913282,
   2034765098552591804640020471366702824586681140205985840810978705386602072888296076820578238020861817172838576312070209969165943614886829902113368939637469480746021271624471049665027350214101940232901911572102154885631061663235802021687058513888227199130218242397202625995000502195983399877800659189022093273548078767309370222239918950951735643302235142712294224608635,
   1906646542123164700548019102791791731420331570191449861040226444226001919314225161684865477019247325488402569290270193075710252192581920301937388279465578096954019446232397572204253750195245582436221103311501960876489670829947212019698722634848459312320197942672323712726206601989519997072052045631020001287882428856938860201122642310486117221802022782922800929429682,
   1912383236237668564754019095233625552918325610190686518824709531650501904437447461473310078019022691966071797223710190038963063463228418901898827890129279639628018976128604843252720180189677296453000975933701896335950096046522394018963286740715156386600189677688460148688320301897705003120931683389018991359079732922256050190109072139274439072901903588601645207954250,
   1965571209640702500408019626060368739845581450195952838230819545431901956347208571580291750019530729699616109827990194971763934784348478501946294723676921936144019428192673122326953200193930784252810530106601935778526576487639060019322508648518858435660192874581979711713934701925285705317012374122019218941065984477882280191859578537170643552801915416570788807678467,
   1995307418754335640039019943738843853098073370199333583120845199565601992187625754999594512019909239276739266648780198953976888404385809001988030636010586219917019863925554691008840910198462218048606908521101982716879276903868926019806748235388734474330197849507636019150867001976177678598018447455019737237327383910164950197113548322101736351101968416392192215804891,
   2000783839523006345584020007518756553366185350200069919159163968908702000622278355460825148020005173236230711049930200038021277122316059502000206533714973082863019999915858846376212640199973039366753327207801999417724610057153425019990481126389072171020199861588651689651740201998115203699098284442019975400896992826531620199688448301520102290601996142285594778766596,
   2000291238505385028957020003263877650658443980200036387191139039166002000403484740724456526020004449278614765154380200048779653730896480202000531564712130338352020005755693317515396820200061899410447561320602000660852871041643427020006999727828158749930200073497751542759709302000764270772654389871020007860203617095365140200079814314558909861702000798291200199347532,
   2000024231072134488073020000293573148995227540200003538933533026786502000042449223337822063020000506679463121211600200006018442888280898902000071144203268789303020000836975637278570970200009799715637387404802000114194934530772174020001324384100438789410200015286613276852172102000175602333992012470020002007506749899225410200022838704942041433902000258551397941884297,
   2000000510977536502345020000006850265925567940200000091061619680562802000001200878698612827020000015717386607489400200000204237262309502302000002635714304666128020000033790028950758200200000430437005120250502000005449458789014773020000068580646280976650200000858078610056675002000010675668081251316020000132088173500059860200001625496539255409902000019897948732803812,
   1999999999580250545506020000000000360983785020200000000087416517086002000000002291843576926020000000045668390105500200000000808425416903802000000013371239742000020000000211408922045770200000003234733955526102000000048254227303939020000000705190922320040200000010129638016101402000000143362113060170020000002002634240925920200000027649633719253502000000377715247708491,
   1999999999976969451515019999999999672929277750199999999995405948947101999999999936206547766019999999999124738518710199999999988143266635801999999999841566814553019999999997914369947750199999999972997337250501999999999656959629873019999999995737955882450199999999948465657813501999999999398207475723019999999993300795039390199999999930638041411301999999999368585542626,
   1999999999999978591657019999999999999643190860199999999999994113319201999999999999903854661019999999999998445302150199999999999975108251801999999999999605376864019999999999993804911080199999999999903691650101999999999998517352325019999999999977396921270199999999999658774502801999999999994899210379019999999999924504577590199999999998893780214601999999999983955272975,
   1999999999999999998657019999999999999999973080199999999999999999467401999999999999999989598019999999999999999799410199999999999999996179601999999999999999928118019999999999999998663550199999999999999975441801999999999999999553890019999999999999991987440199999999999999857680601999999999999997499692019999999999999956546160199999999999999252808001999999999999987286492,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999601999999999999999999993019999999999999999999840199999999999999999996601999999999999999999927019999999999999999998460199999999999999999967901999999999999999999339,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999]]

theorem exactDB : check gridDB 287133995 0 (602635361504) = true := by
  decide +kernel
#print axioms exactDB

def gridFTwo : List (List ℕ) :=
  [[
   2141298384758480814393022017291700535480080250226377945180537065858102326932566785242886860023906334367902793940550245429241288507376173202517289667255169062291025789801097926252416220263869879981725229786602695766816669032590365027494975463653294369810279920333518007707157402844202454951745296016028838263192430699897710291742688423805670216902944384163548391400530,
   1638243333415923279388016400910736555056209920164560123063455657119801654954482814732475113016683014843943898095370168575952168726632219201707409365877286046760017332923669825653007190176340783315444692067701797710738207877883206018361097985202105718080187846595814441243598901924591318163156741017019742485429715861875640202715077233392111728202082962063733866146299,
   1898086277768782972311018767249619352082167230185488749696848706494201832779827129115683674018106256987823182570810178866517245127537126201767152850825838866969017463558292278841223080172655137868920527368501708024375478411138944016910644945780420809840167596318821953977466401663010474088633585660016524915611738768245370164468334440346092289301639850802157739995015,
   2084244770168189054364020824107615002771660890207941499754763437597902075184083548945609105020696541504914546215590206277244520122570230102054498881160369487497020448075264884404171630203368800516893196530602021146787555573776645020072083464672721429820199191615578141821512801975333509365289778888019575441394426968079120193865261507209406796001918784503303285485356,
   2029117101757324365321020337980403831939671720203863990006478327768702043592796250132040229020485997448602637768070205359683580111285708202058513530287902100094020632730866674969024360206779311763796151255502071986279837223510236020757610947309033313760207902289760200702415402081674909263388941731020836194229102973824840208475909633858479056502084998337608465560770,
   1991893866581323659669019922281238951533300350199275722168635975549401993502814184682092491019944857992831228439250199572584058167238497801997240857499549172200019990464900045174860880200115554559282149450202003577437165398730393020063176213596546967170200937704768646163060802012751629465965543666020164317480320928263960202040180196577607980402024639813205357835096,
   1997549607459012702665019971377902310543743870199669557816808220500901996226477711684546025019957352589472538247270199522806561996626440601994712510825700273831019941977541248863794920199369455574132952728401993215303520506863506019927740084420060463460199238626471581053194001992069170846783967270019918412085279284258840199172207681977763459301991732479786477904729,
   2000152543083610772216020001375726065610152310200011312849181071676302000077251790912868489020000278159427537049340199996254907120218399701999879065184608971126019997749050820528539280199964758762355473277701999494671830189604710019993138300448497246230199910293210646327631401998860140172383917477019985840134696684143200199827362187191933976801997928666791774816148,
   2000028583893090912339020000349823350860804140200004233381480887151902000050668891578183537020000599868509146515620200007024565075256995202000081350516958487938020000931412592086896020200010537844394915231802000117728636289140028020001297490062773448280200014087168556805126502000150388355943032917020001574356488904232290200016098203228342980702000159816952466336761,
   1999999865603685160299019999999473411830181770200000008227858920856702000000289371594944876020000005921807209930800200000101952685386217702000001606122201538374020000023931341406537560200000342862827090878402000004767825018842524020000064730917044591890200000861357958371774602000011264403615538021020000145052523065285050200001841830681059378202000023085343457718091,
   1999999986436792470453019999999816827816091480199999997558160131956601999999967872484086708019999999582923708595140199999994660119846590301999999932620195817890019999999162871092382480199999989773293501625001999999877385365553984019999998561046985823750199999983535834567796701999999817440219085131019999998057410707333760199999980507518532163601999999822067558860255,
   1999999999993017724765019999999999831279008800199999999996573319924601999999999936446430137019999999998887692811280199999999981325494449201999999999696410403651019999999995192863255930199999999925570443054701999999998870081352835019999999983148278821460199999999752733752380501999999996426633968813019999999949098297347740199999999284866523566701999999990086556849254,
   2000000000000034663149020000000000000559125430200000000000008864660502000000000000138055143020000000000002110004980200000000000031607558502000000000000463207419020000000000006623508610200000000000092051859102000000000001235944282020000000000015875188090200000000000191670152202000000000002097802437020000000000018907553630200000000000086814631401999999999998305215934,
   2000000000000000001284020000000000000000029700200000000000000000656102000000000000000013974020000000000000000288690200000000000000005808002000000000000000114105020000000000000002193560200000000000000041325002000000000000000763815020000000000000013862800200000000000000247220502000000000000004334063020000000000000074718040200000000000001266945302000000000000021130856,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999601999999999999999999994019999999999999999999930199999999999999999999602000000000000000000010020000000000000000000590200000000000000000019302000000000000000000522,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2137339130053674555045021976445832053637750810225960252754951623140602322698983799469074636023863813213167519501100245006206519607360907702513123252248840516589025749213134531556352360263479245372097590019802692058493159433431712027460331274505380808190279602855862087842255602841362441400958455280028813650846630697336550291538684215691296381802942805622011503347104,
   1638245433771623451739016398561072206906829650164511616954668942302401654208177980614967641016672848942769218291900168446592960222352026401705834582798672267019017314349168839547261470176126911797701715204201795295179644228219623018334249539368945251330187552260813536151789001921403523430425885707019708336684683089209270202352947687582045274302079158253588510477692,
   1899488744704786731700018781660350080101446280185635411058315284322901834257683003339222362018120993549519901472650179011815135508800897601768567766164072127095017477145310487767386240172783511591141110853301709213974812694496704016921405545683893342080167690628688611544962001663801388425372375554016531114965348605617680164511417160743191240501640075299951940036262,
   2084327682621818117361020825683115551901800010207965237754826741356202075505907855132166404020700643486419256366990206327415687186674990502055094354468077043360020454980212258718594320203447370256968562126902022026708182543340657020081802777885279079330199297659094767402307601976477598630787422509019587656555774188506690193994393399811311408001920136601052552108762,
   2028811848242409007950020334804604656123611340203831306493596893302202043260253653176008293020482655117788254547940205326538310150208297502058189758942358419884020629622953001700257520206750096125884790659102071718719761672757416020755243398214245427550207882333711297618020602081519037715756729751020835137575703105590840208471008801959642458702085012275655837515575,
   1991877972649981573452019922000206365930566450199271544961517548908601993445948131793113508019944124789849360105790199563480360330169028501997130974095394893477019989167994452218445620200100529341726553557102003406112751714644063020061249951518871549150200916320736512914721502012517014312838195107020161771807133510955290202012851694449456273702024349480994897691200,
   1997575917259756463127019971662223078710491110199672594078688033605301996258499080621411415019957685794741715204840199526223097743811154601994746966101889636663019942318393473881881370199372750306394657313701993246236358823738784019928019428321057926540199241011315112675742701992087748820662051171019918532439739426255550199172622259838049845801991727329315521506010,
   2000153248873748381675020001388447208927284370200011509117462329964402000080041052259171400020000315783666132004110199996744006162212243001999885246591959301298019997825421598531407870199965684527752282396401999505710135283911073019993267990231063473430199911796577824546338801998877349916039960611019986034807492022743210199829539041867399593501997952734353763150148,
   2000028190016184106692020000345266070132946930200004181330686717257902000050082436059585286020000593356626751667590200006953403993159528002000080586690204009989020000923382027368853180200010455487708661952702000116910018860348938020001289685773905567380200014017150513747732502000149820313818279044020001570623999384502050200016087780941123605202000160068203644694289,
   1999999861658291107036019999999404225699299360200000007127077082241002000000272874864661883020000005684679235864310200000098650003758231202000001561272114280278020000023335057417548850200000335079620267710002000004667883798952821020000063466662340600100200000845586238040041402000011070225930779476020000142691969212022190200001813487075953233102000022749159148717118,
   1999999986711915486261019999999820388197853630199999997603543109732701999999968441778819746019999999589942937444430199999994745035160640601999999933625587355198019999999174478566678630199999989903237934733101999999878783231036736019999998575269005110410199999983668402952642201999999818485614302895019999998062397693391850199999980465451734057001999999820220842745767,
   1999999999993488012095019999999999839818394960199999999996720459438101999999999938885487263019999999998926904110240199999999981940011921001999999999705831478284019999999995334497989710199999999927662179903001999999998900467311588019999999983582868855240199999999758857630427001999999996511693139178019999999950263211043570199999999300599244573401999999990296084829768,
   2000000000000033555511020000000000000541872400200000000000008601148902000000000000134114348020000000000002052416550200000000000030787634702000000000000451883843020000000000006472858970200000000000090143298602000000000001213407879020000000000015638518920200000000000189748878802000000000002094342673020000000000019239051070200000000000097419309701999999999998544643259,
   2000000000000000001212020000000000000000028130200000000000000000623102000000000000000013301020000000000000000275300200000000000000005547802000000000000000109158020000000000000002101390200000000000000039640402000000000000000733589020000000000000013330110200000000000000237995302000000000000004177043020000000000000072091050200000000000001223748502000000000000020432900,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999601999999999999999999994019999999999999999999930199999999999999999999502000000000000000000009020000000000000000000540200000000000000000017902000000000000000000490,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2133389334371531194267021935673562379673657470225543067762604926135602318468017605374631734023821292100280665590510244582897338714541131602508951230830408999808025708539583452942878500263087453241270137699802688335541748803054692027425510211905672358620279283305941227858573802838498726067146325646028788772582107674268900291331744056167379647302941195109366539579811,
   1638262833781965505286016396373699915840915590164464815032401127667501653479595192143414263016662865589783009376330168319096363324366049101704278622647699396305017295963002849380206210175914905032447062100901792897877407620204900018307577623873477437800187259609086446184572201918231521342878222126019674333261663888877780201992123462287421111202075365803339564397490,
   1900888204915798715932018796049267463886350800185781945312834247799701835735257695084054180018135737929189482581160179157304033433865300701769985776122597636283017490775580765684347640172912444361106978810301710410452164993694935016932247890100462821840167785885109782738193501664603039097908499272016537434031615354288600164555815314547768316501640314067005938807263,
   2084405815994882268712020827207184501902435280207988428502770210672202075821972146100798837020704685482339110226610206376968730758665457302055683526375255379656020461821631735457145890203525307034828160874902022900402101587533973020091461695589140718570199403126166658542894301977616289316598146652019599822316094130091760194123086470214838625301921484955539618740258,
   2028507513992672942762020331636120461572088490203798674169669619471702042927971708007202591020479312572152785559280205293359717199259488102057865314858087902570020626504663612040199890206720738017710087816102071449329165358169632020752853340682551119000207862109568301799006002081360050601232448527020834045432266029124810208465710458695984350202085021826302600366655,
   1991862840474945294999019921727769531602193260199267463367434648658401993390131552888550754019943402961769175263290199554498454389128635701997022379076345049323019987884553176025436520200085643079996591079802003236203601235832531020059337900336211925720200895077171729109847102012283762955544083026020159239098283591429320201985643273701270188102024060224248552133414,
   1997602080564841557397019971945180255429103870199675618223017444502701996290420043146627459019958018264432730591670199529635613687999269301994781421401459588567019942659719261816823710199376055231730341911001993277332935278425520019928301098357046300890199243426980564411750601992106716825370128257019918657567456000610240199173093755115502714101991722843280013264283,
   2000153921023716235389020001400753500398213090200011700371306316194902000082770756876099307020000352711644811960880199997225083549043191901999891336849481565223019997900770363753781880199966598983324299079701999516624921522218204019993396349092637009750199913285805066365217601998894411682194160874019986227957051285356130199831700506382681983301997976649765069593004,
   2000027800125707506239020000340751097137634350200004129717651290669202000049500369216105027020000586886941896767760200006882624961723891802000079825998324134021020000915372479070300840200010373196557402915002000116090129013352333020001281843971524888050200013946447440700902402000149241636962477794020001566739872363061850200016075309982935176902000160292815381666043,
   1999999857877579197000019999999337339990949540200000006057574182822402000000256793938464485020000005452971393673320200000095416747025445302000001517297090592489020000022749638371784510200000327429391002468502000004569547574529091020000062221514607655920200000830038860410345002000010878645482535278020000140361046814420030200001785476329150847802000022416651661264350,
   1999999986982208907930019999999823889527429630199999997648219482744201999999969002827195029019999999596868783731150199999994828932741638501999999934620453467685019999999185985536201460199999990032352014925701999999880176403260147019999998589506437281860199999983802107211277201999999819556952183019019999998067851940305340199999980430925994270701999999818488103379381,
   1999999999993938885915019999999999848039886150199999999996862544298801999999999941246146866019999999998964925641420199999999982536823458101999999999714993759209019999999995472413438320199999999929701316492201999999998930120818443019999999984007413209450199999999764845786655801999999996594946099099019999999951404453220320199999999316026603930601999999990501738411702,
   2000000000000032480842020000000000000525111630200000000000008344810202000000000000130275224020000000000001996222940200000000000029986085602000000000000440789540020000000000006324848520200000000000088261084402000000000001191055151020000000000015401333130200000000000187770767502000000000002089315670020000000000019536953470200000000000107382411001999999999998772639002,
   2000000000000000001144020000000000000000026640200000000000000000591602000000000000000012658020000000000000000262490200000000000000005298702000000000000000104415020000000000000002012910200000000000000038021202000000000000000704502020000000000000012816880200000000000000229097002000000000000004025411020000000000000069551290200000000000001181937802000000000000019756542,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999980199999999999999999999601999999999999999999994019999999999999999999930199999999999999999999502000000000000000000007020000000000000000000490200000000000000000016702000000000000000000460,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2129449130721855921022021894976350383791436990225126405992873246130402314239837063761940606023778772815467474385190244159332447718707533902504773796897343283911025667782435843888458390262694523843360605832302684598166494193838759027390514311457854147000278961703851985526017502835611505156133990933028763630291206073454420291121885947862742991702939552794192374061275,
   1638295467711864078766016394348034592503785890164419712274145149422101652768693528977908872016653064478536100405790168193460431799544610001702741477975018379724017277765224898115281900175704764889313889801401790518864110581397514018281082707990116321460186968646783702758266801915075388101634856590019640476069275952995490201632615090251722331402071584832420060553185,
   1902284606498226334874018810415794329722526590185928346137766015919401837212482858854239174018150489396934561220690179302976231356339359401771406800180034735516017504448270616253171540173041927660127402305601711613721269805666559016943171114786112577530167882079524438934723601665415342327722937239016543872001598442105420164601521208530279563801640567031439913140559,
   2084479195618913276262020828680054562273290220208011074071977202263902076132294142896316647020708667635074989485970206425904681373990731102056266402820184853830020468599534988797880400203602610453313060718202023767859876581375128020101060066016126897910199508014680029603487801978749554165322767889019611938340705978136630194251336748658842283101922829520895031776732,
   2028204110397832799485020328475086327465636670203766094597661816313602042595968136011761866020475970009170661968170205260149968304495275502057540221486977714974020623376249031304835820206691240082586954352502071178135603338630225020750441058521780910030207841620218683066378202081197976923505450725020832918086169707560340208460017409151753496302085027016469789875088,
   1991848463534298161751019921463863423938317260199263476750428161750301993335358366569193524019942692452016895874060199545637832468026143001996915068103543989296019986614541883026125640200070895538028490809002003067708591955844314020057440062829308506640200873974257476190126502012051878922061638306020156719407289368278780201958555662841136637402023772052272376144784,
   1997628096864199011481019972226765574275489820199678630131770914803001996322239030686585585019958349978664648700730199533043866421502717601994815873823901722465019943001484811851386330199379369963718511229301993308588906771386325019928585046470187631890199245872943907025376301992126069227126466241019918787408701694110970199173621543493291979501991719015249029409233,
   2000154560026668495714020001412650428215255520200011886670869532082102000085441553957723004020000388950255823910280199997698211172210360401999897336692474697644019997975104468548338760199967502200618461263501999527416861612714111019993523383070292790690199914760942908868191901998911325845704955281019986419585471514210090199833846581531644437401998000412793908389701,
   2000027414202727121845020000336278295440950500200004078541772613767902000048922695386379509020000580459632970618960200006812231468643118502000079068497139660232020000907384757088748640200010290982004232146602000115269111641851673020001273966493651047810200013875082060213733102000148652600226411410020001562707369366297380200016060828390532208402000160491224147395519,
   1999999854257742248806019999999272706034441360200000005018738757985902000000241121259329964020000005226591749706520200000092251813976135302000001474184142603889020000022174933489813910200000319910417420948502000004472797023519666020000060995261131926910200000814713533623139402000010689638189793320020000138059510479442710200001757796037009602602000022087798717425706,
   1999999987247740412155019999999827332553708340199999997692197142849101999999969555706610229019999999603701918448340199999994911816964796001999999935604796000348019999999197391345273520199999990160619037511401999999881564569307712019999998603754128775910199999983936868502641901999999820653084843549019999998073757337372150199999980403721680878401999999816866418433432,
   1999999999994370996609019999999999855953463640199999999996999724398301999999999943530615875019999999999001789306690199999999983116382252101999999999723903577359019999999995606696606160199999999931689029255601999999998959057523260019999999984422116636290199999999770700854103001999999996676426097563019999999952522435572570199999999331153589858601999999990703576556173,
   2000000000000031438248020000000000000508830480200000000000008095472402000000000000126535528020000000000001941396640200000000000029202603402000000000000429921630020000000000006179461560200000000000086405403502000000000001168895195020000000000015163857900200000000000185740491202000000000002082808532020000000000019802786510200000000000116729492301999999999998989616717,
   2000000000000000001079020000000000000000025220200000000000000000561702000000000000000012044020000000000000000250250200000000000000005060202000000000000000099869020000000000000001927980200000000000000036465102000000000000000676513020000000000000012322440200000000000000220514502000000000000003878995020000000000000067096070200000000000001141471802000000000000019101166,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999980199999999999999999999601999999999999999999995019999999999999999999930199999999999999999999402000000000000000000006020000000000000000000450200000000000000000015502000000000000000000431,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2125518651229206139018021854355646603340256050224710283158136839429502310014610339989666270023736257138852807307650243735530497091914123302500591143938683471066025626943679922957098330262300477415467301277202680846571413165219267027355345609740979847040278638069714889183636802832700975259465678704028738225871612217366140290909127961770185995702937878845900412768427,
   1638343269382752794172016392483485997721532580164376303598944288619901652075431419637350538016643445295439070685130168069683142188804144601701223140506311062353017259755879315708463900175496493146891864652001788158171424043480308018254765251352653099220186679379958119548164101911935198927457701747019606766006405875098160201274433008715932390302067815459337229579973,
   1903677897944822964863018824759357294334433960186074607246079054088101838689290476588796668018165247225789324956490179448824047065821861901772830758023242580180017518162549123721183290173171952979826912813601712823695905556946066016954174355305497575810167979203363002490297601666238214181761963555016550428064101301380110164648527119664744996801640834121003178748324,
   2084547846945970427043020830101959964216738180208033176554229493642402076436891782100716870020712590089491554678770206474224597172228334602056842990045200311476020475313936992347039360203679280150587943437502024629072444875186716020110597741300244971490199612322561399807259501979877366331140000991019624004299083476147120194379140306819602034101924170251657410818569,
   2027901648707292560876020325321635916178145250203733569326448900715702042264260520765509838020472627624993458863170205226911218089247970802057214502167342441444020620237958781841761660206661604955388766130502070905166564687599015020748006835088691141770207820868547718706977802081032845689638418643020831755825097688659430208453932464347075067302085027873167905743800,
   1991834835308901800391019921208422968348316870199259584473178006772801993281622468460452562019941993203688832604350199536897982337732466801996809036783691163942019985357925583989176880200056286472087758836002002900626514203121418020055556440796665547540200853012166119933949602011821365623137546164020154212786416898045330201931589577190029021602023484974235448795204,
   1997653965667511299352019972506970991592116360199681629689391488139301996353954501571515625019958680917845038604250199536447615580816272101994850320500299632499019943343656645318852420199382694119160379162801993339999961751633353019928871224903709288450199248348683895004382801992145800416837675629019918921903955407002920199174205002215961174801991715838801307160381,
   2000155166371992788637020001424143444142643770200012068075970172762602000088054089730329643020000424506367628533220199998163460763288292101999903246855621569084019998048431271075914650199968394251381383228301999538086631895346293019993649098255901653700199916222042641851112001998928092791184452667019986609694971057154930199835977269570229903301998024023225672764623,
   2000027032228029618101020000331847524399943050200004027802389810823402000048349418125210317020000574074868303950160200006742226876257687102000078314240946884310020000899419653173743610200010208854900361922702000114447109210342456020001266055150936529930200013803076791819159802000148053475164433040020001558529716715095500200016044373832082916002000160663862637764238,
   1999999850795037352625019999999210275922915890200000004009968262150302000000225849372488544020000005005449519903430200000089154116048598602000001431920418292597020000021610793409638110200000312520991916215202000004377612960753838020000059787690423318970200000799607975513340302000010503180029756609020000135787114851008590200001730443788973283402000021762577876536633,
   1999999987508577126181019999999830718021541590199999997735483969270401999999970100494796633019999999610443022979870199999994993692411894101999999936578620300407019999999208695392719170199999990288023100030301999999882947427602739019999998618007081307780199999984072610056534401999999821772891395850019999998080098118590690199999980383623480929801999999815352918729548,
   1999999999994784975725019999999999863568834510199999999997132145712201999999999945741046285019999999999037526250940199999999983679131244401999999999732567127304019999999995737432716020199999999933626471783801999999998987292788834019999999984827180358320199999999776425423458101999999996756165889806019999999953617564235050199999999345985130741001999999990901657620334,
   2000000000000030426853020000000000000493016600200000000000007852966702000000000000122893053020000000000001887910440200000000000028436881702000000000000419277192020000000000006036680970200000000000084576410602000000000001146936462020000000000014926308600200000000000183662519602000000000002074905005020000000000020038022110200000000000125485275701999999999999195977273,
   2000000000000000001017020000000000000000023870200000000000000000533202000000000000000011459020000000000000000238560200000000000000004831902000000000000000095511020000000000000001846460200000000000000034969602000000000000000649584020000000000000011846150200000000000000212237402000000000000003737624020000000000000064722740200000000000001102310402000000000000018466172,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999980199999999999999999999601999999999999999999995019999999999999999999930199999999999999999999402000000000000000000004020000000000000000000410200000000000000000014402000000000000000000405,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2121598027129833142062021813812893204626432570224294714893322702835902305792504898662175223023693746844400900113570243311510085217945919102496403465027696772712025586025300894476083600261905334176822966639002677080960474860854866027320006144216382276260278312423673476501396602829767333344578301292028712561226254856234810290693488236250140961202936173434724716744183,
   1638406172177400238710016390779458789647353220164334583867847656639601651399766645835278088016634007719802823684690167947762394179107569501699723601145615015639017241935001747845354910175290091492964082533701785815830079156817474018228625703966393309460186391814564849619837901908811028060642098270019573203962200985669840200917587559263595222202064057801670200902900,
   1905068028145641883623018839079386778175250550186220722386520654340701840165612859747596572018180010691744099673860179594839823970019424901774257569550488908250017531917586987887099790173302511822525261896801714040289898676966169016965256747075074846200168077248047798186216401667071570577110642201016557101405719232261940164696825295613708556401641115263079050535144,
   2084611795546547245457020831473136439442849130208054738059495512598902076735783213746733210020716452992896998993980206521929563703936721902057413294594884405945020481964856002635940240203755315799994817693302025484031116049304355020120074577467699644080199716047777520677083301980999699379378885183019636019864853851869960194506493257834011979201925507102774035568563,
   2027600140030306887109020322175901473538899490203701099890804167638702041932866307753525874020469285614445432859480205193645608692376031702056888180123132292837020617090041373365108810206631835262433471967802070630449471186944643020745550953274310218360207799857438332110899602080864685908319326428020830558937020446743830208447458441041525741802085024423494870772852,
   1991821949282883294373019920961383045712578580199255785897062992741501993228917731858236207019941305159558240040510199528278387487684964801996704280669777158849019984114668641463556440200041815630843114676902002734956071361551930020053687035061420992060200832191059274266729802011592226352860356250020151719286685029996230201904745718921603784202023198999170160870780,
   1997679686504041594157019972785788684832671420199684616782775237638101996385564940895150163019959011062668777500560199539846623837285610101994884758593267690655019943686201605468649100199386027318081852024201993371561820284953939019929159586203116187250199250853682084374313501992165904810336854102019919060993905255385120199174843510125757122101991713307525670786832,
   2000155740545306301659020001435237963393926360200012244646085932400902000090609007419521984020000459386824449928090199998620903888110264401999909068072916879236019998120758134439754340199969275207549231303201999548634912226096238019993773500794834478720199917669156293587533301998944712912844958389019986798287887943264380199838092574199593335801998047480862763294705,
   2000026654182130844736020000327458639265071210200003977498784327351102000047780540217410342020000567732806325605590200006672614423282835602000077563282536315603020000891477941125379340200010126825887178515702000113624261774829789020001258111726868635790200013730453753921231302000147444530051081739020001554210105657889130200016025983608052723402000160811159777511613,
   1999999847485785095410019999999150002505015610200000003030668982018802000000210970924555871020000004789455061585460200000086122577259774502000001390493200954922020000021057070184124750200000305259421161244602000004283976338575852020000058598592228291310200000784719913818526102000010319247040888577020000133543614651755990200001703417168119581702000021440966542134446,
   1999999987764785621716019999999834046671611030199999997778087826240901999999970637269781603019999999617092788539240199999995074563863268301999999937541935106815019999999219897130384770199999990414549082925401999999884324687661483019999998632260448782420199999984209257135751201999999822915277489351019999998086858857291820199999980370420338423301999999813944787537188,
   1999999999995181436455019999999999870895438310199999999997259950389301999999999947879536356019999999999072166877670199999999984225503326201999999999740990469745019999999995864705239540199999999935514775186201999999999014841695044019999999985222802114270199999999782022043540001999999996834197741856019999999954690239819520199999999360526095314901999999991096039356178,
   2000000000000029445805020000000000000477657900200000000000007617127502000000000000119345626020000000000001835737430200000000000027688615102000000000000408853270020000000000005896488350200000000000082774229202000000000001125186785020000000000014688889280200000000000181541126102000000000002065685583020000000000020244080150200000000000133673671301999999999999392109199,
   2000000000000000000959020000000000000000022590200000000000000000506002000000000000000010901020000000000000000227380200000000000000004613502000000000000000091334020000000000000001768230200000000000000033532602000000000000000623675020000000000000011387370200000000000000204255402000000000000003601137020000000000000062428760200000000000001064414502000000000000017850974,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999402000000000000000000003020000000000000000000370200000000000000000013402000000000000000000379,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2117687388768674530886021773349523945230851060223879716755452314643802301573687498367507288023651243699855584609570242887289757726204827702492210952814574400761025545029280869586351080261509114327951967442902673301537591114298486027284497953134816457800277984785893334993913602826810776744986364375028686638263205764509450290474984976034128988402934436731712116054103,
   1638484109044730657122016389235352570993501700164294547884366929593401650741656346832156218016624751423879365013970167827696010977895340001698242849978676473506017224302619184995952020175085561524747512430001783491869869143472314018202664506220708058780186105956461446962232701905702948760955696313019539790816061668560980200562088987670822168802060311976067753901390,
   1906454946388965440856018853375317018465084470186366685343785187337301841641382651372159702018194779073769689802720179741015931374488650001775687154874596199667017545712556558854806540173433595701615446589001715263417127654114598016976417425406085525820168176204993503461403101667915327285657118660016563891210887205952950164746407955212936763901641410384689703884151,
   2084671067107480912826020832793821198983380390208075760715718464524502077028986799228361319020720256495022751187010206569020693736788515602057977323314251612903020488552313542503873250203830717109905387432202026332727570653367962020129490434426730675750199819188335301570532301982116527286070620501019647984715796523581570194633391756320454559001926840029601408646594,
   2027299595336153140200020319038013829189746870203668687811387583350902041601802804100520247020465944171019172196210205160355269707667842102056561278463152977677020613932744293406534520206601933621370838881602070354011676031709111020743073695489387901660207778589770932357351402080693526588121875788020829327710176797415520208440598161538299809802085016694633994393844,
   1991809798944118357675019920722678497796852830199252080382220339172601993177238008371895083019940628262082148152520199519778527197319562001996600795261818750396019982884734777218945970200027482755440502103002002570695880592728226020051831845478243408730200811511087865445481802011364464289238880031020149238957870399151910201878024777102680611002022914135972510304594,
   1997705258922462831347019973063211050901803480199687591301255630933501996417068860373208528019959340394116838530500199543240656887581862701994919185296887505200019944029086857205044850199389369183735206888401993403270234118760184019929450083217366381650199253387422850122601301992186376848617653882019919204619451531778960199175536447698538689601991711415021453518768,
   2000156283028452391231020001445939364515357370200012416440351878399102000093106947218085904020000493598445833757770199999070611941041946801999914801077595999424019998192092425829508360199970145141237697233101999559062385862205159019993896596884675281040199919102336616675076701998961186614346179905019986985366678263628120199840192500549266014701998070785524416366026,
   2000026280045284257499020000323111491281482930200003927630181121409102000047216063691529858020000561433595717579690200006603397226525388102000076815673211307460020000883560376992169430200010044905398294803402000112800707003553039020001250137977972039280200013657234765693982502000146826029897879481020001549751692506258770200016005694652121353502000160933540723775956,
   1999999844326368790630019999999091839376586400200000002080255949966202000000196478662664192020000004578519865198560200000083156134132932702000001349889908659458020000020513617278228080200000298124026118640002000004191868247440873020000057427757542193600200000770047086381304502000010137815325888964020000131328764724002360200001676713751698432002000021122941968788860,
   1999999988016431909247019999999837319240300740199999997820016560728301999999971166109852106019999999623651915622460199999995154436289973901999999938494752441998019999999230996061686230199999990540182630540901999999885696069850126019999998646509534250640199999984346736998715401999999824079174861576019999998094024460826160199999980363905392833501999999812639259877426,
   1999999999995560974101019999999999877942453460199999999997383276839901999999999949948131783019999999999105740864340199999999984755921534501999999999749179533982019999999995988595927320199999999937355048449001999999999041719042980019999999985609176204530199999999787493221773301999999996910553435102019999999955740857452410199999999374781292876501999999991286778909590,
   2000000000000028494271020000000000000462742560200000000000007387792702000000000000115891112020000000000001784851030200000000000026957499702000000000000398646878020000000000005758864050200000000000080998953602000000000001103653403020000000000014451793070200000000000179380394802000000000002055227613020000000000020422329930200000000000141317800501999999999999578389011,
   2000000000000000000904020000000000000000021370200000000000000000480202000000000000000010368020000000000000000216700200000000000000004404402000000000000000087331020000000000000001693160200000000000000032151902000000000000000598751020000000000000010945490200000000000000196558502000000000000003469374020000000000000060211640200000000000001027746002000000000000017255003,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999402000000000000000000002020000000000000000000330200000000000000000012402000000000000000000355,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2113786865596397362741021732966964136832452840223465304223194367753302297358324186464005429023608749466680978445510242462888006830032080802488013799519169793740025503957598787670107350261111838049830834375202669508506607583504726027248823075443838803660277655176561144325714402823831503150478665475028660458895580390189910290253636451228062485202932668908712315127502,
   1638577012504649101264016387850561936346262270164256190394934305327901650101057023803848726016615676072902781826410167709481739689921444601696780876276331128619017206858749991784704370174882904749136940915401781186319651188478979018176882088901997422550185821811407932406216101902611033307623459663019506527437634157214320200207947443761237998102056578098246119392244,
   1907838602362209501477018867646586081977678380186512489938679825959101843116532828121344669018209551653841472251350179887344764759995858901777119434326065140115017559546631871574699150173565196141939787554401716492991527074401370016987655525547386833100168276065607597410420901668769399938747502631016570796661927605571020164797267288955832779101641719412501036672357,
   2084725687429864504374020834064252912015952270208096246668604370633002077316521109208495237020724000748003128980320206615499127060998551202058535083346923080397020495076334384368391040203905483823572089099502027175153858930323834020138845175957278950380199921742281733324208101983227824437479913526019659898533841587487900194759831998397366813401928168987905794374754,
   2027000025454312051017020315908102397036878640203636334594735596325802041271087178311979187020462603486871359077260205127042318124398014302056233820180297232744020610766313997882374770206571902641070836059702070075880462545839411020740575343649948135500207757068423254755018302080519396735774478406020828062433055385917710208433354453488975920002085004713851940690257,
   1991798377784710501464019920492244132629000000199248467287604854763301993126577128564201807019939962453408169603640199511397876607326010301996498576007592930912019981668087079684063440200013287579577168485802002407844473559845317020049990870940255342470200790972392196610710002011138082494785305854020146771848512476878430201851427427734399650902022630393402405346371,
   1997730682490686602888019973339230704490152950199690553136587815018001996448464798200724746019959668893455063315490199546629483443985209501994953597836642086334019944372279886799164630199392719342600467345101993435120986743583179019929742669100010192280199255949393403234015301992207210998064281746019919352721709623915170199176283197079264544401991710154898915303767,
   2000156794299497693813020001456252989275214090200012583517558393642002000095548546254620910020000527148026213770740199999512656139345047301999920446602064761672019998262441515674967090199971004124732069279201999569369739348353579019994018392773943303830199920521637073963076701998977514308643122697019987170933914557453190199842277055160353273601998093937046532730716,
   2000025909797489229036020000318805927789125030200003878195749842842402000046655989833462059020000555177375568892960200006534578282590007702000076071462806598404020000875667699268266750200009963103661599492302000111976580197716587020001242135634011887860200013583441348991490002000146198236470305524020001545157598773039570200015983543532132956702000161031426870050836,
   1999999841313233712583019999999035740872413020200000001158152857574502000000182365433592430020000004372556546010340200000080253735624461602000001310098093686719020000019980289565998830200000291113142047480902000004101269916473533020000056274978621131730200000755587241345916802000009958861054601041020000129142320069904200200001650331111661255602000020808481268831357,
   1999999988263581432726019999999840536459575330199999997861278000236301999999971687093519281019999999630121113474550199999995233314846126301999999939437087505809019999999241991740183520199999990664910132444101999999887061305145537019999998660749786908650199999984484978862590501999999825263540893445019999998101580165306660199999980363875918195201999999811433621831996,
   1999999999995924166536019999999999884718803660199999999997502259822501999999999951948826851019999999999138277177470199999999985270799245401999999999757140120333019999999996109184838620199999999939148378789401999999999067939359027019999999985986493536470199999999792841424663001999999996985264270895019999999956769806813330199999999388755473501501999999991473932819654,
   2000000000000027571438020000000000000448259020200000000000007164803102000000000000112527410020000000000001735225010200000000000026243233202000000000000388655004020000000000005623787290200000000000079250650402000000000001082342989020000000000014215202610200000000000177184227202000000000002043605398020000000000020574091760200000000000148440018301999999999999755181541,
   2000000000000000000851020000000000000000020220200000000000000000455502000000000000000009860020000000000000000206490200000000000000004204402000000000000000083496020000000000000001621130200000000000000030825402000000000000000574775020000000000000010519930200000000000000189137202000000000000003342182020000000000000058068970200000000000000992267802000000000000016677703,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999402000000000000000000001020000000000000000000300200000000000000000011502000000000000000000333,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2109896586166492022667021692666630608538057080223051492696422501264102293146580293915705930023566265900002644398700242038323270669485354202483812196923778398084025462812230338158276830260713525503052190125202665702071294914504146027212983550695426053460277323615883720447380202820829710597327203072028634025041438561472790290029460996315440464902930870138367989961655,
   1638684814652870784345016386624476519561354920164219506089361656696101649477924544226014497016606781325130421028410167593117251696468539601695337668497912538679017189603403936673468890174682122582952395044001778899207348369160099018151278873207064140090185539385066863912113601899535352999358653707019473414686803809595150199855172981265858078902052856282986831384939,
   1909218946152803199659018881892635877575798330186658130028287740461301844590996702281900306018224327716963243627140180033818746057488033901778554328456175303889017573418988680171521240173697304680164047234001717728927091642588214016998970182728132291800168376821290808528818001669633704031831138597016577816939097902474430164849395459477542655101642042272827531771702,
   2084775682426962159152020835284671684699644650208116198081410030116202077598404921523810470020727685906354944343270206661366030294060799802059086582133292455078020501536946533384378020203979615718977811135302028011302399525266460020148138669700482119990200023707703810018560801984333565629615932609019671761005068087104710194885810221699506222901929493933863733588745,
   2026701441074656971046020312786295175796710770203604041733251961391802040940736460026044310020459263752818643998500205093708858269034712702055905828150788009547020607590995901777044720206541744921513159673702069796083042908920264020738056179162945869090207735296270202342918702080342325354437857422020826763394376249980900208425730149698894045102084988508496701009874,
   1991787679301466180794019920270014729837931090199244945971047772046701993076928902588332620019939307675381282508920199503135906790721678001996397618303369851360019980464688011382320320199999229829575806490902002246400297153174048020048164109385982401720200770575102012698671102010913083917102961988020144318005918678358080201824954333794049116302022347780083975408283,
   1997755956795691901549019973613840476404885550199693502182932823217401996479751318908243689019959996542232919469220199550012875224480076601994987993469347744459019944715748501574568220199396077424386478965801993467109893451232745019930037297310293058680199258539083807338874001992228401750677441667019919505242012891789620199177083142117059851801991709520779656401472,
   2000157274832729734592020001466184142558984020200012745936149186205102000097934438562928370020000560042334486649930199999947107517630575801999926005377830191849019998331812776809520730199971852230477401108301999579557662403797240019994138894760824156450199921927111824562206001998993696417834685840019987354992284203592780199844346245968767068401998116935281506180878,
   2000025543418499250306020000314541792321689820200003829194606000491402000046100319199927931020000548964275528303950200006466160469574788302000075330699706762802020000867800629090010140200009881430701302723502000111152014312223755020001234106398197415030200013509094730268704702000145561408304943514020001540430911312882810200015959566451078724602000161105235850550990,
   1999999838442886335333019999998981662057989090200000000263791969334502000000168624182895351020000004171478835764070200000077414343049792202000001271105441954726020000019456943327388620200000284225118507358302000004012162713989674020000055140048993369320200000741338137349151602000009782360466850906020000126984035890825350200001624266815181183602000020497561418984027,
   1999999988506299064636019999999843699056863470199999997901879950682901999999972200299484039019999999636501099569720199999995311204861415601999999940368958571652019999999252883768181930199999990788718705067501999999888420134899802019999998674976799140750199999984623913866876201999999826467358169816019999998109511530406310199999980370133262742001999999810325209857647,
   1999999999996271574647019999999999891233164100199999999997617030527601999999999953883565564019999999999169804087420199999999985770540365101999999999764877902529019999999996226550370690199999999940895832005801999999999093516898916019999999986354941669530199999999798069078270601999999997058361075180019999999957777472174290199999999402453328279901999999991657557018197,
   2000000000000026676514020000000000000434195980200000000000006948002802000000000000109252455020000000000001686833430200000000000025545515102000000000000378874614020000000000005491236240200000000000077529359602000000000001061261672020000000000013979290430200000000000174956348002000000000002030890292020000000000020700638420200000000000155061935501999999999999922840249,
   2000000000000000000802020000000000000000019120200000000000000000432102000000000000000009375020000000000000000196750200000000000000004012902000000000000000079820020000000000000001552020200000000000000029551002000000000000000551714020000000000000010110120200000000000000181982102000000000000003219411020000000000000055998410200000000000000957944002000000000000016118533,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999302000000000000000000000020000000000000000000270200000000000000000010602000000000000000000311,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2106016678132416802954021652449931670718743840222638297495778036646602288938620430176588735023523794748549220541410241613613932658588421202479606336365959222219025421595147882720339150260314196826992090121302661882435339934572729027176981418953837582250276990124087061601750102817805597458508715343028607338623685255137860289802477009160482876102929040594104877666873,
   1638807447165754387776016385556481041237183190164184489601300854798401648872214146274161797016598066831884263663800167478600143036916386301693913214294687891958017172536582221954963720174483216353190021015401776630559951622281016018125855270756895711210185258683003411209585901896475978154439676509019440453413688860702830199503775557687888559902049146644134629060751,
   1910595928249044043115018896112912168495513700186803599506128765269901846064707923753863977018239106551190820336720180180430323920668737301779991758040062971955017587328804492057644950173829912865149575330401718971137880185633164017010360532200298539480168478463437561187291001670508154929096062095016584951220638265871590164902784602038730663901642378891637119793025,
   2084821078122127297812020836455319039023245520208135617134730919222302077874657219087028864020731312126957062039190206706622596684808236802059631827408682825279020507934181210493287870204053112608684309263702028841165978179249441020157370787148001042400200125082728448874423601985433726067722973509019683571819702065496890195011322705391923446801930814824062534532506,
   2026403852747651650740020309672718749635344170203571810705199572676802040610767539776090413020455925158333631798200205060356981748096424602055577325133433312381020604407034369942764630206511463053677900568102069514646556893941158020735516482912028341160207713276183688357648002080162341441991339526020825430883072457989740208417728087933152162802084968105995571274777,
   1991777696996365908900019920055925045954552590199241515789315235438201993028287120821818311019938663869550588249860199494992084823739307301996297917494644630014019979274499416364246810199985309224458751981102002086361714217044090020046351557806327403980200750319336565707078902010689471389478657967020141877476169526250010201798606145277556605902022066304505889523814,
   1997781081443353734133019973887033411895937180199696438336841706562101996510927013216909607019960323322282243334260199553390606942664497101995022369483083746513019945059460829566638880199399443062031686808601993499232801389643718019930333921614222293680199261155986994975481701992249943624296230364019919662121915503041580199177935668399861910901991709506297026810506,
   2000157725098655027946020001475738092270361720200012903754219365952402000100265255052152127020000592288113595142530200000374036922401345301999931478135432184233019998400213583643332870199972689531068778514201999589626847810461686019994258109191910042920199923318815709936748401999009733373012966358019987537544587817618560199846400082288494797301998139780098052356092,
   2000025180887830023060020000310318924704402020200003780625812117380002000045549051631840333020000542794415955853010200006398146548756101502000074593430864569763020000859959870431780910200009799896339977825802000110327139976411025020001226051947386029710200013434215842512657402000144915800726796751020001535574682465221040200015933799248111442002000161155381544982007,
   1999999835711893576347019999998929558721322580199999999396614036525202000000155247954032036020000003975201574292230200000074636930008486402000001232899772430929020000018943436244853740200000277458319359650902000003924528147981906020000054022763470271300200000727297543705641202000009608289875219605020000124853667625921010200001598518425164330002000020190159266888546,
   1999999988744649101411019999999846807754946730199999997941830194351701999999972705806603669019999999642792599104620199999995388111833791101999999941290386884745019999999263671795359590199999990911596173667501999999889772310608465019999998689186303604740199999984763475037483501999999827689634045245019999998117804434210850199999980382482789103201999999809311410105816,
   1999999999996603742775019999999999897493967480199999999997727716661301999999999955754242754019999999999200349182970199999999986255539516201999999999772398430068019999999996340769287770199999999942598452824701999999999118465651747019999999986714704859950199999999803178568687401999999997129874203139019999999958764232439560199999999415879489564601999999991837706829573,
   2000000000000025808726020000000000000420542400200000000000006737239102000000000000106064217020000000000001639650730200000000000024864046902000000000000369302655020000000000005361188070200000000000075835096102000000000001040415063020000000000013744219340200000000000172700312002000000000002017150799020000000000020803196620200000000000161204439802000000000000081707534,
   2000000000000000000755020000000000000000018080200000000000000000409802000000000000000008913020000000000000000187430200000000000000003829802000000000000000076299020000000000000001485710200000000000000028326802000000000000000529534020000000000000009715500200000000000000175084102000000000000003100917020000000000000053997680200000000000000924739702000000000000015576967,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999940199999999999999999999301999999999999999999999020000000000000000000240200000000000000000009802000000000000000000291,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2102147268244793174895021612318267079353005160222225733862237724333602284734608478123785147023481337754594522656560241188778320837070933602475396408731398378489025380308320377839089860259913872138980806218202658049802336875222448027140818720703724669120276654721415396239163302814759362433939265792028580401569971431087070289572702950011250087702927180450121858829346,
   1638944841305139069109016384645955356263339830164151135508705235909801648283880443239096488016589532237592492842810167365927934792637716901692507500513320880701017155658277514054310340174286187297276395892301774380403521748830075018100611683610852986500184979710685434773042401893432978110832590506019407644458634651520490199153765034172441192302045449294595408924983,
   1911969499540928408192018910306864584379587660186948892302317537651001847537600482010787522018253887447655391171700180327171973996172926501781431644079776002761017601275258601830754520173963012258323469121101720219538019638304695017021825709281057067120168580983436420816281901671392667868094440604016592198682819103549560164957426825009000654601642729194556041830874,
   2084861900646724002552020837576437891667377420208154506026289040206902078145297187786700160020734879569029912825740206751270045916809716102060170827201494921721020514268072835363939650204125974339679331114002029664737746408195372020166541403631178235520200225865522408292557201986528281365750937178019695330672114401264590195136365770181649376801932131615500739894150,
   2026107270884556485858020306567498288901079230203539642974693300830002040281197168763965000020452587891540979159890205026988767392156530702055248333768892682853020601214672708015680350206481059619437356769102069231598070616129968020732956535243401277150207691011032479672826302079979473989327908419020824065188271823299460208409351110723232081302084943533853134093719,
   1991768424377031327064019919849909819674528950199238176098166440131301992980645554497432238019938030977176043956720199486965873856524218101996199468876867975987019978097482527636120050199971525476022232020302001927727004278271879020044553212251568903550200730205204680307325802010467247631479534534020139450304123869852010201772383499242637470302021785975021682356360,
   1997806056058271622344019974158802768978178500199699361497239591819901996541990497892471100019960649215715968194500199556762456297476192101995056723197119755849019945403385319156029300199402815891704617290401993531485589614429988019930632496085597924080199263799598783468269701992271831162815996365019919823303195226711740199178840163288644753701991710105096531521974,
   2000158145563997663700020001484920069237996270200013057029513587447202000102541623477666132020000623892080119423340200000793515006683326001999936865604376114800019998467651311346214490199973516099241684006401999599577991301997718019994376042460949123670199924696804240080179401999025625614113281350019987718593737654551030199848438574794905767601998162471381037700885,
   2000024822184767443942020000306137161150649930200003732488378873900502000045002186267547207020000536667908073233400200006330539166262616602000073859701819248987020000852146110301151440200009718510200598989202000109502085514779684020001217973932287848120200013358825327183636402000144261665866767072020001530591930199586750200015906277399591431702000161182274083708035,
   1999999833116882044874019999998879387364777800199999998556068211286402000000142229887493822020000003783640701092000200000071920482308524002000001195469036530850020000018439627399762670200000270811122766094602000003838347866569579020000052922918156796540200000713463240587609802000009436625667748822020000122750970989945120200001573083500752188802000019886251537535948,
   1999999988978695259220019999999849863271853560199999997981136487916701999999973203693859428019999999648996344504790199999995464041422314001999999942201396562504019999999274355517420990199999991033531054596001999999891117593682462019999998703374170359730199999984903597251284901999999828929400214941019999998126445068126430199999980400733815056501999999808389657747670,
   1999999999996921199143019999999999903509410060199999999997834442526401999999999957562705173019999999999229939385640199999999986726182222901999999999779707130541019999999996451916749620199999999944257265243201999999999142799343968019999999987065964105380199999999808172242508801999999997199833543872019999999959730461186340199999999429038531233601999999992014436970661,
   2000000000000024967318020000000000000407287460200000000000006532362302000000000000102960703020000000000001593651650200000000000024198532102000000000000359936061020000000000005233619020200000000000074167851002000000000001019808277020000000000013510142860200000000000170419509502000000000002002452664020000000000020882948370200000000000166887716602000000000000232115034,
   2000000000000000000710020000000000000000017090200000000000000000388602000000000000000008473020000000000000000178540200000000000000003654602000000000000000072926020000000000000001422110200000000000000027151002000000000000000508204020000000000000009335530200000000000000168434702000000000000002986559020000000000000052064570200000000000000892620702000000000000015052492,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999940199999999999999999999301999999999999999999998020000000000000000000210200000000000000000009102000000000000000000272,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2098288482348651734601021572273028000876845770221813816956686506321202280534707589039837453023438896653900120240150240763834707226615661402471182604446814825383025338953713297772833340259512571533477082143202654204375778625336612027104497496758490297370276317428130232880523602811691204540722291349028553215812594937434110289340157340502793532002925289881381033167739,
   1639096927923184920107016383892274501441789080164119438334292185829001647712877427957499769016581177179831252582880167255098073473195611201691120513199361430437017138968473974136247850174091036563326249545001772148763191456213254018075548504281263329530184702473483569115627401890406421226359210532019374988652208333240630198805151175381154222002041764346334227079314,
   1913339611320957467607018924473946633060210310187094002383719108607701849009608708034773965018268669700586622000760180474036199191334724801782873907807305674785017615257532124954907650174096594434046736227001721474041709010821071017033364849394989249700168684372670537782738301672287157964357799105016599558499988531564510165013314210349940487801643093106873711967772,
   2084898176238051672957020838648272532881722720208172866970720733065202078410344214384634797020738388394114962692660206795309623911117901502060703589831346716646020520538659009226264740204198200793222463744902030482011220167034904020175650398310029577180200326054292204047566401987617207545805722241019707037260818429173120195260935778327104028001933444265588570042407,
   2025811705757643172897020303470757550949455650203507539991693829956102039952041958643852316020449252139213603290990204993606281200993953602054918876578955324991020598014153153448439740206450537191448992678302068946964575292884632020730376615951800443750207668503682041216476502079793751978658089510020822666599278695522040208400602065174263759802084914819649245781047,
   1991759854957188218502019919651903777082681110199234926252411419349001992933997956330983714019937408939235169274540199479056733183636477401996102267696175576832019976933597974584233920199957878288910656893702001770494364275968874020042769067838383427180200710232804819796305302010246415249554352473020137036533424159073430201746287019852593523702021506799850087693953,
   1997830880283598009869019974429142016749705940199702271565409668440801996572940415598226542019960974204926838213700199560128203962737925501995091051961841081147019945747490738676413290199406195552804066774001993563864169137167673019930932975107007803450199266469417890423150601992294058936402173455019919988727856185440490199179796015951222772101991711310836231594302,
   2000158536691698373263020001493735267127929820200013205819424258599202000104764168412703711020000654860923876643980200001205612224745459101999942168513066390422019998534133335040184130199974332007862459283001999609411791453799799019994492701007604052060199926061133579774694601999041373589764916682019987898142756017361060199850461735508096687001998185009031308588408,
   2000024467288375480772020000301996334357464780200003684781266239016702000044459721555953833020000530584854112986000200006263340854738416702000073129556714662354020000844360018933308780200009637281708574633002000108676976967722102020001209873977670634330200013282943536165941502000143599252679292828020001525485638263234180200015877036020163350202000161186319853311759,
   1999999830654537295138019999998831105196954590199999997741611960897502000000129563219931924020000003596713246865350200000069263997889818302000001158801317503840020000017945377268612120200000264281921184700202000003753603658413758020000051840310461545940200000699833019199147202000009267344310580882020000120675702010288420200001547959597815226102000019585814839597842,
   1999999989208500670075019999999852866320758290199999998019806560537701999999973694040325101019999999655113074943830199999995538999440175801999999943102014497004019999999284934674776220199999991154512537880401999999892455755223684019999998717536404035900199999985044217201137401999999830185712290890019999998135419931841920199999980424699554839501999999807557436304521,
   1999999999997224456272019999999999909287457370199999999997937329101801999999999959310752559019999999999258600963740199999999987182845091501999999999786809311917019999999996560066339800199999999945873272867901999999999166531443327019999999987408897189150199999999813052407306401999999997268268525080019999999960676526705900199999999441934968965001999999992187801551099,
   2000000000000024151554020000000000000394420620200000000000006333225702000000000000099939952020000000000001548811300200000000000023548676602000000000000350771753020000000000005108504520200000000000072527593002000000000000999445951020000000000013277205480200000000000168117172202000000000001986858963020000000000020941032430200000000000172131269402000000000000374383919,
   2000000000000000000668020000000000000000016150200000000000000000368402000000000000000008053020000000000000000170050200000000000000003487102000000000000000069695020000000000000001361100200000000000000026021702000000000000000487692020000000000000008969710200000000000000162025302000000000000002876202020000000000000050196960200000000000000861554002000000000000014544609,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999998020000000000000000000190200000000000000000008302000000000000000000254,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2094440445380728802239021532315596977540990150221402561859495300111302276339080177644102474023396473175658387402930240338801307191630257002466965113472908519940025297533288557907491430259110315081245889270602650346359048014771324027068019788168903035180275978264509411966775102808601323103410526735028525783288401490526860289104858762660383387502923369063597788958635,
   1639263637467216624552016383294808743178148690164089392546006815409901647159158477257371073016573001289366594927020167146107931404816434401689752237600762032650017122467147289015594750173897765210403573896001769935663167437650173018050666115748416415440184426976671310384654001887396374878910602109019342486815194045584430198457943649371710566302038091910373351559031,
   1914706215284918593829018938613615712091319300187238923754102026500201850480667276226309506018283452607335512202990180621015529939542352201784318470687595421253017629274808031223963610174230650979980447607601722734563223338371993017044977088116143040080168788622518089940892501673191540216001831434016607029844619770747540165070438814097766679601643470553547579297283,
   2084929931237273070854020839671068605378563390208190702199364462910702078669817884411122194020741838766054139518990206838742602628382299802061230123907204562237020526745980497599398310204269791884689717671402031292980278499205705020184697654162070484870200425647284023647620601988700481037579635486019718691288467346332740195385029133645234887601934752732148342523883,
   2025517167500417714341020300382618881060283690203475503192002489642202039623318381316724051020445918086769001493260204960211576289888092002054588975965829864288020594805716866659277890206419898333049546725602068660772986014833431020727777004266568995890207645756994381371977702079605204381822734956020821235405555829594930208391483802772937403702084881991037028385619,
   1991751982257125455102019919461841636838843520199231765605968477501401992888338061145985464019936797696429727032970199471264118314353596601996006309150116199847019975782805790394252120199944367360690950091202001614661909292665723020040999118756890744540200690402225152380925102010026976737639150613020134636206501772528490201720317318420755388402021228787075379366232,
   1997855553780866594067019974698044833706464670199705168444977106655701996603775434746933879019961298272586108350060199563487633576524689801995125353158671759897019946091746175996791700199409581687958999222301993596364482970428937019931235313370787184960199269164945948841620001992316621541700099727019920158338131566170670199180802617395633476601991713117187141044533,
   2000158898940914069721020001502188842361667680200013350180989814468002000106933511220723023020000685201307528619520200001610398826907533601999947387588740931089019998599667029001698920199975137329918865601001999619128949573989371019994608091316219725940199927411860534935313401999056977757142610922019988076194773671353500199852469577776277543901998207392965520626400,
   2000024116177503941567020000297896273599852520200003637503384589503502000043921655269524085020000524545347466513650200006196554034995134502000072403038317380053020000836602249984736460200009556220093776246302000107851938112239839020001201753682565115850200013206590533727821302000142928806960141495020001520258756331014680200015846109863863291902000161167921502540932,
   1999999828321603084375019999998784670124605940199999996952710982275402000000117241283284912020000003414337325025950200000066666486746992202000001122884829806320020000017460547719056020200000257869121363069702000003670277453097828020000050774739106372710200000686404681945077002000009100422350533805020000118627617063254950200001523144269437740602000019288825671659757,
   1999999989434127878293019999999855817609885140199999998057848112025201999999974176925136513019999999661143535875190199999995612991847878201999999943992270259485019999999295409051245360199999991274530470110001999999893786575804171019999998731669141046030199999985185273361375001999999831457649383117019999998144715828345960199999980454197061017301999999806812276983655,
   1999999999997514011392019999999999914835850010199999999998036494121201999999999961000138685019999999999286359546190199999999987625895989601999999999793710164802019999999996665290093510199999999947447459250201999999999189675162779019999999987743678724240199999999817821332099101999999997335208117776019999999961602792045440199999999454573260523701999999992357854073714,
   2000000000000023360718020000000000000381931560200000000000006139685702000000000000097000040020000000000001505105120200000000000022914188602000000000000341806644020000000000004985819200200000000000070914269702000000000000979332272020000000000013045543110200000000000165796379502000000000001970430194020000000000020978545540200000000000176953939502000000000000508825182,
   2000000000000000000629020000000000000000015250200000000000000000349202000000000000000007653020000000000000000161940200000000000000003326802000000000000000066600020000000000000001302580200000000000000024937202000000000000000467969020000000000000008617540200000000000000155847702000000000000002769714020000000000000048392740200000000000000831507502000000000000014052830,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999997020000000000000000000160200000000000000000007702000000000000000000238,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2090603281366813651703021492447347893275327930220991983570103809074402272147887917173388413023354069042436029957280239913696278804560350602462744125297351187584025256049004438501086040258707122828539711046002646475955409128742093027031387636131968524310275637250846159733179802805489917744282217172028498105938685734270400288866825857902859058902921418173230866704921,
   1639444899984570065969016382852923625240498650164060992557486701056401646622676356418071801016565004190196612703900167038954807121112348501688402658171420427722017106154264702368526020173706374208786096445001767741126732488557382018025964891475960716110184153225425108241205801884402905466705842190019310139758588568013540198112152027482244281702034432096790364677683,
   1916069263532642282306018952725333120030765490187383650454288894011701851950711206288876697018298235468397002491190180768102524463174564401785765254421526378912017643326271178006381340174365173497449868689101724001016917612380924017056661561209929711570168893724352723839029901674105729508320599696016614611887358467888960165128792666845546473401643861459207989225955,
   2084957192087345866697020840645073083243845820208208013960048595825002078923737980058068455020745230850969218529750206881570279870341429302061750438325506009189020532890081212915510750204340747563416861022202032097639162171642383020193683057970977815170200524642783638871473301989778078677761924512019730292461851404843360195508642281516392446401936056973414867882550,
   2025223666107851714090020297303203213446129010203443533997257077406202039295042768735338303020442585918265681334880204926806692837056172602054258654211445733229020591589603922297655930206389145598150289177202068373050140528053634020725157978837841043080207622773827898368150502079413860158614777253020819771896706333436770208381999179196072539202084845075740866832511,
   1991744799804149866315019919279658115325007050199228693511921266844601992843659586495164326019936197189192377444840199463587481042769359601995911588388378457056019974645065419465089700199930992381926910230402001460227673286688165020039243358277721502270200670713543617788409402009808934477767203292020132249364582399058420201694474993455561739202020951944647719519521,
   1997880076229820600538019974965505106053407750199708052041892908959201996634494249351708605019961621401642230495930199566840531730355272001995159624199995501981019946436121038078602150199412973943028155288501993628982506169588157019931539465879942944250199271885687521855163401992339513602040833704019920332076486289422130199181859360503099526501991715517833619551663,
   2000159232767017855989020001510285914039820550200013490170893055640802000109050270028503254020000714919866197603720200002007944854435718401999952523557406582194019998664259765873540460199975932138510742038501999628730169595364866019994722219914600292830199928749042539039168101999072438581818782986019988252753028264542770199854462116259199219001998229623115968161336,
   2000023768830796136893020000293836804823982330200003590653595817248202000043387984517160651020000518549472830911810200006130181017653034002000071680188034660092020000828873440726137940200009475334392562485602000107027090482650871020001193614620470641220200013129786098490205202000142250571364352460020001514914200157456210200015813533325255666902000161127477948635742,
   1999999826114880635790019999998740040744594540199999996188839116705502000000105257503906218020000003236432123175440200000064126970851443202000001087707918462891020000016985002005751900200000251571144329165702000003588351321474284020000049726004135561350200000673176042594491402000008935836417612158020000116606472909584190200001498635066394066002000018995260428357288,
   1999999989655638837263019999999858717842416900199999998095268811073801999999974652427461962019999999667088478576300199999995686024746573801999999944872196006895019999999305778472788040199999991393575337624101999999895109845248856019999998745768646838170199999985326705953766001999999832744313686074019999998154319858998340199999980489047166909001999999806151758019579,
   1999999999997790346840019999999999920162109190199999999998132052148701999999999962632572390019999999999313240136110199999999988055694220801999999999800414764655019999999996767658525020199999999948980788217701999999999212243464366019999999988070480197020199999999822481247823801999999997400680841004019999999962509615050440199999999466957806060801999999992524647435170,
   2000000000000022594108020000000000000369810210200000000000005951601802000000000000094139076020000000000001462508930200000000000022294778802000000000000333037642020000000000004865536970200000000000069327808102000000000000959470991020000000000012815283360200000000000163460063002000000000001953224358020000000000020996543800200000000000181373925402000000000000635739917,
   2000000000000000000591020000000000000000014410200000000000000000330902000000000000000007271020000000000000000154190200000000000000003173602000000000000000063636020000000000000001246470200000000000000023895702000000000000000449006020000000000000008278530200000000000000149894102000000000000002666967020000000000000046649910200000000000000802449802000000000000013576683,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999997020000000000000000000140200000000000000000007102000000000000000000222,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2086777113419146345377021452669645940060705080220582097006608364056802267961291734511911778023311685970118089949140239488537722215760518802458519828927819914091025214502815508823028470258303014796283384140002642593367998653312298026994603081900062082520275294407448144146588702802357188373632029693028470185709092383102750288626077326046148084802919437387472417520311,
   1639640645127441636032016382565980016583147770164034232728527663986801646103383223644705631016557185499593755292250166933635925756027374501687071758574748384482017090029785046242225670173516864440233094952901765565176247659703631018001445195426698708910183881224824462006465701881426078408595892760019277948283597442613650197767785784220626119002030785014716315319447,
   1917428708568734639938018966808564067472593980187528176562304399221201853419675865088336079018313017587432333788720180915289769034113090801787214180948879674154017657411108343270405120174500153601806556675501725273317230693367863017068417404674859047570168999669543994564344801675029640618369925090016622303797069939474450165188367774224974647301644265748163043814943,
   2084979985330957799383020841570534250866975810208224804516879175956902079172124478070187088020748564817241167929910206923793979080708148202062264542268274446345020538971008197040776010204411067812541517484102032895982472295388891020202606500315088728060200623039116316494345101990849977709429537403019741840491894891828120195631771708886950735701937356948035821863985,
   2024931211436621903126020294232630072351708910203411633814928666846202038967231312719747785020439255816399701127120204893393658032231084002053927933476766175094020588366053300626490310206358281531133431704902068083822798027477342020722519817722831853080207599557037227663948002079219748255110018826020818276362455694986910208372151054119853195302084804101554411279621,
   1991738301133037019911019919105287931753579010199225709322575505283401992799956233278784794019935607357693305462430199456026269517684425101995818100513516184267019973520335724816771860199917753036253598921302001307189609825720725020037501778759106551970200651166827994195499902009592290740683207585020129876047691471989860201668760630706268701602020676280383514185640,
   1997904447328241018674019975231516926012394070199710922264417697193101996665095578875933680019961943575319526091480199570186687958210750901995193862529074518928019946780585050507882450199416371967099375217801993661714245871422268019931845387949042644100199274631150117081551501992362729767642979338019920509885619637208820199182965640060570210101991718506473760967954,
   2000159538621599495099020001518031563871259190200013625845459550604102000111115059699966066020000744023207090103800200002398320134525341101999957577143775453834019998727918915886338030199976716506840761636101999638216157968320128019994835093372795445940199930072737639640574401999087756537616511822019988427820862754128080199856439366911624160401998251699430413996528,
   2000023425226696436104020000289817750739236070200003544230714424635102000042858705756964204020000512597306354612030200006064224004770970102000070961045932330045020000821174212234585580200009394633449798311902000106202553391283218020001185458339561146780200013052549725403844802000141564785424325602020001509454851730997640200015779340440599314702000161065384384031333,
   1999999824031227906463019999998697176335889370199999995449478264817302000000093605401691864020000003062917894551300200000061644484072730102000001053259058415660020000016518604766029200200000245386425379583002000003507807475978319020000048693906924581780200000660144926439022402000008773563227454442020000114612026729226660200001474429537616188202000018705095406415715,
   1999999989873094906544019999999861567716408410199999998132076293561601999999975120626473578019999999672948659704880199999995758104371564001999999945741826390405019999999316042806257470199999991511638249998101999999896425362421855019999998759831313189370199999985468456913934101999999834044830070102019999998164219418655680199999980529074429571001999999805573504020730,
   1999999999998053930449019999999999925273542170199999999998224114654501999999999964209718585019999999999339267124090199999999988472590698001999999999806928073983019999999996867240654850199999999950474204201301999999999234249063057019999999988389470010690199999999827034347803501999999997464714766574019999999963397348407580199999999479092948423701999999992688233926805,
   2000000000000021851043020000000000000358046720200000000000005768836302000000000000091355205020000000000001420998860200000000000021690160502000000000000324461653020000000000004747631080200000000000067768116802000000000000939865450020000000000012586545920200000000000161111012502000000000001935297048020000000000020996043910200000000000185408801402000000000000755419591,
   2000000000000000000555020000000000000000013600200000000000000000313502000000000000000006907020000000000000000146800200000000000000003027002000000000000000060798020000000000000001192650200000000000000022895702000000000000000430775020000000000000007952220200000000000000144156602000000000000002567837020000000000000044966510200000000000000774350702000000000000013115707,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999996020000000000000000000120200000000000000000006502000000000000000000207,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2082962063733866146299021412983847584808143930220172917005354800802502263779451805370658581023269325667852428868600239063343679027939405502454292412885073761732025172896672551690622910257898010979262524162202638698799817252297866026957668166690325903650274949754636532943698102799203335180077071574028442024549517452960160288382631924306998977102917426884238056702169,
   1639850802157739995015016382433334159232793880164009107365550562099201645601230634556571198016549544828147324751130166830148439438980953701685759521687266322192017074093658772860467600173329236698256530071901763407833154446920677017977107382078778832060183610979852021057180801878465958144412435989019245913181631567410170197424854297158618756402027150772333921117282,
   1918784503303285485356018980862777687829723110187672496193520821672301854887496968487064942018327798271291156836740181062569878231825708101788665172451275371262017671528508258388669690174635582922788412230801726551378689205273685017080243754784111389440169106449457804208098401675963188219539774664016630104740886335856600165249156117387682453701644683344403460922893,
   2084998337608465560770020842447701681890543640208241076150027716608902079414997547634375979020751840835489456091050206965415049145462155902062772445201225702301020544988811603694874970204480752648844041716302033688005168931965306020211467875555737766450200720834646727214298201991916155781418215128019753335093652897788880195754413944269680791201938652615072094067960,
   2024639813205357835096020291171017573243653210203379804038319396717202038639900064783277687020435927962501320402290204859974486026377680702053596835801112857082020585135302879021000940206327308666749690243602067793117637961512555020719862798372235102360207576109473090333137602079022897602007024154020816749092633889417310208361942291029738248402084759096338584790565,
   1991732479786477904729019918938665813236596690199222812389515333003501992757221686359755494019935028141846820924910199448579928312284392501995725840581672384978019972408574995491722000199904649000451748608802001155545592821494502020035774371653987303930200631762135965469671702009377047686461630608020127516294659655436660201643174803209282639602020401801965776079804,
   1997928666791774816148019975496074590127026650199713779023105437438701996695578168082205009019962264777116845460250199573525894725382472701995228065619966264406019947125108257002738310199419775412488637949201993694555741329527284019932153035205068635060199277400844200604634601992386264715810531940019920691708467839672700199184120852792842588401991722076819777634593,
   2000159816952466336761020001525430836107722160200013757260656101523102000113128491810716763020000772517909128684890200002781594275370493401999962549071202183997019998790651846089711260199977490508205285392801999647587623554732777019994946718301896047100199931383004484972462301999102932106463276314019988601401723839174770199858401346966841432001998273621871919339768,
   2000023085343457718091020000285838930909123390200003498233508608041402000042333814808871519020000506688915781835370200005998685091465156202000070245650752569952020000813505169584879380200009314125920868960202000105378443949152318020001177286362891400280200012974900627734482802000140871685568051265020001503883559430329170200015743564889042322902000160982032283429807,
   1999999822067558860255019999998656036851602990199999994734118301817702000000082278589208567020000002893715949448760200000059218072099308002000001019526853862177020000016061222015383740200000239313414065375602000003428628270908784020000047678250188425240200000647309170445918902000008613579583717746020000112644036155380210200001450525230652850502000018418306810593782,
   1999999990086556849254019999999864367924704530199999998168278160914801999999975581601319566019999999678724840867080199999995829237085951401999999946601198465903019999999326201958178900199999991628710923824801999999897732935016250019999998773853655539840199999985610469858237501999999835358345677967019999998174402190851310199999980574107073337601999999805075185321636,
   1999999999998305215934019999999999930177247650199999999998312790088001999999999965733199246019999999999364464301370199999999988876928112801999999999813254944492019999999996964104036510199999999951928632559301999999999255704430547019999999988700813528350199999999831482788214601999999997527337523805019999999964266339688130199999999490982973477401999999992848665235667,
   2000000000000021130856020000000000000346631490200000000000005591254302000000000000088646605020000000000001380551430200000000000021100049802000000000000316075585020000000000004632074190200000000000066235086102000000000000920518591020000000000012359442820200000000000158751880902000000000001916701522020000000000020978024370200000000000189075536302000000000000868146314,
   2000000000000000000522020000000000000000012840200000000000000000297002000000000000000006561020000000000000000139740200000000000000002886902000000000000000058080020000000000000001141050200000000000000021935602000000000000000413250020000000000000007638150200000000000000138628002000000000000002472205020000000000000043340630200000000000000747180402000000000000012669453,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999996020000000000000000000100200000000000000000005902000000000000000000193,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999]]

theorem exactFTwo : check gridFTwo 574267970 3 (-5096256149) = true := by
  decide +kernel
#print axioms exactFTwo

def gridDTwo : List (List ℕ) :=
  [[
   2073970176221204055988021035770184331927990070213278686863106494098502161300281158979895084021888215317445616182500221506226176001918947602239745063725647808420022626069575240354119220228340270801410001530902301907936721351597389023179219830067723836630233127047354140974896202341807562985491312652023494178134271037090070235401768530394237728602355556618131471516524,
   1753574072631985672314017582281355418716374560176530284381724544865701774808154121974948900017867261495639747788000180101048624016098874601817586211195720743481018363499626554836740610185717055779619597474101879889967561895178992019043246721727841172180193026738513595211900301957489127829828276882019857416311984494439560201476003584914035974002044265856986651764809,
   1916787028383263980226019002598772173163210980188369051974113614254901867262954856757366967018511688143577669330080183560514997811885937101820772050984784302082018068701222472732673290179409785593620080303501782648932760814695605017727094908924330944090176445540238584008895401758049597961813927733017536394814191709001450175135447468288828209401751303733556295003804,
   2076880689628307921352020748170100961358275560207170811189168937726402067506605023958360894020621763544726190795880205569376415152344871802048048944630107269827020392467390490641712000202930758285448114973202018268174653617605005020061819376529071925740199311925375217260093001979167455406582001166019644305637885528975400194902876553610663877401933097624404808122272,
   2028159205437688524843020326067176330618853150203718225158966444100402041834757439291145380020465067447313770724960205113461473674449978302055649126195736738636020599759963495105347660206403663664804330427402067749019942588451677020710286732894041220440207378978776534594374002075946433977426660489020774138692930688882380207810992028205298500602077956421501634329598,
   1991968704219303665048019923065802675108885680199283705619732750352701993580903176707227755019945579649725510225170199578666748618455377401997283499488166280041019990624722070958788550200113456661359196177202003507178332366760025020061835710796920096440200916235032865875620202012436969520238492147020159952815364657433350201981914830857114620002023884121327142079684,
   1997553998646527543609019971435445259939123850199670301781627850342401996235975090406366784019957472372318440098800199524299693611872953501994730911022863669346019942201731700443547610199372156260008030732001993247464271233964216019928118562677052943480199243026034688445620601992119651998122261707019918983268971448843610199178572130352277081201991802184741495479937,
   2000152509863084965822020001375378760360243730200011309546084975478902000077225762519304458020000278051518690301040199996256576288141661901999879126975900656993019997750366526361116260199964782277858480036401999495055973588055841019993144230913095129220199910381184445604026601998861406067095053095019985857908626348912900199827606649181757687201997931969437020705981,
   2000028583477599483077020000349817203545363590200004233291811830609202000050667601674272659020000599850207315884620200007024308944725719002000081346981827780370020000931364485017495770200010537199220860882802000117720114707197677020001297379316900187020200014085754318923046702000150370642816769885020001574139473661381170200016095612563397001102000159786998091452915,
   1999999865603745600559019999999473412132322440200000008227852920407402000000289371327707714020000005921800309925470200000101952536043902002000001606119254329258020000023931286587607460200000342861850030125102000004767808173153129020000064730634426470910200000861353326392918302000011264329248115266020000145051351112357830200001841812526526988202000023085066710418269,
   1999999986436792540770019999999816827817389870199999997558160155507401999999967872484506308019999999582923715936930199999994660119972696301999999932620197942962019999999162871127484160199999989773294069229101999999877385374522863019999998561047123948000199999983535836632989701999999817440248885537019999998057411118313720199999980507523855492801999999822067621338509,
   1999999999993017724765019999999999831279008800199999999996573319924701999999999936446430140019999999998887692811370199999999981325494451401999999999696410403703019999999995192863257110199999999925570443081001999999998870081353403019999999983148278833490199999999752733752629301999999996426633973855019999999949098297447950199999999284866525520801999999990086556886659,
   2000000000000034663149020000000000000559125430200000000000008864660502000000000000138055143020000000000002110004980200000000000031607558502000000000000463207419020000000000006623508610200000000000092051859102000000000001235944282020000000000015875188090200000000000191670152202000000000002097802437020000000000018907553630200000000000086814631401999999999998305215934,
   2000000000000000001284020000000000000000029700200000000000000000656102000000000000000013974020000000000000000288690200000000000000005808002000000000000000114105020000000000000002193560200000000000000041325002000000000000000763815020000000000000013862800200000000000000247220502000000000000004334063020000000000000074718040200000000000001266945302000000000000021130856,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999601999999999999999999994019999999999999999999930199999999999999999999602000000000000000000010020000000000000000000590200000000000000000019302000000000000000000522,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2071989620073700446467021016122589862708794970213085791165781579891102159427014395701790610021870234810995754534080221335834962772803289102238153372798924024261022611445034443260186470228208522409317371883702300749673812769882315023169355274011896079820233046658551073286395802341195038310551061757023490033699162892382110235380587595133016364602355549772177969395376,
   1753349114928000156805017578428223591146099330176475554061417744269501774099056104331521231017858573314205707303460179998592763599379487801816411797105828359282018350334579871034947930185572155612589895944201878319814202499296004019026463621757266099050192849543722204490695901955639435618551287340019838312934668715977980201280716789012826077102042289385446481391587,
   1917883005604097005145019013649847947449457370188479281308373838395701868349906489310957204018522274547596998390150183662222069680688215101821734168152697319221018077639484025442885870179491027784523895068101783367242773318146788017733215692272963110490176494989765413148558301758416103182723382990017538687027783909658120175143839032135674438801751235739760875988531,
   2076982456231628662819020749865228378452169090207194889704944428890202067821486551474265441020625673649099530246740205616206235609655063602048594742062824072772020398692362882886635500203000491791607416327102019037384568231349021020070189345934199859030199401881681632194896601980123238944931241987019654351229289110449920195007359929596501126101934173236507303912695,
   2027868382573633182055020323057068843751775390203687422159127397396402041523314814565074341020461959165949533162800205082882242306673968302055353150007995113255020596949312806769043730206377583919355619927002067514046300117318385020708252094218301371800207362357198520633767302075823172890959799730020773391481159280681570207808910870294520914302077994576420840793667,
   1991952508010789784605019922782966273665666740199279527877840698332301993524270850067532974019944851933368767651430199569658253908212200201997175072992908653922019989348582067328730120200098713846782543358602003339565583410909648020059956953936568033710200895445971089300716702012209669968497370462020157495652764849645420201955641775415309975502023606207922410616829,
   1997580227844441183143019971718762472939058920199673325705589603257301996267846670314640477019957803781986975734570199527694981931264275101994765118240284393159019942539728777159045970199375418628421947926601993278036376137467694019928393961397481206560199245368675321960821301992137790448129406988019919099199551814905480199178944203321717484501991796653365062650847,
   2000153215829353732570020001388100102859867960200011505789253438976502000080014338450140743020000315662299017536260199996745444073205335001999885304697084530747019997826681399911183850199965707225723617853701999506082659608684313019993273759397139469870199911882357042540754301998878586477244156186019986052195583708002160199829778503395473649501997955973089252395141,
   2000028189611610977252020000345260078606187050200004181243208251477802000050081176507627493020000593338739199982440200006953153430303923802000080583228696910650020000923334877209598890200010454854741251126802000116901649782960971020001289576888470537360200014015758337131374002000149802853189072125020001570409740524342500200016085218348882907902000160038503330507770,
   1999999861658352311046019999999404226035669850200000007127071966424202000000272874616566916020000005684672713278370200000098649861425892102000001561269291772047020000023335004743459940200000335078679087754302000004667867539373151020000063466389096682430200000845581753150832502000011070153830859626020000142690831638179430200001813469434473390602000022748889941816023,
   1999999986711915553718019999999820388199100700199999997603543132379501999999968441779223723019999999589942944521470199999994745035282351101999999933625589408863019999999174478600647250199999989903238484821601999999878783239742848019999998575269139431720199999983668404965251301999999818485643420604019999998062398096341470199999980465456979492801999999820220904831078,
   1999999999993488012095019999999999839818394960199999999996720459438201999999999938885487266019999999998926904110320199999999981940011923101999999999705831478333019999999995334497990830199999999927662179927901999999998900467312129019999999983582868866690199999999758857630664101999999996511693143992019999999950263211139360199999999300599246443401999999990296084865609,
   2000000000000033555511020000000000000541872400200000000000008601148902000000000000134114348020000000000002052416550200000000000030787634702000000000000451883843020000000000006472858970200000000000090143298602000000000001213407878020000000000015638518920200000000000189748878802000000000002094342673020000000000019239051070200000000000097419309701999999999998544643259,
   2000000000000000001212020000000000000000028130200000000000000000623102000000000000000013301020000000000000000275300200000000000000005547802000000000000000109158020000000000000002101390200000000000000039640402000000000000000733589020000000000000013330110200000000000000237995302000000000000004177043020000000000000072091050200000000000001223748502000000000000020432900,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999970199999999999999999999601999999999999999999994019999999999999999999930199999999999999999999502000000000000000000009020000000000000000000540200000000000000000017902000000000000000000490,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2070008720454008291380020996458241110722809470212892594651348735704702157549422176107402691021852198193955077052960221164758849476036414702236553658098477650917022596729288025431393720228075761472013880966702299580385272077575327023159372622190033800590232965023026730093472902340569523569388552413023485755550213381882670235358046036543289935202355529234652535364489,
   1753134745943262482859017574682702677277446930176421905123111684821001773400700843147611737017849990586042373202720179897158963862742714801815247152385137465071018337261474303085355120185428105351017415210301876757350958709238789019009748270351210854920192672925171326110311101953794406760367917092019819244453643724411590201085655428217693063302040313885564909721016,
   1918977966150907488541019024698480856645557860188589567806188187294701869438280302345536057018532883927195325940340183764247863008328548301822700365287308697457018086627387041768780660179572852751500968860501784092211446976541255017739410922820786914210176545256693431438199601758791443401779301071017541073408462502091330175153221488073188289301751178048297249572696,
   2077079847252663214083020751514022238894006010207218483459813590577602068131355875204297474020629532539539891298000205662519062043902365802049135386265086030331020404866661454939792490203069734363090025134102019801917480349884686020078515623003141645900199491439388203309117101981075494101983991747019664366834411522530700195111603289174402829401935247111017333738929,
   2027578340637615488463020320052816631374310910203656655210722447384702041211978940833539677020458849141322713695980205052254942130921097202055056364117064082722020594127080715842288800206351351955778597806902067277175210785948073020706194665206513094740207345469464139546422702075696872558366062978020772610209891279415860207806454183798648018602078028650638040340495,
   1991937067073643444821019922508628976691886090199275444395437948634801993468669834211798744019944135355867560252020199560768560807613492001997067897800099368681019988085454931436593030200084104581931037005702003173304330754359969020058091666400622840130200874788868810439051002011983637887264592472020155050378167344592120201929476933658428007602023329240917557804541,
   1997606311752002523005019972000730261468939670199676337675963703865701996299619710220097295019958134476938861770260199531086478863951770101994799327922429223743019942878224752698909030199378691443035316241601993308774617855756301019928671707191494269010199247742294706827183401992156319696103732475019919219899682610247970199179373002593783198301991791782499155841662,
   2000153888162738487065020001400406728758828800200011697020238787400402000082743392857354823020000352577345115373990199997226297790819735601999891391375020150395019997901975723883330470199966620883455557089101999516986087089182042019993401960345511540930199913369433056928511201998895619457023212896019986244966112455828220199831935050971012027201997979825601304626854,
   2000027799731791421109020000340745257820275510200004129632315178386902000049499139377114158020000586869460313467020200006882379860595859602000079822609119762857020000915326269772103210200010372575607578983702000116081910299265200020001281736923544749130200013945077098056569702000149224426894553674020001566528358837792450200016072775510349736602000160263372248935301,
   1999999857877641051272019999999337340359093450200000006057569903237102000000256793708613915020000005452965232565830200000095416611429563402000001517294388222945020000022749587768272670200000327428484520308302000004569531882581873020000062221250454574730200000830034518339435602000010878575586789028020000140359942695633050200001785459187451546802000022416389807086766,
   1999999986982208972639019999999823889528627310199999997648219504520001999999969002827583934019999999596868790552430199999994828932859096801999999934620455452167019999999185985569070500199999990032352547985101999999880176411710238019999998589506567888050199999983802109172338301999999819556980628120019999998067852335276330199999980430931160846901999999818488165027930,
   1999999999993938885915019999999999848039886150199999999996862544298901999999999941246146869019999999998964925641500199999999982536823460101999999999714993759256019999999995472413439380199999999929701316515801999999998930120818957019999999984007413220350199999999764845786881801999999996594946103693019999999951404453311860199999999316026605720201999999990501738446042,
   2000000000000032480842020000000000000525111630200000000000008344810202000000000000130275224020000000000001996222940200000000000029986085602000000000000440789540020000000000006324848520200000000000088261084402000000000001191055151020000000000015401333130200000000000187770767502000000000002089315670020000000000019536953470200000000000107382411001999999999998772639002,
   2000000000000000001144020000000000000000026640200000000000000000591602000000000000000012658020000000000000000262490200000000000000005298702000000000000000104415020000000000000002012910200000000000000038021202000000000000000704502020000000000000012816880200000000000000229097002000000000000004025411020000000000000069551290200000000000001181937802000000000000019756542,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999980199999999999999999999601999999999999999999994019999999999999999999930199999999999999999999502000000000000000000007020000000000000000000490200000000000000000016702000000000000000000460,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2068027565736427311270020976778028081524428290212699106174678490459202155667591512195861204021834106310311430311300220993005909363310290302234945995675843661208022581923040072946028400227941994376525096698502298400127615130782483023149272358967622741230232882144754506783071402339931049280732023819023481343896512253222720235334144957478745758402355495006560370347085,
   1752930950062091074912017571044714438958391700176369337596647450519001772713096987582290326017841513482358594048680179796749784991924521101814092311011422501636018324280731185450548150185284909990354234320601875202635159748483060018993101309010501685040192496889892521287411001951954116987201902706019800211672051929786970200890827901357691969502038339444033482166300,
   1920071860279321592249019035744141499759861880188699905910009320293001870528018707647423272018543515693141096392970183866586424456119908701823670583007341617891018095664347127913154300179655254825431855772801784823784650026912051017745680092886866740720176596336360699095571501759175576901848903221017543553595179051652730175163591852320935966501751130636182954207755,
   2077172881267756887663020753116641549378350010207241593734245587080802068436222305513089214020633340270522199572370205708315019816385676902049670874010626102952020410990206805984483110203138484716969776625402020561755560543696114020086797979023628994230199580595706804320625801982024188094568927587019674352078265162445250195215602437420769373901936319201878415210857,
   2027289091592703116601020317054559236790432990203625925904539655729002040900767604446271852020455737568941036542800205021581689269330946702054758791100446048189020591293504821310138930206324970241068361993802067038431945857074478020704114701161767498970207328318115115327065902075567557886301735986020771795118910134061300207803624230513071063702078058664970826333089,
   1991922375075088351732019922242728086718446280199271454564656675338801993414094381005917024019943429864538389328550199551997206155638888401996961970077124469774019986835311975113800760200069628692730449328502003008394122146766439020056239858081522818860200854263983290448625902011758877559459820315020152617052586278519070201903421106144579188202023053230281882754901,
   1997632249845596936339019972281340213899901270199679337573216346512401996331292626509913590019958464437151580766020199534473939785524369501994833537160036058081019943217185790581621710199381974317804632742401993339674666987212086019928951752267426134750199250146373110893503501992175234171441564842019919345310512750176290199179857915514532936501991787565863281797907,
   2000154527356058127761020001412304121312189280200011883299127117503602000085413573957213977020000388803535954499600199997699209155798912401999897387742697609064019997976256820968685470199967523322226303669101999527766924072440298019993528839738130928630199914842462336488833001998912505373108140883019986436222214120963450199834076291607040618801998003526729076743496,
   2000027413819212397936020000336272604826285060200004078458531542935502000048921494632886389020000580442549184578270200006811991724926748402000079065178935429844020000907339472795410430200010290372884784733802000115261041164402209020001273861260202153160200013873733323276735102000148635638748495099020001562498589374579190200016058322071126070202000160462041098479373,
   1999999854257804646069019999999272706432017480200000005018735268272602000000241121046860935020000005226585934717560200000092251684852614602000001474181555960308020000022174884884938310200000319909544489014002000004472781881258367020000060995005794128870200000814709330212284502000010689570436501442020000138058438914222970200001757779382129075702000022087544032492486,
   1999999987247740474222019999999827332554858500199999997692197163785701999999969555706984594019999999603701925022570199999994911817078141101999999935604797917808019999999197391377075600199999990160619554016501999999881564577508393019999998603754255753480199999983936870413184101999999820653112626254019999998073757724421810199999980403726767774501999999816866479604556,
   1999999999994370996609019999999999855953463640199999999996999724398401999999999943530615878019999999999001789306770199999999983116382253901999999999723903577403019999999995606696607160199999999931689029278101999999998959057523749019999999984422116646660199999999770700854318401999999996676426101948019999999952522435660050199999999331153591570901999999990703576589071,
   2000000000000031438248020000000000000508830480200000000000008095472402000000000000126535528020000000000001941396640200000000000029202603402000000000000429921630020000000000006179461560200000000000086405403502000000000001168895195020000000000015163857900200000000000185740491202000000000002082808532020000000000019802786500200000000000116729492301999999999998989616717,
   2000000000000000001079020000000000000000025220200000000000000000561702000000000000000012044020000000000000000250250200000000000000005060202000000000000000099869020000000000000001927980200000000000000036465102000000000000000676513020000000000000012322440200000000000000220514502000000000000003878995020000000000000067096070200000000000001141471802000000000000019101166,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999980199999999999999999999601999999999999999999995019999999999999999999930199999999999999999999402000000000000000000006020000000000000000000450200000000000000000015502000000000000000000431,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2066046244215619910450020957082840696971243760212505334597029391846402153781609552078085145021815960006125818189210220820584243335240041802233330461925208649947022567026998720478181370227807227556098772304802297208957871698823691023139054974302022933550232798027767537643352602339279646591273287693023476798953653919846040235308885527250112292502355447089576744797271,
   1752737711163458184541017567514175329792623570176317851456890968731801772036252625098846798017833142168699991066950179697367730832392861101812947306409641951409018311392766507025569790185142574475178928375601873655723659263870701018976523374881751127590192321444878479301239801950118641694951487916019781215390255822500460200696242585725935477402036366147394797765875,
   1921164638476296627804019046786302439207365460188810290077987325593601871619064230667058190018554169256871964453040183969231802418220994401824644761897054032241018104749779012521751760179738228323017824850201785561908054914338401017752022692300809245340176648224075232612696701759568461616346693064017546127222933171486300175174947097408686113201751093479961690868242,
   2077261577016299002855020754673247233123191650207264221830617234432302068736095397557702557020637096899204167931160205753594263191046366802050201202379725975233020417062922739111342820203206741603334407046602021316881314813933599020095036188643012324670199669347882458503995501982969288461382949158019684306588932382170540195319353208099652816701937389463295663050376,
   2027000647268748506253020314062434883506704950203595235818534679000302040589698469632198388020452624643179400192360204990864589667419074602054460453448066728341020588448822014460826780206298441237074615869902066797841746801289206020702012457327146640210207310905695136996791202075435253828264314060020770946448751338172430207800423282666146589302078084640370561186300,
   1991908425682393078019019921985200825769429420199267557775933178703001993360538715734360251019942735406329801692240199543343722046001422501996857285932988837702019985598123816320975710200055285997080850660902002844834414576655033020054401537865138513700200833871560821210479202011535393150388616976020150195735794116900920201877475080521392725902022778185852491676273,
   1997658041621436869047019972560584141910356730199682325280284405130801996362863862448928411019958793642890219697750199537857123098422153901994867743075156121904019943556578372390562180199385266869852595426201993370732224928998786019929234049125042397910199252580393465169002401992194528326752575284019919475373379679577470199180398330783307494801991783997184202599944,
   2000155133898373996166020001423797727467495160200012064685667805522402000088025527018674250020000424347726978825090199998164249726265625701999903294532530525156019998049532020142887510199968414613413168932701999538425842298372311019993654403610454267600199916301495489879333601998929244602017369260019986625966012466419530199836202226473616351101998027076245735010400,
   2000027031854666043592020000331841979052614130200004027721197380395702000048348245841105087020000574058174281849440200006741992387254178702000078310992458391282020000899375278221750850200010208257425940306802000114439184857841978020001265951709162577220200013801749431485975802000148036760271855827020001558323657733934990200016041895686417893102000160634942363159179,
   1999999850795100191562019999999210276347693690200000004009965517916402000000225849176571939020000005005444036235170200000089153993142474302000001431917943107302020000021610746733715260200000312520151421405502000004377598350748840020000059787443632869400200000799603906714700502000010503114358773303020000135786074959919340200001730427608253626702000021762330181483369,
   1999999987508577185709019999999830718022646020199999997735483989398501999999970100495156972019999999610443029315470199999994993692521260801999999936578622152947019999999208695423486060199999990288023600445001999999882947435560486019999998618007204741900199999984072611917579101999999821772918526472019999998080098497781540199999980383628487463001999999815352979385591,
   1999999999994784975725019999999999863568834520199999999997132145712301999999999945741046288019999999999037526251010199999999983679131246201999999999732567127345019999999995737432716970199999999933626471805101999999998987292789298019999999984827180368190199999999776425423663401999999996756165893991019999999953617564318650199999999345985132379301999999990901657651848,
   2000000000000030426853020000000000000493016600200000000000007852966702000000000000122893053020000000000001887910440200000000000028436881702000000000000419277192020000000000006036680970200000000000084576410602000000000001146936462020000000000014926308600200000000000183662519602000000000002074905005020000000000020038022110200000000000125485275701999999999999195977273,
   2000000000000000001017020000000000000000023870200000000000000000533202000000000000000011459020000000000000000238560200000000000000004831902000000000000000095511020000000000000001846460200000000000000034969602000000000000000649584020000000000000011846150200000000000000212237402000000000000003737624020000000000000064722740200000000000001102310402000000000000018466172,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999998019999999999999999999980199999999999999999999601999999999999999999995019999999999999999999930199999999999999999999402000000000000000000004020000000000000000000410200000000000000000014402000000000000000000405,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2064064844101919030011020937373568747297080440212311288785565282482002151891563575182149504021797760129485454189380220647501979488507036502231707133579112846483022552041876111237964620227671467489839200650302296006933582209992525023128720963714418947820232712676158464358718202338615347273876233338023472120943725042273590235282268981557742972802355385486046902078050,
   1752555012622909090623017564090996510139976360176267446623837893751401771370175282036576857017824876804949714455280179599015248846100932901811812171450993305107018298597990896593958110185001103699001287138501872116672832893010314018960015100728495543580192146597082686837923601948288055939802666786019762256405797767136970200501907836649338604702034394082037981451655,
   1922256251462289139094019057824438225541202960188920714784244953641601872711359513519200767018564844030526911877410184072178047359850530801825622842509746201619018113883096582527630750179821767547141872192501786306527141874598842017758438208437772556610176700915115341223337201759970055132409012364017548793922801843512350175187284152440382304701751066555705623773490,
   2077345953398786305450020756184002111108329570207286369073034906788502069030984949636878379020640802485411435618640205798356975205661284902050726368758157569587020423084736253320715250203274503805234058545102022067277584384719483020103230029869438985070199757693193384382748101983910763063795697168019694229997577040240430195422851463813079801301938457849737631918817,
   2026713019362388754399020311076580473671871930203564586517798592237702040278789078004655959020449510557273154341060204960105739008952701602054161373561246860772020585593268466885701030206271767400365388912002066555429823783989868020699888188869251469280207293234749682424547702075299985382738995568020770064440683236476260207796853622723537596102078106597920413418594,
   1991895212563379956507019921735984341021282300199263753418069617380501993307997037761589413019942051927829354588220199534807635899241988501996753841419049418078019984373860386467471600200041076304928199553402002682624574955505915020052576713637130458890200813611836782383354402011313188708230746245020147786486325547343660201851639631553431151302022504117334441752556,
   1997683686595392175307019972838454078848350250199685300682560142212101996394331888042941238019959122074706321619860199541235790223225433601994901942821100507645019943896369297634298660199388568719471216214501993401943023958496120019929518550556903877080199255043841383339367601992214196638116672230019919610029812577508480199180993638491189759901991781070196383580479,
   2000155708274985793178020001434892957739908460200012241239271284991502000090579894330145734020000459216749651283710199998621490897789340201999909112476283426010019998121808655794755650199969294828588586252401999548963517087587704019993778658052173628700199917746583872409057601998945837529957990305019986814199751863591640199838312858195331057901998050473941541534020,
   2000026653818673579281020000327453235819865350200003977419595033196902000047779395797785574020000567716494170295440200006672385087895257102000077560102497227805020000891434460043615790200010126239874303739002000113616481450927885020001258010053988015210200013729147540377318802000147428059707828344020001554006754473694990200016023533644181128102000160782504762246574,
   1999999847485848280405019999999150002954870950200000003030666940767402000000210970744395157020000004789449894983820200000086122460324928702000001390490833100964020000021057025369664250200000305258612023987402000004283962243900951020000058598353724683670200000784715975692026702000010319183393605545020000133542605576932850200001703401449200489002000021440725661631382,
   1999999987764785678805019999999834046672671470199999997778087845590301999999970637270128415019999999617092794644380199999995074563968787401999999937541936896475019999999219897160147410199999990414549567702601999999884324695382641019999998632260568756920199999984209258948311701999999822915303978289019999998086859228691190199999980370425264040701999999813944847643361,
   1999999999995181436455019999999999870895438310199999999997259950389401999999999947879536359019999999999072166877730199999999984225503327901999999999740990469784019999999995864705240440199999999935514775206501999999999014841695485019999999985222802123660199999999782022043735801999999996834197745850019999999954690239899400199999999360526096882201999999991096039386364,
   2000000000000029445805020000000000000477657900200000000000007617127502000000000000119345626020000000000001835737430200000000000027688615102000000000000408853270020000000000005896488350200000000000082774229202000000000001125186785020000000000014688889280200000000000181541126102000000000002065685583020000000000020244080150200000000000133673671301999999999999392109199,
   2000000000000000000959020000000000000000022590200000000000000000506002000000000000000010901020000000000000000227380200000000000000004613502000000000000000091334020000000000000001768230200000000000000033532602000000000000000623675020000000000000011387370200000000000000204255402000000000000003601137020000000000000062428760200000000000001064414502000000000000017850974,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999402000000000000000000003020000000000000000000370200000000000000000013402000000000000000000379,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2062083453516645004214020917651101843231711190212116977612872598150102149997540987454381647021779507530456726380270220473767272661690966102230076087704134806117022536968388356698680620227534720702339068697002294794112794468971241023118270828261457238380232626094079201125951802337938183725749531948023467310095291736424940235254296622420375473702355310198985923199306,
   1752382837314507963085017560775083862406918560176218122962721585965601770714871924215042860017816717545329534990230179501694730071650054701810686938452002185296018285896809608620811320184860502504070306897601870585538575862931961018943577114902625482980191972353419100019279301946462434434566397491019743335513360003307770200307831987060071317602032423334194169478385,
   1923346650193401865344019068858025421988195040189031174519151080863301873804847317967686412018575539426978235525810184175419212154501173801826604765371261350164018123063712918959933860179905866787229725475401787057587202520336037017764926126253546947370176754404729964447559001760380314694082921435017551553321968916894040175200599903360213856501751049839017705082118,
   2077426029474883581933020757649070883262695980207308036807155699048302069320901001530525341020644457091622587093850205842603367541615132902051246370836108317494020429055577535344056380203341770138627811151102022812927545474353121020111379284072809687000199845628951039128670101984848580086630741873019704121938455819952750195526093096149073931801939524315938136985534,
   2026426219437055497671020308097131586623709910203533979554526842976602039968056848078309801020446395503311495969360204929307222632017210902053861573751685579735020582727079618591261060206244951182091807589402066311221354161883509020697742150861813502800207275307825842844888302075161777591350516709020769149336687866740700207792917543192709252302078124558833394127321,
   1991882729386930013315019921495015710425546880199260040878295418831401993256463521190784691019941379375270560361890199526388470534697011801996651632529748040042019983162490937736230740200026999418336087964302002521763880804464820020050765392289344368100200793485035698946246902011092268164534482100020145389361481443602920201825915521150420906002022231034300894151343,
   1997709184302820224717019973114942278088484650199688263667875829151301996425695199900755935019959449713436720942180199544609705589740571801994936133582384285737019944236525683578778750199391879490124616546501993433302827311229215019929805209649692333730199257536205180880559401992234233605336708451019919749221535519080910199181643230159038056301991778778642437076422,
   2000156250967428007794020001445595186093360840200012413019006893520602000093077315167029970020000493417411008084470199999071003897614964001999914842305000084204019998193094066864735740199970164039510025475801999559380627226017849019993901609205923829580199919177779571833770501998962284552672581122019987000925795671227350199840408190834486900001998073719623683232369,
   2000026279691493733803020000323106226442136850200003927552950342347802000047214946542524519020000561417657666447700200006603172945243287102000076812560373247521020000883517774501557250200010044330665370527002000112793068627581625020001250038051284885960200013655949468537324002000146809802038575689020001549551035245088810200016003272866027960402000160905153253666959,
   1999999844326432231528019999999091839849497360200000002080254571026202000000196478497494290020000004578515001935380200000083156022931818002000001349887644146419020000020513574259869980200000298123247291975002000004191854651660089020000057427527072163080200000770043275092049902000010137753645200189020000131327785628682750200001676698482511035102000021122707731462052,
   1999999988016431963993019999999837319241318860199999997820016579327601999999971166110185871019999999623651921505030199999995154436391772201999999938494754170762019999999230996090474750199999990540183100122501999999885696077340909019999998646509650848000199999984346738763795901999999824079200719297019999998094024824505810199999980363910237105101999999812639319401669,
   1999999999995560974101019999999999877942453460199999999997383276840001999999999949948131786019999999999105740864400199999999984755921536001999999999749179534019019999999995988595928180199999999937355048468201999999999041719043399019999999985609176213460199999999787493221959701999999996910553438912019999999955740857528720199999999374781294375801999999991286778938502,
   2000000000000028494271020000000000000462742560200000000000007387792702000000000000115891112020000000000001784851030200000000000026957499702000000000000398646878020000000000005758864050200000000000080998953602000000000001103653403020000000000014451793070200000000000179380394802000000000002055227613020000000000020422329930200000000000141317800501999999999999578389011,
   2000000000000000000904020000000000000000021370200000000000000000480202000000000000000010368020000000000000000216700200000000000000004404402000000000000000087331020000000000000001693160200000000000000032151902000000000000000598751020000000000000010945490200000000000000196558502000000000000003469374020000000000000060211640200000000000001027746002000000000000017255003,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999402000000000000000000002020000000000000000000330200000000000000000012402000000000000000000355,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2060102160487431703657020897916329368170187110211922409956477718001002148099629316556486607021761203061038077924000220299388303979819652802228437401696559054778022521807255496113515720227396993763308835695602293570554060346112158023107705074506572415470232538285740696406661402337248188966583658478023462366643386409826050235224969818100071018802355221232078552924556,
   1752221167612810221175017557566338006625662210176169880284124174951601770070348957570722157017808664538401270377520179405408509087859945401809571639173645638779018273289622509383342620184720775681185463642801869062376300620110173018927210041316110349530191798720761819133782301944641851545039991171019724453504724855781750200114023347068744189002030453989932008283452,
   1924435785863509496369019079886542628787318100189141663789592389988501874899470528394574201018586254859863404891870184278949352420133073101827590470983479218639018132291040332714796390179990520319610817284101787815033343430491991017771485928319704547140176808688139010689384901760799197205529170697017554405043754781756360175214891193220764082801751043305034023368660,
   2077501824461481619405020759068620109602174210207329226400007861268702069605853832829601929020648060782954052039180205886333680392266317902051761206607090318905020434975379951285541460203408539452328251965802023553814709045497597020119483735985513784320199933152500159672138901985782708038923456883019713982048929313877390195629074025827374025201940588816898052175664,
   2026140258922994733524020305124222477542688470203503416467989332409202039657519074797759499020443279672230984485490204898471115446274186802053561076240455492939020579850490166223672370206217995027853921988102066065241480989115936020695574598269391075920207257127472148082058402075020655537020441884020768201379441838182250207788617346427592817402078138544450393032658,
   1991870969823483923600019921262231948294891120199256419542328364728501993205932315519859107019940717694539810399040199518085744242333953601996550655203343763082019981963984050413312050200013055131557634560902002362251520943608900020048967579726243010380200773491371299221249002010872635334716852740020143004417332899997350201800303498396292163102021958946193276099400,
   1997734534298395800864019973390041211383642090199691214126488280344301996456952321094996002019959776540202362581530199547978636627885189301994970312574668215335019944577014965051661840199395198808451507908901993464807429255313991019930093979785498449560199260056975893771722601992254633752187011141019919892890470594672050199182346498775092513701991777116273562005164,
   2000156762453466852190020001455909749827667310200012580083600787961402000095518425760024206020000526956493221380680199999512859778981972301999920484748932804082019998263395595993112800199971022318110005265501999569677854850494894019994023263265998717580199920595135394231918101998978586075286705041019987186146624619544010199842488229874302920401998096813116100875123,
   2000025909453131055803020000318800798327146330200003878120433826808402000046654899372106356020000555161803992230740200006534358957473887302000076068415939023542020000875625960281336130200009962540028921639702000111969081705014776020001242037430906846210200013582176737351979002000146182249002147560020001544959620930053450200015981149908166391302000161003309037817838,
   1999999841313297324453019999999035741366455860200000001158152102033802000000182365282678628020000004372551972866110200000080253629927832902000001310095928656628020000019980248280452620200000291112392516165202000004101256803628228020000056274755938473140200000755583553161659202000009958801284868267020000129141370137965500200001650316280422070102000020808253507185052,
   1999999988263581485220019999999840536460552740199999997861278018113101999999971687093840465019999999630121119142230199999995233314944326801999999939437089175604019999999241991768027240199999990664910587261501999999887061312412029019999998660749900209980199999984484980581185901999999825263566130468019999998101580521342450199999980363880680806401999999811433680744846,
   1999999999995924166536019999999999884718803660199999999997502259822501999999999951948826854019999999999138277177530199999999985270799246901999999999757140120368019999999996109184839430199999999939148378807601999999999067939359425019999999985986493544980199999999792841424840701999999996985264274531019999999956769806886240199999999388755474935701999999991473932847344,
   2000000000000027571438020000000000000448259020200000000000007164803102000000000000112527410020000000000001735225010200000000000026243233202000000000000388655004020000000000005623787290200000000000079250650402000000000001082342989020000000000014215202610200000000000177184227202000000000002043605398020000000000020574091760200000000000148440018301999999999999755181541,
   2000000000000000000851020000000000000000020220200000000000000000455502000000000000000009860020000000000000000206490200000000000000004204402000000000000000083496020000000000000001621130200000000000000030825402000000000000000574775020000000000000010519930200000000000000189137202000000000000003342182020000000000000058068970200000000000000992267802000000000000016677703,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999402000000000000000000001020000000000000000000300200000000000000000011502000000000000000000333,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2058121052943562247847020878170140430394708380211727594698364396542202146197916207059000822021742847575112806149140220124373280397665372602226791153278026962313022506559201455824342620227258293287203658865702292336316432438798332023097024214491004292360232449255412691331422202336545396636652351675023457290829494226556620235194290003023338607602355118589678987257739,
   1752069985394861215629017554464654316320428360176122718344090694602101769436612228825953842017800717927068545770570179310158863980743967601808466304820509607456018260776824063439365800184581927969511275390801867547240934491967135018910914499413018805540191625705944766087150101942826381286392878495019705611168735156189700199920490203539352091202028486135153167045359,
   1925523609906363133738019090909470507329977200189252177119243253338801875995172154753529437018596989743616787315620184382762526854327264501828579899827802304055018141564490400286125180180075722407879203699301788578810489742772604017778117094858815668720176863760533696863498001761226659234239029281017557348707646215919240175230154822453215031301751046928426175690471,
   2077573357730752662126020760442818191319454530207349939239810520448902069885853961256545647020651613627144888038370205929548182329920461702052270874366833521129020440844080038085056050203474810627944091779702024289922920534432119020127543173702944027860200020261218801527560301986713115754655595283019723809969472874584170195731790202842844838901941651307887086036777,
   2025855149117296525771020302157986076211997310203472898784501620265802039347192929077809324020440163253809175853410204867599481851411625302053259903157009479044020576963734051406137850206190901377567593512402065817515311533096437020693385785931151027600207238696238392490403302074876644342130023111020767220812297247669570207783955344433431403502078148576238214234903,
   1991859927545538973350019921037570010852200700199252888794435348206001993156397546294716169019940066831183277876500199509898970854449327401996450905322644692688019980778307640221438830199999243231107519165902002204086596183694000020047183280871374021540200753631046573369112602010654293918569744380020140631708725335494050201774804299579021076202021687862321451963387,
   1997759736155940810948019973663743567211715940199694151951063303396201996488101801021716206019960102536407105247680199551342353758375387501995004477044698080574019944917804894219046550199398526304267359647301993496452655162439505019930384814643072240550199262605647296808573301992275391626657743861019920040978740986496520199183102838832154177801991776076849979255852,
   2000157243207097697217020001465841949471540730200012742491433927391602000097903859264187196020000559840753170306270199999947129415533543501999926040537472655999019998332720588677978600199971869736486203404501999579855885335287093019994143626477076472860199921998704849961970301998994742512157102394019987369864835199616330199844552982202154211201998119754259318210712,
   2000025543083344116528020000314536795075191780200003829121161850828502000046099254853989069020000548949062927675550200006465946004240458502000075327717596841206020000867759738710400730200009880877991067950402000111144653654444093020001234009896158122310200013507850572923466702000145545659109570408020001540235597781016270200015957200962372472202000161077389561799271,
   1999999838442950038242019999998981662571334360200000000263791799974902000000168624045532247020000004171474540011140200000077414242636445702000001271103372678082020000019456903713373840200000284224397286994202000004012150068585979020000055139833858758910200000741334568637813802000009782302553869803020000126983114326331600200001624252410386159002000020497339969324272,
   1999999988506299114966019999999843699057801720199999997901879967863901999999972200299793091019999999636501105029900199999995311204956137601999999940368960184349019999999252883795109400199999990788719145541601999999888420141947958019999998674976909225800199999984623915539971401999999826467382796699019999998109511878877860199999980370137943487401999999810325268132111,
   1999999999996271574647019999999999891233164100199999999997617030527601999999999953883565566019999999999169804087470199999999985770540366501999999999764877902562019999999996226550371460199999999940895832023101999999999093516899294019999999986354941677620199999999798069078439801999999997058361078648019999999957777472243930199999999402453329651601999999991657557044714,
   2000000000000026676514020000000000000434195980200000000000006948002802000000000000109252455020000000000001686833430200000000000025545515102000000000000378874614020000000000005491236240200000000000077529359602000000000001061261672020000000000013979290430200000000000174956348002000000000002030890292020000000000020700638420200000000000155061935501999999999999922840249,
   2000000000000000000802020000000000000000019120200000000000000000432102000000000000000009375020000000000000000196750200000000000000004012902000000000000000079820020000000000000001552020200000000000000029551002000000000000000551714020000000000000010110120200000000000000181982102000000000000003219411020000000000000055998410200000000000000957944002000000000000016118533,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999930199999999999999999999302000000000000000000000020000000000000000000270200000000000000000010602000000000000000000311,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2056140218711314568929020858413423815351958090211532540724491307238902144292489415631373878021724441928401783132230219948730434241816558102225137420491171120762022491224954008365229450227118625932847890478702291091459460705098196023086228765704507576490232359007423474771231002335829840994878635177023452082901539201814340235162258677698449274602355002276810622323841,
   1751929272042221062612017551469922934659390440176076636844246278207901768813667026190092678017792877848578887860360179215948016313886664201807370966039980584976018248358803320434129350184443964056395161267001866040186917379965727018894691104141836337440191453315761364589804201941016097319576954819019686809291254878564380199727240819666000780302026519855587864208034,
   1926610073997673373247019101926291804100981110189362709048833805622201877091895335507283027018607743493501239092270184486852797568379178001829572992368634572300018150883473999453990680180161467303254404626201789348863388748900763017784819103779729322280176919617076889026930101761662657014264736065017560383929326402398430175246387549139587620001751060683403663051683,
   2077640648808203515231020761771835351827472870207370176735792705249402070160912140976403508020655115694541447421220205972247170171425802702052775372712163049344020446661617494803762150203540582579820839465502025021236359559455344020135557388683791444870200106952518375338171601987639772393466586749019733605343687231525950195834237606606577040201942711744445535165893,
   2025570901183934539540020299198553985883479390203442428017397249927702039037095457355380457020437046436658375612890204836694375656786842202052958076538199226442020574067044449189488960206163672665332448916602065568067915800086356020691175968544736658590207220016675461620978202074729769166688741067020766207879262634972430207778933858671821129402078154675787611829307,
   1991849596228142011123019920820966801742496720199249448017492799849201993107853315759712949019939426730413798864550199501827659817223947301996352378715739205698019979605428965656919100199985563495834151412202002047268120020310500020045412499673872900560200733904253832349950302010437247500771789823020138271289282666740320201749418648221267616002021417791863903273331,
   1997784789468253825947019973936042249117570260199697077036660067791501996519142215258835529019960427683736509123160199554700630383217625101995038624270241678530019945258863540334845540199401861610566256422501993528234361575408457019930677668199036087340199265181715921518661101992296501801195109598019920193428674002576130199183911646364336634001991775654141362886667,
   2000157693698543002340020001475397048681447560200012900300540123338602000100234245728761199020000592076922020332970200000373883495815330601999931510399080655664019998401076392442943020199972706366891665120901999589915407179592919019994262705132953978190199923388542139701845801999010754286720580127019987552083138058154540199846602456092845150901998142542910271197463,
   2000025180561653603667020000310314056576952420200003780554197779265402000045548012839669233020000542779554962465290200006397936848358918602000074590512317053690020000859919813953677620200009799354376290854902000110319915121807613020001225957123997326040200013432991907997400202000144900287662106909020001535382017563097160200015931461856994666002000161127808524050389,
   1999999835711957295143019999998929559252231400199999999396614417759702000000155247829542514020000003975197543678500200000074636834665006002000001232897795302834020000018943398243042060200000277457625495835002000003924515954978438020000054022555651092660200000727294090932891202000009608233766186613020000124852773652678190200001598504435583003102000020189943969248001,
   1999999988744649149664019999999846807755847320199999997941830210862801999999972705806901023019999999642792604364470199999995388111925150101999999941290388442163019999999263671821398580199999990911596600209101999999889772317444115019999998689186410551890199999984763476666052901999999827689658072569019999998117804775201230199999980382487387879801999999809311467717252,
   1999999999996603742775019999999999897493967490199999999997727716661301999999999955754242756019999999999200349183020199999999986255539517501999999999772398430099019999999996340769288490199999999942598452841101999999999118465652106019999999986714704867640199999999803178568848701999999997129874206448019999999958764232506080199999999415879490876501999999991837706854964,
   2000000000000025808726020000000000000420542400200000000000006737239102000000000000106064217020000000000001639650730200000000000024864046902000000000000369302655020000000000005361188070200000000000075835096102000000000001040415063020000000000013744219340200000000000172700312002000000000002017150799020000000000020803196620200000000000161204439802000000000000081707534,
   2000000000000000000755020000000000000000018080200000000000000000409802000000000000000008913020000000000000000187430200000000000000003829802000000000000000076299020000000000000001485710200000000000000028326802000000000000000529534020000000000000009715500200000000000000175084102000000000000003100917020000000000000053997680200000000000000924739702000000000000015576967,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999940199999999999999999999301999999999999999999999020000000000000000000240200000000000000000009802000000000000000000291,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2054159745509317107512020838647067937988815060211337256924309727513602142383436806228977901021705986978416100755630219772468022751553805802223476281695233504887022475805244731363265560226977998403057170399602289836043189069930607023075319251055756093170232267546159635092097602335101556916865524860023446743113869926997200235128877408628945746202354872299165764659656,
   1751799008443015455775017548582028790890799400176031635431916401228401768201518080092776925017785144434526151917860179122778131102220700201806285652921471464248018236035943902245893860184306888577188604726101864541268199484399913018878540465928081381360191281556964223098274101939211072947761702995019668048655129990964100199534283434551441086502024555236790408236978,
   1927695130057171925799019112936491374419134840189473254136416192932201878189583340549011594018618515525639560705040184591214230420312660601830569689056852431756018160247401344928382570180247749244942142407101790125136613492417424017791591430712915489810176976252903443991643401762107146449463337985017563510320705115419900175263586089286995992701751084543716309069757,
   2077703717370726445844020763055843617757975250207389940318011689217302070431039360898818151020658567058081929775810206014430968842404783602053274700539860821617020452427935173733439910203605854254979544594702025747739539608526148020143526175750121005920200193223843681144618301988562647441341575927019743367818308874029990195936412246084673364201943770082386015140116,
   2025287526153815350186020296246056482249007390203412005667001190203902038727243581153041555020433929408219510690220204805757840002262511902052655618327305532887020571160653756616350620206136311319300905804702065316924325070618941020688945400650222792280207201091335159624150202074580055206508639483020765162824983978297360207773555219865961157802078156864811325522129,
   1991839969549378374170019920612359177507449730199246096593046779373501993060293703505290576019938797337117731327200199493871316262130171101996255071156726526567019978445314635329294250199972015696991966696602001891795019330375058020043655239115000441350200714311174767341494602010221499551405966696020135923211411549314360201724147255111802122702021148743867917625877,
   1997809693846939470685019974206930374050442040199699989280715394364301996550072165423416323019960751964156608195910199558053242876007886601995072751560023485069019945600159289463061280199405204363522447686301993560148436272257238019930972494729060564570199267784681073679936201992317958872937404528019920350182804068149610199184772318983389951501991775841927267119574,
   2000158114394250734063020001484580274146245110200013053568604156664502000102510212067744798020000623671704810900930200000793192517863483501999936895061219885914019998468470356014576490199973532281725109472701999599857111895996302019994380505575290300320199924764702140571103101999026621831343609543019987732804356397791630199848636661191918155201998165178942137355775,
   2000024821867350306783020000306132419110133930200003732418553120901802000045001172477926208020000536653391446309250200006330334137481621902000073856845656344769020000852106873208657290200009717978809478847602000109494994448478731020001217880765241720040200013357621383900124502000144246386768680259020001530401897698679240200015903968057989788902000161154975879386206,
   1999999833116945708978019999998879387911598180199999998556069109098302000000142229775228060020000003783636923825170200000071920391829035402000001195467148067248020000018439590952721500200000270810455333588002000003838336111365446020000052922717426970330200000713459900314487302000009436571311228656020000122750103851064640200001573069915421938702000019886042235599889,
   1999999988978695305477019999999849863272717930199999997981136503782601999999973203694145504019999999648996349571250199999995464041510422301999999942201398066408019999999274355542598540199999991033531467605501999999891117600311305019999998703374274245980199999984903598836292001999999828929423653296019999998126445401721830199999980400738331857701999999808389714673669,
   1999999999996921199143019999999999903509410060199999999997834442526401999999999957562705175019999999999229939385680199999999986726182224101999999999779707130570019999999996451916750300199999999944257265258701999999999142799344309019999999987065964112700199999999808172242662401999999997199833547028019999999959730461249870199999999429038532488201999999992014436994973,
   2000000000000024967318020000000000000407287460200000000000006532362302000000000000102960703020000000000001593651650200000000000024198532102000000000000359936061020000000000005233619020200000000000074167851002000000000001019808277020000000000013510142860200000000000170419509502000000000002002452664020000000000020882948370200000000000166887716602000000000000232115034,
   2000000000000000000710020000000000000000017090200000000000000000388602000000000000000008473020000000000000000178540200000000000000003654602000000000000000072926020000000000000001422110200000000000000027151002000000000000000508204020000000000000009335530200000000000000168434702000000000000002986559020000000000000052064570200000000000000892620702000000000000015052492,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999995019999999999999999999940199999999999999999999301999999999999999999998020000000000000000000210200000000000000000009102000000000000000000272,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2052179720943914920655020818871960795149356290211141752190281394909002140470846345277344253021687483584409643212430219595594327618559181602221807815561667693215022460300808966239325840226836417444258138298102288570128152003958413023064296198842443449210232174876065808608813202334360579892891549887023441271727244926229070235094147828223353103502354728663105302933460,
   1751679174994012281306017545800851617061778040175987713700250159298101767600169563949214776017777517810853281149230179030651316789200094001805210394995681578568018223808623990470624460184170706115071628062601863050538239060987757018862463190647221387020191110436264820527409901937411381112794291087019649330040149525410450199341626262787435291402022592364134752872137,
   1928778730250651695531019123939556205976381930189583806957628984812301879288179574107483739018629305257045814423500184695840895346795033801831569930333267756821018169655682023946086210180334562460494955312701790907574566368790416017798433549045866733210177033663120551893890701762560083116753679964017566727489949072685930175281747117103894809601751118482656701648861,
   2077762583244648031421020764295016799916748650207409231437170668086902070696246842971024100020661967793280821632780206056099931240136175902053768857045511582104020458142979071330814780203670624633053618843602026469417307706229632020151449333087228756060200279072672940381866701989481710711276223997019753097043220200366820196038310159934718074901944826277795168895831,
   2025005034924837470106020293300622512516833220203381633220604390132702038417654096654133270020430812354756119888870204774791907280236165702052352550373080384490020568244793581399222670206108819761548274635702065064109530444816796020686694336614158758150207181922770037397883902074427527691384563698020764085894725731343870207767821767806126039902078155165142116391062,
   1991831041190856773791019920411683953022265340199242833901372729992701993013712767112734578019938178595861791571480199486029441077185948601996158978366446596210019977297930615303075660199958599598313842551602001737666135070885801020041911501214713851780200694851980509607336302010007053426482830157020133587526305686465130201698990818337713670302020880727249786403924,
   1997834448922237682948019974476401270696999930199702888583027967898001996580890279027814455019961075359912667503160199561399970572040774501995106856253657024809019945941660844173216810199408554202491591563701993592190798326977094019931269248809003253540199270414044850444078301992339757463946932393019920511183875674567840199185684255914596801701991776633997549124489,
   2000158505756893266894020001493396815497540560200013202352959960533502000104732382031211121020000654631780051274810200001205126783881531001999942195250288558134019998534909828509569770199974347553521333824501999609681693899885204019994497034192359326430199926127240392336561901999042345587172641309019987912031424382996220199850655608498999365901998187662244165258083,
   2000024466979502994934020000301991715434961830200003684713188659781502000044458732227945416020000530570674738140840200006263140405760384202000073126761775897466020000844321586899757350200009636760717959828502000108670017691975386020001209782444771898680200013281759352485684502000143584205363458746020001525298221414297820200015874754669989988902000161159297844428943,
   1999999830654600838338019999998831105758117980199999997741613342781802000000129563119266437020000003596709711597590200000069263912075749702000001158799514337856020000017945342320749700200000264281279286619402000003753592326836859020000051840116601363540200000699829788079740702000009267291656474693020000120674860967759010200001547946406035629802000019585611380631357,
   1999999989208500714415019999999852866321587840199999998019806575782501999999973694040600306019999999655113079823620199999995538999525141801999999943102015949106019999999284934699118610199999991154512937748501999999892455761651300019999998717536504936890199999985044218743534601999999830185735150866019999998135420258131400199999980424703989749101999999807557492524798,
   1999999999997224456272019999999999909287457370199999999997937329101901999999999959310752560019999999999258600963780199999999987182845092701999999999786809311945019999999996560066340450199999999945873272882601999999999166531443651019999999987408897196110199999999813052407452701999999997268268528090019999999960676526766580199999999441934970164601999999992187801574375,
   2000000000000024151554020000000000000394420620200000000000006333225702000000000000099939952020000000000001548811300200000000000023548676602000000000000350771753020000000000005108504520200000000000072527593002000000000000999445951020000000000013277205480200000000000168117172202000000000001986858963020000000000020941032430200000000000172131269402000000000000374383919,
   2000000000000000000668020000000000000000016150200000000000000000368402000000000000000008053020000000000000000170050200000000000000003487102000000000000000069695020000000000000001361100200000000000000026021702000000000000000487692020000000000000008969710200000000000000162025302000000000000002876202020000000000000050196960200000000000000861554002000000000000014544609,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999998020000000000000000000190200000000000000000008302000000000000000000254,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2050200232504546481189020799088989918036053470210946035417396564144102138554806096853927197021668932607331589932410219418117654525487876202220132101069725428727022444712385776711408030226693889846105789882102287293775371075430415023053160142721082063560232081001644424754142102333606946025871217177023435669008817645277330235058071634701096308002354571375658341114934,
   1751569751602723859349017543126265965018254570175944871188346568826801767009625094957392081017769998097855397702180178939569625227366402201804145221233890936853018211677216314246147160184035421200880585139701861568050000209370090018846459879597890177160190939960333194750071001935617094391684840423019630654223006868355320199149277494036980128602020631322810067141230,
   1929860826991985235754019134934975442174445390189694362105959736402201880387627577635819356018640112105656502522210184800726866693933821601832573656632082751287018179107725031818445470180421901166172662559801791696121482727591003017805344929958556709860177091842808079696214401763021422269386310302017570035041512451623230175300867265278298088501751162473062657463095,
   2077817266403776104816020765489530474197057390207428051564435786721202070956546040462008831020665317978213224830010206097254438095102146902054257841722333486815020463806698318978089350203734892726223746863702027186254844060157423020159326662243281101400200364496517825609165901990396932343918296975019762792671459432883570196139927416639927023001945880287035352503224,
   2024723438261960036886020290362379694592433900203351312152439443088102038108343674289461524020427695461348462940150204743798599058863382902052048894428800831571020565319694730712810130206081200407943942158402064809648481397672237020684423030613700107550207162513533221491307302074272211883280413333020762977334351903107030207761735851155373726602078149598730802932666,
   1991822804838190125339019920218877906894721620199239659321534892525401992968104542796028043019937570450899867701190199478301530978050530201996064096013209175475019976163242236440932240199945314956083628580602001584880222979868677020040181287038270812460200675526831690807564202009793912368469304798020131264283950204609620201673950023317393307002020613750795011248825,
   1997859054342852860712019974744448477810271920199705774845742475168201996611595209334725160019961397853527925544430199564740595758231159301995140935721574971456019946283337223209196560199411910770011695542701993624357398166858133019931567885316010725260199273069312157066073301992361892221437789766019920676374846285723680199186646858032240644601991778024152787585231,
   2000158868245366760887020001501851825225712120200013346710588868879302000106901376177366026020000684963799324577180200001609756395005723801999947411691554010459019998600402158631596470199975152254941716432101999619389850399835616019994612297417811597480199927476213083702005701999057926003985146671019988089767385551726400199852659310351182686301998209992721504173243,
   2000024115876966187021020000297891774888527340200003637437015574583902000043920689872320649020000524531498354135910200006196358075498538802000072400303459467425020000836564608871946390200009555709333528919502000107845108646661611020001201663761736850960200013205425878092067302000142913989223596117020001520073937889797590200015843856437400215402000161141176903428121,
   1999999828321666444639019999998784670698623820199999996952712817181802000000117241193621619020000003414334020839010200000066666405406841702000001122883108684704020000017460514216567930200000257868504130098102000003670266531393420020000050774551902333590200000686401556724251202000009100371350047989020000118626801397522530200001523131460765028102000019288627906436113,
   1999999989434127920792019999999855817610681210199999998057848126672101999999974176925401238019999999661143540574800199999995612991929807301999999943992271661451019999999295409074778190199999991274530857217701999999893786582036013019999998731669239036000199999985185274862102801999999831457671675291019999998144716147421140199999980454201414204001999999806812332479937,
   1999999999997514011392019999999999914835850010199999999998036494121201999999999961000138687019999999999286359546240199999999987625895990701999999999793710164828019999999996665290094120199999999947447459264101999999999189675163086019999999987743678730860199999999817821332238401999999997335208120646019999999961602792103380199999999454573261670701999999992357854095997,
   2000000000000023360718020000000000000381931560200000000000006139685702000000000000097000040020000000000001505105120200000000000022914188602000000000000341806644020000000000004985819200200000000000070914269702000000000000979332272020000000000013045543110200000000000165796379502000000000001970430194020000000000020978545540200000000000176953939502000000000000508825182,
   2000000000000000000629020000000000000000015250200000000000000000349202000000000000000007653020000000000000000161940200000000000000003326802000000000000000066600020000000000000001302580200000000000000024937202000000000000000467969020000000000000008617540200000000000000155847702000000000000002769714020000000000000048392740200000000000000831507502000000000000014052830,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999997020000000000000000000160200000000000000000007702000000000000000000238,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2048221367559131446649020779299042324738061790210750115502692294767202136635404217867694182021650334909778851906130219240046332683431324502218449217502027799259022429040717907103188690226550422441098501653002286007046351475193249023041911621676502510960231985927455447979897302332840692029280551267023429935232121073835330235020650591994630692102354400444521793119109,
   1751470717689534633722017540558141223684489210175903107381383877368101766429887734927102032017762585410183224640850178849535051662304298001803090160047288651184018199642088138416094850183901038312939279031801860093855950693615697018830531129475407938030190770135797633900757101933828284993117057564019612021977261273875400198957245292618410704302018672197816320396083,
   1930941372945121505016019145922240405257933180189804914193005687847901881487871032683710407018650935490361604388170184905866223546935904201833580808384336442498018188602938807427785180180509759567302657561301792490721434476498555017812325042458953169700177150787018915597927901763491118840226064916017573432576167567336430175320943125257948112401751216487319709051308,
   2077867786967444945152020766639561962452821500207446402191252531258902071211948636237993487020668617693499075069310206137894897831214728202054741654359993377090020469419045173570908330203798657579150897398202027898237661686792583020167157968128736955730200449492923487977926501991308282808186065899019772454359230299205080196241260114640975762801946932066746298284583,
   2024442746797281105673020287431454316363370890203321043923657356400902037799328858335533436020424578911887747984780204712779926006474807402051744672151334677813020562385587200100924250206053455668023641097902064553566084344354778020682131736620829861080207142866178243773054602074114133074521518107020761837390307181644290207755299827255502535302078140187644297538912,
   1991815254181472308676019920033877786826143520199236572231445376341501992923463046040761050019936972846179809635980199470687078578956733901995970419713522125723019975041214201747695560199932161519208783135302001433435954279442952020038464596702865729430200656335878503744233402009582079506822960351020128953533126094854040201649025542834285204002020347823158519220898,
   1997883509775782916333019975011065742534652890199708647973333670734901996642185635211149210019961719427802322120910199568074903662851018301995174987364957004771019946625157761131752800199415273711803756384501993656644217626478120019931868359429583883240199275749990723241551801992384357817999532772019920845698889202069570199187659527894645918601991780006204697040117,
   2000159202314791009843020001509950418601532370200013486698117929788302000109017811845340753020000714674386899950030200002007151246158434101999952545109087639837019998664954693877862560199975946458764817142501999628982281288962903019994726301729445379130199928811677038682601301999073363540041393688019988266015391232937670199854647780406453554101998232170295033881771,
   2000023768538387815446020000293832423477989850200003590588896546060002000043387042529935367020000518535947114547910200006129989458791948702000071677512131359805020000828836576583611880200009474833694471571202000107020388864438667020001193526289759371940200013128640739506327302000142235980987123275020001514731962409708430200015811307745525641702000161101011814463678,
   1999999826114943755074019999998740041330055190199999996188841374983602000000105257424671541020000003236429039566250200000064126893800553302000001087706276242551020000016984969896568990200000251570550918783802000003588340796293828020000049725823380214130200000673173020105662902000008935787023227794020000116605681919139840200001498622630635673602000018995068211087460,
   1999999989655638877996019999999858717843180770199999998095268825145101999999974652427716587019999999667088483102020199999995686024825568001999999944872197360340019999999305778495536190199999991393575712342601999999895109851290258019999998745768741990020199999985326707413753201999999832744335420997019999998154320170953170199999980489051438621001999999806151812775506,
   1999999999997790346840019999999999920162109190199999999998132052148801999999999962632572392019999999999313240136150199999999988055694221801999999999800414764680019999999996767658525600199999999948980788230901999999999212243464658019999999988070480203320199999999822481247956501999999997400680843741019999999962509615105760199999999466957807157401999999992524647456500,
   2000000000000022594108020000000000000369810210200000000000005951601802000000000000094139076020000000000001462508930200000000000022294778802000000000000333037642020000000000004865536970200000000000069327808102000000000000959470991020000000000012815283360200000000000163460063002000000000001953224358020000000000020996543800200000000000181373925402000000000000635739917,
   2000000000000000000591020000000000000000014410200000000000000000330902000000000000000007271020000000000000000154190200000000000000003173602000000000000000063636020000000000000001246470200000000000000023895702000000000000000449006020000000000000008278530200000000000000149894102000000000000002666967020000000000000046649910200000000000000802449802000000000000013576683,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999997020000000000000000000140200000000000000000007102000000000000000000222,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2046243213349469675178020759503004472829493310210554001344770999071002134712728953236842374021631691355948444386580219061388714368300958802216759244440121318510022413286551740460455390226406022104190748825002284710003078515096412023030551179991055143480231889658116116406566902332061855225047843780023424070677052002166010234981886529647791761402354215878059938950652,
   1751382052189854130398017538096341636620630670175862421710751870746001765860959991140695496017755279856846838185100178760549534719982761401802045239286335552595018187703601252033945850183767561876893411052401858628008059794831588018814677532345605155560190600969244370499449101932045024753984421938019593434073299601775930198765537797091409490202016715073959882633347,
   1932020321026060847319019156900844619242891020189915457848732588314901882588853763752953047018661774831035470799270185011253050058609975201834591326021342598243018198140731268670274490180598131858640006168901793291318333686893990017819373353418583008890177210490779314329898801763969127445047093336017576919691035709982820175341971247532412821801751280497363614324064,
   2077914165198558863207020767745290313333071810207464284829161502024602071462466541029388224020671867022287252180190206178021746424736200902055220295043406876642020474979975007934993930203861918268907445538902028605351606016990669020174943059015553466120200534059468582442533101992215732901863545668019782081765911479523240196342304382465503367601947981573846755226618,
   2024162971030125488108020284507971335087673150203290829982305422628102037490626066524309033020421462889070477346970204681737887817187026402051439905100217998151020559442700162498265070206025587944862810805402064295887201215608910020679820708386670076630207122983258871873788702073953316585993244966020760666309598103016530207748516061933270295302078126954063643544363,
   1991808382915750845445019919856620314934104510199233572007922884296401992879782272240060314019936385725350195261010199463185572463474718401995877945032818809378019973931810593714552640199919139029293109938002001283331916380934000020036761429384297435990200637279260763534086602009371557858531695775020126655321414719803280201624218037071398716902020082952864886583587,
   1997907814906148256425019975276247018727201740199711507872590372775301996672660260981303919019962040065811211858130199571402682445084092501995209008615655450495019946967092107934934210199418642676772101678001993689047269998358129019932170626632606857280199278455591119053432201992407148951816736199019921019099396382279690199188721669778790212201991782573976537990474,
   2000159508416509754232020001517697673603334010200013622371818283214202000111082303128713563020000743770139352795310200002397381020989202301999957596225700764911019998728574779755326160199976730237877076202901999638459689037242319019994839053647987009080199930133689703064652501999088658661936967097019988440778698970056720199856621033627153825901998254194901194678229,
   2000023424942216783674020000289813483972640410200003544167646852554202000042857786668722978020000512584097289356500200006064036759158905502000070958427874308592020000821138111298656060200009394142647581744502000106195977675423069020001185371577141789900200013051423431938206702000141550420170986879020001509275176516790380200015777142621728502802000161039197616026408,
   1999999824031290730531019999998697176931454720199999995449480918163702000000093605332335857020000003062915021418010200000061644411133068402000001053257492060299020000016518573999766880200000245385854975319102000003507797334368592020000048693732416368930200000660142003601983502000008773515392897354020000114611259730202420200001474417464825408502000018704908594679066,
   1999999989873094945579019999999861567717141330199999998132076307078801999999975120626718468019999999672948664062800199999995758104447722201999999945741827696897019999999316042828245140199999991511638612689401999999896425368278029019999998759831405574620199999985468458334097001999999834044851258292019999998164219723586190199999980529078620130801999999805573558021754,
   1999999999998053930449019999999999925273542170199999999998224114654601999999999964209718587019999999999339267124130199999999988472590699001999999999806928074007019999999996867240655400199999999950474204213801999999999234249063334019999999988389470016670199999999827034347929801999999997464714769184019999999963397348460400199999999479092949472001999999992688233947221,
   2000000000000021851043020000000000000358046720200000000000005768836302000000000000091355205020000000000001420998860200000000000021690160502000000000000324461653020000000000004747631080200000000000067768116802000000000000939865450020000000000012586545920200000000000161111012502000000000001935297048020000000000020996043910200000000000185408801402000000000000755419591,
   2000000000000000000555020000000000000000013600200000000000000000313502000000000000000006907020000000000000000146800200000000000000003027002000000000000000060798020000000000000001192650200000000000000022895702000000000000000430775020000000000000007952220200000000000000144156602000000000000002567837020000000000000044966510200000000000000774350702000000000000013115707,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999996020000000000000000000120200000000000000000006502000000000000000000207,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999],
   [
   2044265856986651764809020739701762212040559880210357701843319279900702132786868631064940985021613002811589798950840218882153174456161825002215062261760019189476022397450637256478084200226260695752403541192202283402708014100015309023019079367213515973890231792198300677238366302331270473541409748962023418075629854913126520234941781342710370900702354017685303942377286,
   1751303733556295003804017535740726319856723140175822813554187163745601765302843817245448657017748081541219749489000178672614956397477880001801010486240160988746018175862111957207434810183634996265548367406101857170557796195974741018798899675618951789920190432467217278411721801930267385135952119003019574891278298282768820198574163119844944395602014760035849140359740,
   1933097624404808122272019167870283832639802260190025987721731632109801883690519741136142549018672629548567573669670185116881435776693300801835605149978118859371018207720509847843020820180687012224727326732901794097855936200803035017826489327608146956050177270949089243309440901764455402385840088954017580495979618139277330175363948141917090014501751354474682888282094,
   2077956421501634329598020768806896283079213520207481701009613582755602071708111891689377264020675066050239583608940206217635447261907958802055693764151523448718020480489446301072698270203924673904906417120002029307582854481149732020182681746536176050050200618193765290719257401993119253752172600930019791674554065820011660196443056378855289754001949028765536106638774,
   2023884121327142079684020281592054376885248430203260671763306188531502037182251589664441004020418347574392911453800204650674473137707249602051134614736744499783020556491261957367386360205997599634951053476602064036636648043304274020677490199425884516770207102867328940412204402073789787765345943740020759464339774266604890207741386929306888823802078109920282052985006,
   1991802184741495479937019919687042193036650480199230658026751088856801992837056197327503527019935809031767072277550199455796497255102251701995786667486184553774019972834994881662800410199906247220709587885502001134566613591961772020035071783323667600250200618357107969200964402009162350328658756202020124369695202384921470201599528153646574333502019819148308571146200,
   1997931969437020705981019975539986465275436090199714354452599391238501996703017816278503424019962359750904063667840199574723723184400988001995242996936118729535019947309110228636693460199422017317004435476101993721562600080307320019932474642712339642160199281185626770529434801992430260346884456206019921196519981222617070199189832689714488436101991785721303522770812,
   2000159786998091452915020001525098630849658220200013753787603602437302000113095460849754789020000772257625193044580200002780515186903010401999962565762881416619019998791269759006569930199977503665263611162601999647822778584800364019994950559735880558410199931442309130951292201999103811844456040266019988614060670950530950199858579086263489129001998276066491817576872,
   2000023085066710418269020000285834775994830770200003498172035453635902000042332918118306092020000506676016742726590200005998502073158846202000070243089447257190020000813469818277803700200009313644850174957702000105371992208608828020001177201147071976770200012973793169001870202000140857543189230467020001503706428167698850200015741394736613811702000160956125633970011,
   1999999822067621338509019999998656037456005590199999994734121323224402000000082278529204074020000002893713277077140200000059218003099254702000001019525360439020020000016061192543292580200000239312865876074602000003428618500301251020000047678081731531290200000647306344264709102000008613533263929183020000112643292481152660200001450513511123578302000018418125265269882,
   1999999990086556886659019999999864367925407700199999998168278173898701999999975581601555074019999999678724845063080199999995829237159369301999999946601199726963019999999326201979429620199999991628711274841601999999897732940692291019999998773853745228630199999985610471239480001999999835358366329897019999998174402488855370199999980574111183137201999999805075238554928,
   1999999999998305215934019999999999930177247650199999999998312790088001999999999965733199247019999999999364464301400199999999988876928113701999999999813254944514019999999996964104037030199999999951928632571101999999999255704430810019999999988700813534030199999999831482788334901999999997527337526293019999999964266339738550199999999490982974479501999999992848665255208,
   2000000000000021130856020000000000000346631490200000000000005591254302000000000000088646605020000000000001380551430200000000000021100049802000000000000316075585020000000000004632074190200000000000066235086102000000000000920518591020000000000012359442820200000000000158751880902000000000001916701522020000000000020978024370200000000000189075536302000000000000868146314,
   2000000000000000000522020000000000000000012840200000000000000000297002000000000000000006561020000000000000000139740200000000000000002886902000000000000000058080020000000000000001141050200000000000000021935602000000000000000413250020000000000000007638150200000000000000138628002000000000000002472205020000000000000043340630200000000000000747180402000000000000012669453,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999980199999999999999999999701999999999999999999996019999999999999999999940199999999999999999999301999999999999999999996020000000000000000000100200000000000000000005902000000000000000000193,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999]]

theorem exactDTwo : check gridDTwo 574267970 0 (-4492736904) = true := by
  decide +kernel
#print axioms exactDTwo

def gridFThree : List (List ℕ) :=
  [[
   1725429045525640124109017989310110612880611780188066336523938350793601969444872801793655624020638840827894778683030216239726395248694695502263231352390665031834023644916655352395388110246417402102706276381002560200786110758422711026504602754667314196820273284881556409293264302805314704194915513979028659032172800677166540291280175357345228500202944384163548391400530,
   1801278759375100632421017503982010682489352560170106915413013831269301654420492617189164726016115964323954326140540157373263116124656246101541931077136860354150015172342596376966193530150059915688639535270201492871608608300118975014947616618821174562320150682048743422967866301529419459283804348197015627319728550514371380160671854514076712763601661115695294594663089,
   2214301928749949001111022223569090448996160550222641179470794909915002226058400194629656234022209561243015749820650221084463612242745876102195555551416514469658021750227593037186182320214929107132605525207902118522885558335990399020830025875350509044480204313844701188327536201999461814515534651838019526234735690634444320190338706253063342300901852619543087534874538,
   1938949903206530132800019483307985579898095790195984259723118598836301973428212574208651053019889752777497705632610200631407249564696156402025216729779004770765020453978393957881694980206651653731993195077002088180137274584959724021099493252026954365060213134489880190689258002151855993909594241872021709496982173609594780218808191156767022362202202709271990749619494,
   1985090571766766225176019786363536671591743760197183872963713392702701964828636237743660415019577581739198748489720195079877914283230214901944138665157943474376019379795358251572228370193253259845175803999201928013924166786436763019246392271593901393280192261815655627153991101922148216107889619510019234084465027453535080192655302235414129526201931704930057609286154,
   2012733880400468490901020141173901797793622180201534666269189706147202016360213972302517830020170936188008417975300201748109844572629648802017457363707129126652020169596842066456284020201593014397441821630702014318032737407012762020120823123049657925110200919408848595626662202005639011455088799584020014195217959619662130199655685593152644254601991092723608380500913,
   1997950963282137322310019980349363568984039820199820704565897193601801998480593737010978612019988679666703920608890199938000690297464642302000025333011234778183020008096237728556527390200173488795237712613802002798744981868292799020039937449950554377550200530675927875527878002006718473947325575989020082030203498884014410200972777523504843497002011253361904032414939,
   1999927832807180401676019998583230622820618330199977302378749612743101999671082564446968528019995521526910302491890199941653704615138510701999265336649489587498019991005981323979910630199892545319509372698601998744242095232438602019985626123636867734380199838758334735086158501998227566907896811935019980923347270684225500199799292324240739389101997941468308906343225,
   2000027309218243841972020000343064379277919100200004214020399803581702000050668317208217048020000596549841525471250200006875218718479141002000077481493262677591020000852174712736188320200009117412170123331202000094395936531276649020000937553835198660820200008795872804951666302000075562147513173998020000550000372818080250200002462723488015308501999982776583698821711,
   1999999137634815576708019999990164192378165250199999891833244572748701999998864996796887702019999988853339824964460199999901671328536710901999999305954471923337019999998100501597670670200000059644150006883502000001742651152336852020000033350513980060640200000546652596925391402000008232775357281448020000117270209428769850200001603288733967118902000021215288828494630,
   1999999999891694760847019999999973853816966620199999999320248073261201999999986641442592564019999999768079475395900199999996259490079436901999999942674272069903019999999155085127882680199999987939142546556601999999832530587068178019999997731855637032710199999969987794991942201999999611690399540195019999995086718892564650199999939236500706444101999999266467570413348,
   2000000000041864289992020000000000669033274370200000000010391691452502000000000157245430505020000000002321239536910200000000033448719800802000000000470467711953020000000006454158359520200000000086221237637902000000001118579987179020000000014030310950990200000000168902623256302000000001926868230332020000000020328410964730200000000187513932836202000000001256251517151,
   1999999999999967011672019999999999999489018930199999999999992342108101999999999999889538909019999999999998479752110199999999999980346635701999999999999768761748019999999999997713222870199999999999986408631102000000000000142145456020000000000007677056550200000000000200623119502000000000004277057457020000000000082218008630200000000001479326665802000000000025365780544,
   2000000000000000000542020000000000000000002150199999999999999999882401999999999999999994836019999999999999999850340199999999999999996299201999999999999999916370019999999999999998222970199999999999999963973301999999999999999297295019999999999999986745330199999999999999757439801999999999999995684781019999999999999925283850199999999999998740385601999999999999979328956,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000102000000000000000000002020000000000000000000050200000000000000000001102000000000000000000021020000000000000000000410200000000000000000007702000000000000000000137020000000000000000002300200000000000000000035702000000000000000000495,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1720846328263744542235017937630091065686477290187498101035023056845801963333623203785890794020574429095401464939400215573729725472282269502256474200123218816709023577674240021022439640245761900557850210163902553955016684002508819026446647590584054010960272764267400615749026202800832201193618743331028622707433358887570920291013483098575209883002942784536095878467106,
   1804698943484964844545017537542885467828381880170428698795830311729901657424081384865779722016143094894113743425410157608021065330294366101543841276382486151810015186399527294269786390150143972332244758101001493094618091252272091014943244756830667455280150569173649596005344701527580359937990165028015601774426410872860830160345808374377153241401657173999053461325792,
   2213633768711923535833022219395025248712591430222627443264461268297702226226337225889889721022214497055667219961750221167847913954240445002196737805931869294265021765544675022153940790215116564971873015934802120725748222281648565020855109281838967599390204592119464606189320402002479774179501554068019558296600793345720790190672723099854838928501856032915720338392339,
   1938400682445989670562019476387851515639320500195900970415277128005401972459935649798115146019878808760522984944150200510666818267849545102023913318675353698143020440192053481140204120206508706536675567184302086727522945958316492021085041797434687777340212994025274803640904302150526704178525171712021697317666362413652590218701172548817607761402201822780255574543125,
   1985505851913068489150019790786413530112543130197230007948720678043901965299644642292789754019582280751684595949050195125558996499337816101944569378115642891600019383703606064252901700193286924863900985644401928281945535552738259019248243620462090764510192270673736310888907201922127579630801897522019232673595305666612840192628210792327594796401931297082913217214822,
   2012637592429088861492020140292963014887002190201527072346812075839802016300635867806600838020170547579196042421690201746734647952105913102017473017647451278862020170088020963631258270201601638969844229976502014444513546067579152020122514134028910216910200940730957610560940602005896810575937948441020017211721051804812920199690032125002445157201991474558526174554062,
   1997948164510773792235019980267464750462495450199819255939810713467001998458946189668388798019988383728672147665640199934180544310453673601999978032735938262591020007529521965003849960200166883990175640890202002723629656922583049020039102294642080283050200521590627322250146702006621771733101440497020081024024446380019250200962562780906778785402011152516866577400135,
   1999931933676495586635019998634364403313327790199977922112059059121201999678406494183581204019995606077496382973560199942607986221438472101999275866007587777042019991119453086038099520199893737306361421794501998756405565332415570019985746007555712631970199839888534608392054801998237578740991215018019981003641898149102750199799819814172564906301997943149808852625974,
   2000026874485738415126020000338128280206468030200004159431864346144002000050082343113568070020000590479262515217540200006815110855242202402000076922692033789384020000847475091734030850200009085060362494753402000094287927312236936020000939433378330300930200008853380363905156602000076624771968173531020000566576057371638990200002699083148662850501999985956644464793647,
   1999999146127466595844019999990239823552338850199999892375488816319201999998866623115020021019999988809854379728790199999900361450368838801999999280673649597325019999997684628006102650200000053372971228927502000001653352444393935020000032131724772047570200000530573804827911102000008026707658414179020000114696681883017550200001571914475740929502000020841624331579844,
   2000000000013125201732019999999975978835633550199999999354658964223601999999987169659161473019999999775863400060190199999996370414410092701999999944209679454621019999999175784794546730199999988211355688740501999999836024636523473019999997775621686931470199999970522205402920401999999618038198905118019999995159801797855950199999940047196270239201999999275044289379320,
   2000000000040531725783020000000000649042310600200000000010099473788902000000000153082094968020000000002263452098250200000000032668357264302000000000460240654960020000000006324621929570200000000084646441260602000000001100422679697020000000013836229252730200000000167075364123402000000001913966344621020000000020322130514890200000000189740185718602000000001317023442126,
   1999999999999967994955019999999999999503222150199999999999992537558401999999999999892059638019999999999998509217770199999999999980632983101999999999999770326825019999999999997691116640199999999999985348225202000000000000115049493020000000000007105612190200000000000189720149502000000000004082132988020000000000078896245710200000000001424853616202000000000024501252929,
   2000000000000000000546020000000000000000002590199999999999999999897401999999999999999995234019999999999999999859730199999999999999996504601999999999999999920626019999999999999998307380199999999999999965587601999999999999999327175019999999999999987282050199999999999999766808901999999999999995843824019999999999999927908950199999999999998782476901999999999999979983349,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000102000000000000000000002020000000000000000000050200000000000000000001002000000000000000000020020000000000000000000400200000000000000000007402000000000000000000132020000000000000000002220200000000000000000034802000000000000000000487,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1716304782422181317342017886319846386330991060186933044298505827961401957248030466467078121020510204000344095528810214908823935016456618502249719561801203022456023510368033472257078450245104837906435816881302547684239819693599922026388348609605467753610272239299386635172236202796297420255631108922028585778707218116323080290740020537182382608002941110907709401076317,
   1808120835998725138294017571169275616946241780170751639056355020040001660444331819416415298016170442706803414430810157845443518700271904901545782784806993859520015200812466440369199820150231969542072425341901493360241105535561008014939324105525992637190150460981991726986441101525788932097628349225015576704774822279871960160024408658718730344301653276639767342339066,
   2212950015149665915184022215044283105641603420222611756583822045074202226373229196100439490022219210549375713590690221248930928136978446602197896718907417274650021780629969082545201840215301773382847295055702122907343230828519763020879997791982247127350204868677936655262281302005483431029352008075019590249089024319093420191006029042929519671201859443417006032092959,
   1937860965943868229229019469562700825003046330195818607283545000221401971500438605033193446019867945174227662991350200390631122899331148602022615702546670808065020426448660298885130300206366015570629913108902085275528911596424965021070575325404584465820212853183904130251570902149191279399436092114021685052791133924795680218593056187188418732502200922945331540081775,
   1985919085858395999396019795193592120301528460197276043536086581703101965770329673932339884019586984104983425442170195171366801516554193601945002252739214245169019387642852466551024450193320996017180695216001928554989952779859901019250154566187578433850192280216244686349391901922114591891402178798019231346171103576286950192602009700064797460601930898534252599630648,
   2012540891457719613186020139405361383385762490201519384531227914992002016239832582256121711020170143789905830589180201745178511064283221702017486581491321132042020170555698515054647870201610005652323408595002014568228938490995290020124176158385599367280200961756276018402554002006151646620938350403020020199472715525015930199724109005791036283501991853972046291477552,
   1997945692642223795397019980189444008704942380199817852045222180061601998437801592218753892019988093310022990319970199930419524728629068501999931350205985380316020006969087485919165540200160341105005406127702002649102239377491962020038272454406962528150200512550096845720818102006525404306537389680020080019763528629824650200952349909229818089602011051488246847689030,
   1999935970127370641123019998684798271770691880199978534449642834433201999685654703302679219019995689881658479659170199943555261740022871201999286334048815849549019991232447005876665380199894926402719273488301998768564807227262318019985866156953418433650199841025087802171922801998247697176981519465019981085490096239050120199800368212609324707301997945098045473906842,
   2000026443798683942089020000333229927670078940200004105160746635178602000049498532440743443020000584415276286174320200006754861011130036502000076359742092863753020000842699576289741040200009051530153662383902000094163171625751452020000941088377443065380200008908003900659417602000077651613788298900020000582720753358427120200002930388996110783001999989078928022627348,
   1999999154648417569980019999990316406624301410199999892936620322924401999998868564090392179019999988771146033580270199999899119831921082201999999256325522038121019999997281048991069440200000047258948080032202000001566007630127463020000030936600894921280200000514774370885131302000007823852051275224020000112159064969675720200001540929281714890502000020472021467219628,
   2000000000129666755302019999999978031749528310199999999388043314567101999999987683703730845019999999783457087221640199999996478852321202301999999945713433608458019999999196092222048010199999988478845898734901999999839463606242329019999997818769020484080199999971049984692527301999999624319361215540019999995232279218026270199999940853376961278101999999283604094790996,
   2000000000039235936173020000000000629568773860200000000009814331811302000000000149012593998020000000002206866880430200000000031902780992902000000000450186251380020000000006196959985520200000000083089722302902000000001082400609588020000000013642404001930200000000165229794310702000000001900526225697020000000020304838747320200000000191771542081202000000001374620102272,
   1999999999999968953009019999999999999517100550199999999999992729233401999999999999894544274019999999999998538502870199999999999980922644801999999999999772037723019999999999997672667680199999999999984364225102000000000000089401394020000000000006559895870200000000000179252960402000000000003894308666020000000000075686364320200000000001372091238002000000000023662153128,
   2000000000000000000548020000000000000000002990199999999999999999911401999999999999999995609019999999999999999868630199999999999999996700001999999999999999924685019999999999999998388120199999999999999967135201999999999999999355881019999999999999987798680199999999999999775844301999999999999995997488019999999999999930450050199999999999998823302101999999999999980619417,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000102000000000000000000002020000000000000000000040200000000000000000001002000000000000000000019020000000000000000000380200000000000000000007102000000000000000000127020000000000000000002150200000000000000000033902000000000000000000478,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1711804651259091326802017835382487209781677010186371203914281320742501951188531119539807848020446170454114507935620214245062860182568015202242968014248067277673023443004088341107553460244446276406459016591302541389083372399700654026329712015557070094960271710037484243451770602791710926974670976102028548251175777928931880290459833442468651297802939363663290679498151,
   1811544122475809607599017604857887807281480180171075702397641207059201663480904131410458478016198004418517443463650158085498341329417495901547755301777655992490015215578691687916673830150323883690954603426701493668284482673973573014935853230512761502300150357464990271892761301524045148647700642292015552111149450741961270159707665874352447828701649423791539249193822,
   2212250813281629202010022210518179732423684770222594130817455856638202226499168403554428279022223702394608525870090221327716501897825349102199032297354386121132021795483207243044268070215484726132355247130902125067571694687801097020904690048765271832360205143502922608007892602008472578295838556746019622089807466274077780191338597218295880000201862850752984491509239,
   1937330746336252394368019462832607331336545280195737172654599858411501970549761418992026957019857162590246865526970200271307605970589537102021323972730222155266020412749288917020625000206223593064155353173002083824290602137333646021056095299733280576620212711981240001343401902147849879621551112274021672703976704481403380218483858106182135503702200009922008721107180,
   1986330245439621739068019799584723565788860880197321975585123001369201966240643818995480432019591691269168010475580195217295566698924405501945437227828001492638019391612462338330834360193355466867623839350901928832993794798454628019252124497480075647860192290437501320453960501922109202323589458864019230101768042832127120192576695713245867632201930509263364081524725,
   2012443793566053142736020138511272349372527190201511604689440155934402016177823488405784148020169725015869014452540201743443353723566269702017498073423466929339020171000039549878688200201618115850777465662002014689189812986454593020125809266198754563250200982485045661456598202006403516775730083835020023158386862811194080199757914749782730452401992230942741279790581,
   1997943543620828349282019980115260920189827060199816492494555444932901998417156410322084281019987808380759298127680199926717405759889889201999885284120745079667020006414933027936166280200153860265585101054002002575165568177439296020037447975146178970800200503554984196035159102006429380124285475294020079017525479420307770200942140154926920458102010950290403928634525,
   1999939942574897038193019998734535506398906860199979139411774506506401999692827228196331995019995772937661543284530199944495488396242711301999296740047904241313019991344952455225093940199896112465113042973301998780717988452046138019985986549381363364990199842167728541834253801998257919161692168478019981168857718548159710199800937147807107439101997947309079554490144,
   2000026017165290207187020000328369596111933370200004051212234992339202000048916967002164029020000578359055682952200200006694484990950585702000075792846916815292020000837850691416289030200009016851898423647802000094022023965043079020000942522858889414930200008959787884407966502000078643149803477338020000598439408082084690200003156690399940179201999992143903173727438,
   1999999163194034487867019999990393889247586920199999893515920550849201999998870810233005786019999988737093525548770199999897944969507377901999999232891967520110019999996889552280551160200000041299666733955002000001480590138367575020000029764860661345510200000499251445185957002000007624181476512499020000109657125839695070200001510331495265932902000020106473961895019,
   2000000000241451197688019999999980014320717080199999999420424017834201999999988183865313793019999999790864077786970199999996584845801796401999999947186014132493019999999216012642626950199999988741666867365301999999842847998562741019999997861301600224530199999971571151881669901999999630533737168510019999995304144550867960199999941654904418228401999999292144625095086,
   2000000000037976058125020000000000610601458260200000000009536125820102000000000145035272187020000000002151465584000200000000031151809667102000000000440303060453020000000006071167796100200000000081551223200802000000001064518478670020000000013448934627720200000000163367701497002000000001886577251939020000000020276990162570200000000193614719485902000000001429137133792,
   1999999999999969886320019999999999999530658720199999999999992917153901999999999999896992333019999999999998567587430199999999999981215127601999999999999773884217019999999999997657683410199999999999983453228602000000000000065143873020000000000006038980370200000000000169207049102000000000003713364616020000000000072585128330200000000001320993271202000000000022847839247,
   2000000000000000000549020000000000000000003350199999999999999999924401999999999999999995962019999999999999999877050199999999999999996885701999999999999999928557019999999999999998465340199999999999999968618601999999999999999383455019999999999999988295910199999999999999784556801999999999999996145935019999999999999932909520199999999999998862893801999999999999981237580,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000002020000000000000000000040200000000000000000000902000000000000000000019020000000000000000000360200000000000000000006802000000000000000000123020000000000000000002080200000000000000000032902000000000000000000470,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1707346173447646256082017784821079690649699970185812617061349261525901945155557824967536842020382333333837862557550213582500048243405651702236220132021823798768023375588441650411968950243786278237028618926802535070175235038209720026270744021318263906060271176541842779975476502787073289635669388005028510130056171068503630290172968025994549154702937543192960925731734,
   1814968489675021425524017638605436766783473130171400855059675897132301666533458431101125735016225776679796986291320158328153287717261555301549758525039961961123015230695459593458099530150419690889342040157001494018551967631102835014932830662315888233320150258613477999387783401522348978291099303995015527993881825308909200159395590072250087276101645615623850338226888,
   2211536309091031190900022205818041205514014570222574577484188860630102226604248702883864277022227973279744514744260221404208682359947792902200144550460814773328021810104144677720715790215665417228117338778302127206337178480987520020929184719631359725580205416577465908051756402011447011469364521977019653816383992120102970191670400946012055651701866254631241725805889,
   1936810015323288833870019456197634641496706030195656668746278758046901969607942937750795614019846461568689856300390200152703595516727103802020038219455587224198020399095003440061741510206081451153390507394702082373942635892452990021041603177683988337310212570432707596864188202146502664639592971121021660272843082465173380218373594363138835590002199083865571268587155,
   1986739302944372774079019803959463431624353790197367799997554951771401966710539953812402116019596401717724829396480195263339557238274192301945874242382519468311019395611801668924584890193390330978734871606601929115893334933328499019254152800822179434860192301331792026145221601922111359886742911079019228939955741181525760192552265514323903018801930129248701245916704,
   2012346314726108781253020137610870478639889010201503734682173161021302016114627926938212537020169291452854627513610201741531100166994085702017507511717122259694020171421210253688518920201625970989551024543102014807407301477491008020127413530363207699040201002917541055385180102006652418593321526321020026088381423196910660199791447914058863875401992605449628688647126,
   1997941713394922379489019980044875007358549370199815176898602243878101998397007081048600657019987528910464321682540199923073956002227082101999839833108992449031020005867056478140122860200147441587910247589702002501822371270795925020036628901546527635500200494605924200659126102006333707509236104286020078017413688575389490200931934751394893116902010848937575129750751,
   1999943851438740505992019998783579454914565940199979737019686630129001999699924117683045962019995855243924256008010199945428625247320508901999307083300712333966019991456959042299640260199897295352643363533701998792863303654801284019986107162667725969960199843316193774334458801998268241666485892216019981253710843542491500199801526249815107715401997949778983658276786,
   2000025594592659375306020000323547545575638990200003997591337939060102000048337726441641747020000572311748209581350200006633998312324910302000075222206827704756020000832930928611961590200008981055608925719402000093864835481180928020000943740818426797700200009008776530305833802000079599855093968350020000613736962267905680200003378036805347206401999995152041221335291,
   1999999171760778055766019999990472220250141040199999894112685072269601999998873352217226659019999988707577445934820199999896835379525932701999999210355072625552019999996509927639682590200000035492731636349302000001397073538501940020000028616223106498740200000484002175106820002000007427668712685745020000107190628280894620200001480119404558581502000019744974732157664,
   2000000000348607641981019999999981928279022470199999999451823591488001999999988670428727664019999999798087868458590199999996688436412094401999999948627897017840019999999235551266997960199999988999872321535901999999846178320067463019999997903223487083750199999972085727740478101999999636681204987749019999995375391596234970199999942451645848083901999999300663592678122,
   2000000000036751244587020000000000592129338290200000000009264717956402000000000141148489665020000000002097229980900200000000030415260966802000000000430589601184020000000005947239738460200000000080031070013102000000001046780716387020000000013255916316040200000000161490810411802000000001872147904434020000000020239026909810200000000195276270863202000000001480668045775,
   1999999999999970795374019999999999999543901300199999999999993101343601999999999999899403399019999999999998596452860199999999999981509963501999999999999775856531019999999999997645978790199999999999982611954602000000000000042221528020000000000005541966750200000000000159568324502000000000003539086776020000000000069589381080200000000001271514503602000000000022057682656,
   2000000000000000000549020000000000000000003670199999999999999999936401999999999999999996294019999999999999999885010199999999999999997062201999999999999999932249019999999999999998539170199999999999999970040401999999999999999409938019999999999999988774410199999999999999792956901999999999999996289326019999999999999935289690199999999999998901284101999999999999981838254,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000002020000000000000000000040200000000000000000000902000000000000000000018020000000000000000000350200000000000000000006602000000000000000000118020000000000000000002010200000000000000000032002000000000000000000461,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1702929583070511977325017734638645380241417300185257320495901609950901939149539351083257691020318697482048316452110212921188753583299791002229476487370809112195023308127114318808340010243124905493030957219802528728143282313612675026211450848235182026390270638872785175721124402782385079155272185386028471420600683441786670289879470936058797833202935649892009734633019,
   1818393625579196646114017672408645550424973710171727063322399127022101669601654760624752361016253756135566231024970158573376005200540081901551792150751946511771015246160005733136963890150519366988506995019801494410844248506256080014930254896645441865500150164417902263317162501520700385566790213230015504353259467724475310159088190847825592276601641852301560919222632,
   2210806649307710226726022200945203785092376880222553108231351334972202226688565488652474475022232023910924845588760221478411715363031943602201233489580909704812021824492559631088174980215843840918268505650902129323545699352489041020953480496504768176820205687884848776504493602014406528309943445382019685426467403535826370192001413731952709897401869654760931177617990,
   1936298763675488359366019449657836197464953000195577097667957648563901968675020876607956684019835842658144804192420200034826304955058796502018758531841249007471020385486857516480099650205939601879560266709602080924618809287979209021027100409871592951560212428553684118617535602145149793978931538414021647761009906556834080218262281036716735564802198144931779547752316,
   1987146231111018385946019808317471732755122120197413512717697288130501967179971347434753876019601114927591008760310195309493066619162544901946313235610014775473019399640237621116357120193425581915626975239001929403624751235284332019256238860551079906150192312893368704729195801922121013074190119266019227860297895349485140192528715714372013849701929758467890143057204,
   2012248470801121855049020136704329441849210610201495776363687167087102016050265204251717269020168843296644102260970201739443678771717107002017514914730973297132020171819378136412796770201633572511107136469302014922892766244748393020128989026558305795740201023054069100329756602006898349991555731360020028989378323088138990199824707098369758784801992977472170274906845,
   1997940197917404516873019979978245745367529700199813904866599412825901998377350013734114886019987254868310906466400199919488938539590519601999794995729876668256020005325454883491925580200141085178201589196102002429075266381263588020035815277086835355140200485703538807020579902006238394650705730775020077019530201047519060200921734918933900543102010747443875236928868,
   1999947697142993048440019998831933532872792050199980327295552456276501999706945432814137712019995936799017053728500199946354633162973963801999317363124048324297019991568456610247711780199898474926969484551901998804998974526696102019986227974917407224310199844470223174852621501998278661688416617244019981340015777049811770199802135150510888932001997952503842589580662,
   2000025176086806992346020000318764021935989810200003944302886639524902000047760888259147519020000566274476267288100200006573416207801207202000074648019009288113020000827942745957674840200008944170954712676302000093691953971718692020000944746220959761030200009055013795200276102000080522202928568877020000628618349236504270200003594477722688061201999998103815843843103,
   1999999180345202243427019999990551349618737810199999894726223414860401999998876180880287977019999988682480223719050199999895789598376247501999999188697132076828019999996141966878411820200000029835765705153102000001315431544044424020000027490408042746180200000469023706080252602000007234286386450942020000104759332846881770200001450291244115102602000019387515903096431,
   2000000000451262575180019999999983775322396810199999999482264180273101999999989143674617886019999999805131911791780199999996789665281156201999999950039554579019019999999254713283082130199999989253516003575101999999849455081275699019999997944538836057380199999972593734730214001999999642761669674834019999995446014546728710199999943243473914204201999999309158782566546,
   2000000000035560664327020000000000574141567810200000000008999972207002000000000137350622435020000000002044141922400200000000029692951720802000000000421044354872020000000005825169337860200000000078529373014202000000001029191488294020000000013063440126360200000000159600784387802000000001857265786946020000000020191379034860200000000196762587477902000000001529304254199,
   1999999999999971680650019999999999999556833010199999999999993281828801999999999999901777115019999999999998625081840199999999999981806709301999999999999777945327019999999999997637376090199999999999981837239802000000000000020580790020000000000005067983650200000000000150323097702000000000003371266777020000000000066696043790200000000001223610752702000000000021291067806,
   2000000000000000000548020000000000000000003960199999999999999999947601999999999999999996605019999999999999999892550199999999999999997229901999999999999999935769019999999999999998609760199999999999999971402901999999999999999435371019999999999999989234830199999999999999801054801999999999999996427814019999999999999937592820199999999999998938504501999999999999982421847,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000040200000000000000000000802000000000000000000017020000000000000000000330200000000000000000006302000000000000000000114020000000000000000001950200000000000000000031102000000000000000000452,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1698555109614756370109017684838161108154566610184705350549455224642901933170900547143826036020255267706368958264600212261181933877859796002222737650189802339481023240626110671776086380242462220179819397340002522363615314337419999026151838725534616318870270097090801984296426702777646869022288133360028432128096172704324050289579389252155163655702933684160843662062052,
   1821819219419648485020017706264245814850300570172054293508707819228801672685153126084439768016281939425467649041520158821134037383052986301553855873518541289670015261969545039145944640150622887583758810675601494844958986410491475014928124394664809627600150074868327303189144601519099330868300706147015481189526025724683300158785477341696324661501638133984911889609633,
   2210061981389987152364022195901013734748144520222529734833029026545302226752215678865894705022235855011902607789450221550330044149295995102202299128224231581091021838648253337214877100216019991690857353381102131419105725347178886020977576095810751294060205957408592792527946402017350928856897738199019716917727566966574690192331609269550971444201873050852794788292844,
   1935796981240097824927019443213255328795443880195498461420940626331301967751031822419026568019825306395684764059250199917682832956649421702017484997891319500907020371925894285429001260205798057188236275818902079476452087439066710021012588440148996915410212286359497474301503302143791426880830172213021635170096284784175810218149934225178680873102197193276852309226103,
   1987551003128603502742019812658412941909266640197459109732625156292801967648891664295580493019605830379190621536560195355750417077569799401946754146929967884326019403697138594596599210193461213245730739646801929696124134177682722019258382058940030294310192325116450187155020401922138109921679158554019226862352364111339060192506042853873905688401929396897736551334057,
   2012150277544457390783020135791821999939045550201487731581595175187602015984754590271104374020168380743006074520460201737183021774211156802017520300906119138529020172194712000313572570201640921875699386962202015035657796664001979020130535833216503667600201042894968790077600102007141309250549520423020031861303464783859640199857690944982465583801993346990271161319222,
   1997938993146299689089019979915332568772069700199812676006305494097501998358181590830399377019986986223070651117830199915962111037581830101999750770473889374752020004790124460280862040200134791132993441097302002356926761787711726020035007144044280613480200476848437126537009202006143449604641726297020076023975716206536450200911541864709165322402010645823295788246095,
   1999951480116026335253019998879601222007253050199980910262467732305501999713891246680634682019996017601660148800830199947273474805984541301999327578855487858206019991679435235572244770199899651052297087080801998817123249728520621019986348964511907321610199845629559152936752901998289176250376303026019981427739054682629640199802763483634937191501997955479753846662947,
   2000024761652682828297020000314019257128536300200003891351537337432102000047186527835594465020000560248337393409320200006512753626992163702000074070477523938170020000822888568219572010200008906227262842298902000093503723870203018020000945543000292473210200009098543373481422102000081410664704152087020000643088494091792540200003806062717171759802000000999702969570209,
   1999999188943952839071019999990631228483444730199999895355858903263401999998879287220783377019999988661686113758230199999894806182372598401999999167900648516507019999995785463858445000200000024326410521725202000001235638016089028020000026387136112943540200000454313182347739402000007044006982570676020000102362996984121850200001420845196366876502000019034088826624575,
   2000000000549539895002019999999985557117296270199999999511767559618001999999989603879482702019999999811999616267010199999996888573104769401999999951421455390694019999999273503854785890199999989502651651178901999999852678796342291019999997985251891964070199999973095196946231601999999648775062272115019999995516007978508550199999944030266625602201999999317628051138228,
   2000000000034403501758020000000000556627478990200000000008741754409402000000000133640062680020000000001992183346610200000000028984698051102000000000411665767555020000000005704949306350200000000077046227273202000000001011754704348020000000012871593106140200000000157699226886502000000001841957645567020000000020134464724870200000000198079901865202000000001575135115670,
   1999999999999972542628019999999999999569458620199999999999993458638001999999999999904113189019999999999998653458340199999999999982104945801999999999999780141682019999999999997631704660199999999999981126035102000000000000000169868020000000000004616186550200000000000141458072602000000000003209701813020000000000063902114080200000000001177238848002000000000020547392033,
   2000000000000000000546020000000000000000004220199999999999999999958001999999999999999996898019999999999999999899680199999999999999997389301999999999999999939125019999999999999998677230199999999999999972708401999999999999999459791019999999999999989677780199999999999999808860301999999999999996561552019999999999999939821110199999999999998974585701999999999999982988761,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000802000000000000000000016020000000000000000000320200000000000000000006102000000000000000000109020000000000000000001880200000000000000000030302000000000000000000443,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1694222977967200594460017635422558868415291550184156743127030057756001927220062318330885235020192048779196020551000211602532246313577978502216004187976503003313023173091417955784787400241798284207929136856902515977219000435015346026091913889739084956550269551256545416471306502772859235238088720709028392257863485502577110289272770479407188789402931646404934495710046,
   1825244961700396484281017740168978091139294860172382511987444054293701675783613529515374930016310323184196486213780159071394827562556217701555949386425946143410015278121272136891292500150730228017671873759201495320690845519108887014926437583261138077860149989954436572320899701517545770462529296002015458502881409958719500158487458240483987299901634460829526592700831,
   2209302453506535236433022190686827140959853780222504469188309470648402226795297698401241519022239467323891323158900221619968308035487489602203341482044714043284021852571049936901857120216193864273323808228902133492928173553954367021001470258493136792360206225132459448188289202020280015438296578138019748287855547036301200192660961441515345759501876442619183827348756,
   1935304656947538802422019436863925305886511000195420761898858867601301966836011236041108314019814853306874864773840199801280163330781696902016217704492400333131020358413146324847330840205656828928611144039002078029574594857152910020998068705494718232190212143865424972944676102142427722287791056045021622501720634375824690218036570044684537746702196229057448894830067,
   1987953592636727783693019816981955996888325710197504587072338187121801968117254966804825797019610547556470339589310195402105960053302696901947196915979536116273019407781874288882855360193497218539498271969501929993327494317011270019260581776279571508930192337995223074143100301922162598015853526591019225945671251547870870192484243403517891686101929044514233288795124,
   2012051750598548416527020134873519989783214680201479602176682291746302015918115316281652454020167903987671396566480201734751064991253449202017523688763045553337020172547381908059145640201648020561044238254702015145714205939896357020132054031491841786130201062440610919323636702007381295010105805244020034704086705152494840199890398138524331507701993713984278946242290,
   1997938095045314492219019979856094878141647280199811489924076727113801998339498168750461186019986722943123029036210199912493225838959816501999707155763833290612020004261060603604408390200128559539222579710402002285379257112275797020034204543500828606400200468041215480060407202006048880293844247273020075030849587324310110200901356782714847686402010544089704373274426,
   1999955200790346470121019998926586068582209460199981485944432595289001999720761644220732117019996097650721553506070199948185114612715210101999337729853191477161019991789885226536604980199900823595365822603801998829234404813551957019986470110109157692590199846793946858116747301998299782401235750444019981516847444194879880199803410884824508476901997958702828067989252,
   2000024351294191560973020000309313469377934400200003838741773786115502000046614718457630541020000554234404501371980200006452025238734785502000073489773329928936020000817770786956797800200008867253518071370802000093300486236540334020000946135058891543740200009139408693051857902000082265709886531822020000657152312923218880200004012841398700648602000003840180653004982,
   1999999197553766013609019999990711809102139880199999896000928500464501999998882662397150653019999988645081183776160199999893883707654080701999999147948332236439019999995440214499490570200000018962326512873902000001157666966650605020000025306128842387370200000439867747696975102000006856802853751419020000100001375157161990200001391779393186981102000018684684099586529,
   2000000000643560946557019999999987275299055730199999999540355139076601999999990051315698751019999999818694346377000199999996985200143565001999999952774064227711019999999291928120824600199999989747332977943301999999855849982764301019999998025366985293260199999973590140061979601999999654721339137293019999995585366842226790199999944811907227482001999999326069324845532,
   2000000000033278956765020000000000539576581240200000000008489932254102000000000130015219051020000000001941336285640200000000028290315511002000000000402452252384020000000005586571580330200000000075581713217502000000000994474027009020000000012680458402950200000000155787682995902000000001826249388066020000000020068690549750200000000199234290733402000000001618247960906,
   1999999999999973381783019999999999999581782930199999999999993631802101999999999999906411381019999999999998681567510199999999999982404276101999999999999782437083019999999999997628800650199999999999980475402101999999999999980938701020000000000004185757100200000000000132960336302000000000003054194521020000000000061204664400200000000001132356613202000000000019826065375,
   2000000000000000000543020000000000000000004440199999999999999999967601999999999999999997172019999999999999999906410199999999999999997540601999999999999999942323019999999999999998741720199999999999999973959001999999999999999483235019999999999999990103890199999999999999816383201999999999999996690686019999999999999941976740199999999999999009558101999999999999983539394,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000702000000000000000000015020000000000000000000310200000000000000000005802000000000000000000105020000000000000000001820200000000000000000029402000000000000000000433,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1689933408410212787134017586394725710151788090183611533705372900715301921297441601199282188020129045437387385253820210945292043847524738802209276665788371269936023105529005855585618680241133159387817706499502509569581823144047248026031682584083088626490269001430823378743663502768022756256965285278028351815256873430839480288959662542981376390402929537034767224278859,
   1828670544222178993425017774119592055667429250172711685176367509030901678896696000729157042016338904041834464893490159324125722154368335801558072381076016799795015294612361682835186190150841363383325613112801495837831523297115972014925192855318018444580149909665535093334952301516039656508874397679015436293481934507262480158194141777655004845801630832986413098390138,
   2208528214518259923724022185304009732388835820222477323319523482124502226817911462358091657022242861605412366136440221687331341071056841702204360568829516400413021866260796392944833860216365453631955354858802135544926408016411927021025161750029430235220206491040450677640072402023193592680133116858019779534563737370719540192989444321521525378001879829774079484991917,
   1934821778817911970181019430609869394065263690195344000888079149195901965929993454886358331019804483905780697847300199685625164922306000902014956737410578233881020344949635600941426850205515928852786398958302076584117606290822959020983542635901748840560212001086692031827042402141058838829000623882021609757500522434042910217922204627589640040302195252430651479765907,
   1988353973725370717907019821287774307271286700197549940809918453423301968585015717880474329019615265946934439953050195448554076636098730601947641482618937204250019411893815765702235530193533591371102686187601930295170769916760792019262837390958503061560192351523842575070359401922194424502728931868019225109800990472319320192463313764994225954001928701292567574199672,
   2011952905493858807136020133949594310098537900201471389982727526834502015850366572786375681020167413226308360821080201732149747542685321602017525096898612454725020172877559150883572470201654870061993649636502015253074027835861955020133543705228314276660201081691397789078838202007618306267099655532020037517661833969204110199922827405822443048701994078434982765321091,
   1997937499584385329566019979800492046606301590199810346224942417774501998321296078708638742019986464996464472254120199909082030058945415101999664149955790958408020003738257896873322400200122390474317652704302002214435044116521922020033407515349776539800200459282457444719894402005954694508204917599020074040249821253531280200891180853740090412302010442256843955792739,
   1999958859602450145468019998972891681756740700199982054366333560623501999727556722027834615019996176945215104630130199949089518773581537701999347815495720925122019991899797121550540680199901992425436580590701998841330742146854888019986591390643308820070199847963134184994280601998310477215979427922019981607307947772607550199804076991646771315901997962169189471215781,
   2000023945014213298544020000304646863425042850200003786477909671588302000046045531342434919020000548233726121666750200006391245433271847802000072906094299072963020000812591760634341750200008827278363108336602000093082578748210512020000946526267659030410200009177652911414148302000083087805952644608020000670814712022213850200004214863411858475902000006625728952515312,
   1999999206171466894280019999990793044845084140199999896660782649127001999998886297726146703019999988632553301157630199999893020770091315101999999128823100857048019999995106016784816480200000013741193123924302000001081492561893823020000024247108689425980200000425684546183656002000006672646230308731020000097674218972014820200001363091917403979502000018339291581683413,
   2000000000733444558859019999999988931472263940199999999568047965804801999999990486251547461019999999825219422728050199999997079586221355501999999954097842008356019999999309991193590460199999989987613654474901999999858969161094886019999998064888528141400199999974078591274037501999999660600481229588019999995654086454087580199999945588284093028701999999334480598950028,
   2000000000032186244531020000000000522978559970200000000008244375286302000000000126474516934020000000001891582872470200000000027609619218502000000000393402191904020000000005470027357040200000000074135897182602000000000977352879164020000000012490115374290200000000153867640901402000000001810166102930020000000019994451700300200000000200231677836002000000001658728127944,
   1999999999999974198585019999999999999593810790199999999999993801353801999999999999908671509019999999999998709395630199999999999982704325601999999999999784823402019999999999997628506840199999999999979882509501999999999999962838910020000000000003775902410200000000000124817349802000000000002904552860020000000000058600840540200000000001088922848902000000000019126510380,
   2000000000000000000539020000000000000000004640199999999999999999976501999999999999999997430019999999999999999912780199999999999999997684201999999999999999945370019999999999999998803340199999999999999975156901999999999999999505739019999999999999990513740199999999999999823632601999999999999996815360019999999999999944061790199999999999999043451101999999999999984074136,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000702000000000000000000015020000000000000000000290200000000000000000005602000000000000000000101020000000000000000001760200000000000000000028502000000000000000000424,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1685686616617943113320017537757503632799935710183069757331226699102401915403451339573822944020066262381955397633470210289513371507355976002202555646199833499952023037944826014680486930240466907424631582218902503141331022408965581025971151057930606072810268447674593516477899402763138012926449106321028310805663407760711520288640113782479409050702927356465787710697297,
   1832095660106247425995017808112846799042708530173041779545111829993201682024060629034487462016367678624182667270750159579293974111373581001560224547620665547759015311439968702981297090150956268527556183584501496396169780894185508014924388569990382475580149833990551840688301301514580937078679158621015414561440460972798950157905535734400150726901627250601966904683269,
   2207739413960190242696022179753936699006314350222448309370482018757502226820158359332895169022246038632141315754000221752424170682699144702205356408487712023477021879717362403495928020216534754971322000331402137575016237411757285021048649360443454751960206755116809360687638602026091467515241087573019810655585988828544450193317032175879027505301883212033113226560100,
   1934348333967566149052019424451100908475222990195268180068121864020401965033011695583577192019794198694977899907650199570724591521821551302013702181288555031619020331536373419043961160205375368615074196138702075140211537700585769020969011654267679407040211858038470894971449902139684934805876165811021596939052507439697940217806854120749442548302194263553947352865162,
   1988752120934663102506019825575545760533008280197595167061682208358601969052128783415411971019619985041679164507270195495089178005412974301948087786936773127713019416032335510831266160193570325319132912931401930601589834533915313019265148279544592282760192365696433345521850001922233536096170950555019224354282426018794650192443250271795649863801928367207128436509774,
   2011853757647870619078020133020214907602184190201463096826328054912502015781527507386687433020166908654498135924940201729381011575985968402017524543983055397492020173185416216836469430201661471890208017335602015357749513400669467020135004940928131964910201100647762910276265002007852342372838627581020040301966551919078980199954977515738989647801994440323612305554726,
   1997937202740219305995019979748483426333778770199809244512679680896901998303571627555440710019986212350717416527360199905728265680313303101999621751340093434682020003221710121340337890200116284006289091186402002144096307505483096020032616098302407181830200450572733902142623802005860899904962143159020073052273078299030190200881015245337215543702010340338332219803301,
   1999962456992682191843019999018521731961291290199982615553925607988501999734276588159210073019996255484298489499100199949986655213480300001999357835181854363542019992009161687537713390199903157414278490440601998853410590821074912019986712785324474413330199849136871777813923901998321257795834361232019981699087804259017830199804761443631247270901997965874976284911793,
   2000023542814623939037020000300019630752739610200003734564091028085102000045479035662512468020000542247326643744990200006330428324454125002000072319625234701969020000807353814740843310200008786330098932178102000092850335692315765020000946720465715520900200009213318911875277402000083877418334040946020000684080587112788290200004412178426045836602000009356829809530317,
   1999999214793968147931019999990874890179551940199999897334785112928901999998890184681314359019999988623992119553730199999892215985189915701999999110508078958013019999994782670766133620200000008660708982966302000001007089125251888020000023209799094745890200000411760722837936602000006491509229661379020000095381277297707730200001334780804296905402000017997900413216434,
   2000000000819307081189019999999990527211139180199999999594866728072101999999990908951242215019999999831578122155180199999997171770723689601999999955393245740770019999999327698158063660199999990223547290071901999999862036854664360019999998103821010235590199999974560579248175401999999666412493407424019999995722162487029720199999946359290616454201999999342859936268948,
   2000000000031124595357020000000000506823275410200000000008004954906502000000000123016398693020000000001842905347360200000000026942423984102000000000384513940281020000000005355307129990200000000072708831947802000000000960394451867020000000012300639695210200000000151940533329902000000001793732078095020000000019912132223110200000000201077836810402000000001696658995084,
   1999999999999974993500019999999999999605547080199999999999993967328001999999999999910893438019999999999998736930110199999999999983004740201999999999999787292889019999999999997630672400199999999999979344630301999999999999945823746020000000000003385854380200000000000117016939002000000000002760589994020000000000056087860180200000000001046897315002000000000018448161920,
   2000000000000000000535020000000000000000004820199999999999999999984601999999999999999997671019999999999999999918790199999999999999997820601999999999999999948273019999999999999998862200199999999999999976304201999999999999999527339019999999999999990907890199999999999999830617801999999999999996935711019999999999999946078340199999999999999076293801999999999999984593371,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000702000000000000000000014020000000000000000000280200000000000000000005302000000000000000000098020000000000000000001700200000000000000000027702000000000000000000414,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1681482813652999067308017489513689485835861850182531448619645450247801909538500460895171562020003704277764003502640209635247962731849258102195841689259855936327022970344811559003472890239799589912999312459502496693093539976271830025910325566193879134160267890048957262153433702758205588427600091466028269234502393000851670288314172946309980164102925105118350075069884,
   1835520003817940777554017842145511093100258210173372761618124713856601685165367594831600274016396643553093570913730159836866746340104931901562405574796271580144015328601228931968855050151074918054219483570601496995491473705615155014924023052981574999480149762918042149915263201513169556174989477067015393306826546116221720157621647440553205598301623713817974058405628,
   2206936202023383695942022174037992511073320120222417439604708617249502226802141234618848396022248999196753259384060221815252016305457012302206329023038814244557021892940640313541510850216701763733690105041202139583115912499090956021071931904315534553320207017346019800772757102028973449191950928081019841648677735138039460193643699465172589990801886589113586907789462,
   1933884308615730917450019418387623269756814850195193301012088437835801964145098056747100867019783998165562922209350199456585081788637531202012454119642911857422020318174360375848716480205235159771312796536102073697985937367916568020954477176286096471900211714735879363289810302138306168177714691951021584047991981602401250217690534683830531096402193262585211236586656,
   1989148009254605270266019829844952727579963110197640261987325424988601969518549434680093748019624704335426432736870195541705705863871466901948535769255293929915019420196807495388851680193607413967283774069101930912520504567370721019267513816865013826350192380507090323418588701922279879086372568010019223678650899381659130192424049190021043228901928042231514171732679,
   2011754322364095856742020132085550763418567340201454724526725942965302015711617222686574955020166390467710416921230201726446801992681027002017522048757001404091020173471126759126711700201667827573829475224802015459753127692079108020136437827719885373500201119310170705625779002008083403030397869433020043056942448271287610199986847279002596406001994799631836772184444,
   1997937200496827867610019979700028354937123900199808184389887550257101998286321098607048166019985964973139306608130199902431669648257414201999579958142288791566020002711410265650771790200110240193819505601602002074365125739372722020031830329894748687290200441912603088033464002005767504008972874105020072067014672279963280200870861111792059182702010238347660938750971,
   1999965993405094529601019999063479949286674330199983169533814366695901999740921361945283391019996333267271273815210199950876493572179721701999367788330400541711019992117969918285328900199904318436155663387701998865472306568781121019986834273638432507290199850314913034520778701998332121268393133643019981792154491314262010199805463882301551691301997969816341173026873,
   2000023144696315365092020000295431949810428490200003683004298645690402000044915298570480834020000536276206558769940200006269587751962566802000071730547889981128020000802059241911252160200008744436685176373502000092604087958453185020000946721460193176300200009246449299866987102000084635010361677468020000696954822596226310200004604836125762774002000012033966929195624,
   1999999223418268574092019999990957300654523420199999898022312817948901999998894314891441722019999988619289065306410199999891467987990820101999999092986597661500019999994469978567818690200000003718592056429502000000934431140436504020000022193924529348070200000398093424355682902000006313363865655429020000093122296386003860200001306844043071450202000017660499032647411,
   2000000000901262419272019999999992064059904990199999999620831758802501999999991319674956268019999999837773677850630199999997261792596618201999999956660728472436019999999345054070766040199999990455187414964401999999865053589308346019999998142168995043670199999975036134066427901999999672157403737553019999995789590962032640199999947124825107297701999999351205465933470,
   2000000000030093254479020000000000491100761290200000000007771544369602000000000119639323892020000000001795286064060200000000026288544433402000000000375785825433020000000005242400723360200000000071300557257902000000000943601711897020000000012112103463660200000000150007738967002000000001776970819383020000000019822105252200200000000201778393985602000000001732122013547,
   1999999999999975766992019999999999999616996700199999999999994129760901999999999999913077083019999999999998764159360199999999999983305186401999999999999789838157019999999999997635152640199999999999978859138001999999999999929848049020000000000003014869060200000000000109547285602000000000002622124171020000000000053663011430200000000001006240713702000000000017790467001,
   2000000000000000000529020000000000000000004970199999999999999999992201999999999999999997897019999999999999999924460199999999999999997950001999999999999999951038019999999999999998918440199999999999999977402801999999999999999548067019999999999999991286900199999999999999837347501999999999999997051877019999999999999948028380199999999999999108114401999999999999985097477,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000602000000000000000000013020000000000000000000270200000000000000000005102000000000000000000094020000000000000000001640200000000000000000026902000000000000000000405,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1677322205963559877235017441666034873029973340181996641752354692720701903702993853015650579019941375753230224155200208982547235752180739602189135352449889314923022902734876623848783840239131268331851561527602490225495963995019522025849212368753537159260267328615153889258367402753226068215269672363028227107224779344661030287981889186040818043202922783417663793064422,
   1838943271190038918250017876214363655935755620173704597977591468800301688320277201077832170016425795446802207475420160096811115112592098401564615149958097652522015346093259152740564630151197286327465154562901497635579582095796429014924094596822569303920149696436190153263556701511805453752622267976015372529666593013749450157342483775548429447401620222771614693395398,
   2206118729536846450911022168157570737992712530222384726403667601768702226763964373333252940022251744108767068317310221875820288000577857902207278436601141574054021905930545024512607220216866475598415222955602141569146123338228511021095008220790230784340207277712808177439712202031839349282485560127019872511616115936340000193969420845878259496801889960734492649828363,
   1933429688091211734732019412419430060510504420195119365187098053086801963266283521852160360019773882797164980244660199343213159186461491102011212634861507218724020304864586313020005090205095313778195821759502072257569477138905099020939940610339257774320211571193979536466622602136922696547445116768021571085933014068674030217573262487628138422602192249682687648430947,
   1989541614124732441488019834095682067706268520197685221790063157261801969984233350661114569019629423326556907347480195588398132864376096001948985370135601234023019424386607236578165990193644850905041267011801931227898546767605022019269933376086511529120192395949879563632107101922333399348330625982019223082436331695459670192405706719182072479101927726338539846024841,
   2011654614831112609082020131145769879735678680201446274895637350575302015640654774220391271020165858861279291250600201723349066176609434902017517630028499415956020173734865564563593370201673938657155597312902015559097546498038951020137842457326612549930201137679116209768350002008311488291930518365020045782534978229232580200018435548035673802601995156341763808838808,
   1997937488846053177814019979655086161812419640199807165458060450940401998269540752469402867019985722830631560683160199899191973965017779701999538768524110278346020002207350535413366600200104259086354547015002002005243471852781673020031050246494438712730200433302610643093904202005674514213000629707020071084568570781205640200860719594096430390502010136298195367840811,
   1999969469287306530156019999107770121885665340199983716333438402421601999747491173799596808019996410293572931632860199951759005184675417601999377674380011969276019992226213032776388090199905475367813679925401998877514271671416145019986955835346284053130199851497014110309972401998343064787731043588019981886475727510337700199806183951206437253601997973989451652112619,
   2000022750659215472285020000290883986237208200200003631802350469644502000044354385223844677020000530321342703153330200006208737283549594402000071139040986547499020000796710302054237650200008701625740576804602000092344163032399291020000946533026038623240200009277086399380977202000085361043212001389020000709442290809813740200004792886201038297602000014657625662504226,
   1999999232041451708070019999991040232885441230199999898722755694146201999998898680139014602019999988618337323700220199999890775432967577101999999076242194169086019999994167744390489660199999998912579796126002000000863493254340561020000021199210541228760200000384679799774653302000006138182057719375020000090897019989301150200001279279578317354102000017327075193975691,
   2000000000979422071277019999999993543533165890199999999645963039146201999999991718678851362019999999843809279505150199999997349690345664901999999957900739242675019999999362063958756340199999990682587463104401999999868019893102908019999998179937115969570199999975505287175173501999999677835262815550019999995856368239545380199999947884790685984801999999359515382158931,
   2000000000029091481893020000000000475801223500200000000007544018783102000000000116341769503020000000001748707495570200000000025647795125602000000000367216151108020000000005131297325460200000000069911100331702000000000926977409145020000000011924575303690200000000148070583848302000000001759905068625020000000019724733237350200000000202338831156402000000001765196739853,
   1999999999999976519519019999999999999628164540199999999999994288690801999999999999915222404019999999999998791072800199999999999983605349801999999999999792452168019999999999997641808880199999999999978423504101999999999999914868199020000000000002662226000200000000000102396918502000000000002488978613020000000000051323651360200000000000966914672202000000000017152884578,
   2000000000000000000523020000000000000000005100199999999999999999999101999999999999999998108019999999999999999929820199999999999999998072801999999999999999953670019999999999999998972140199999999999999978454601999999999999999567957019999999999999991651300199999999999999843830201999999999999997163988019999999999999949913870199999999999999138940801999999999999985586826,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000602000000000000000000013020000000000000000000260200000000000000000004902000000000000000000090020000000000000000001580200000000000000000026002000000000000000000395,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1673204995380928830882017394217246061216575900181465370476157592550801897897332341445656438019879281400029982926170208331462290014150305802182437190642187139344022835120915884079006510238462004039268466189202483739164473827068255025787817729880110409560266763434554572361329202748200039958343508860028184429312574063493010287643312050731482788202920391793740515454727,
   1842365159445893200107017910316193414959116990174037255266341833364701691488449904621751975016455130920256415739560160359094073473660885001566852959114709728988015363913157536749782200151323347475021211076401498316214242280695613014924601461153291341340149634532811241401660001510488565738541016873015352229944005707955320157068051169416626531801616777595466984455599,
   2205287147949470639328022162114073867052536430222350182264988264721802226705733483474386433022254274194388665247420221934134585060319640602208204675380024058755021918687013902044406210217028886481314095113502143533029996280233926021117877173581638469680207536202142973331457202034688981691095991596019903242200097209289010194294171171954108441201893326616532472949723,
   1932984456839146500025019406546505082532312050195046373954733584952601962396597962215869452019763853057959176426200199230615231931761162702009977808201008593081020291608030272175325840204955841992615295731302070819089943802832470020925403357392051419700211427427776566660773102135534677147484810561021558054488195000853790217455053712390313570002191225004973305429960,
   1989932911433727579502019838327425132973029300197730042716762743432501970449136620335786247019634141517142412587600195635160963030846798901949436530382791183624019428601111857873382650193682629728363004540601931547659685706931344019272406328795274767150192412018839070996830901922394042350320201503019222565163308045033870192388218993012728105501927419500244843968051,
   2011554650121625492323020130201039266710712670201437749737084206078602015568659168404366373020165314030379322212480201720089753724071553702017511306670065663245020173976808522098975520201679806700313542654102015655795653055883951020139218924033776588940201155755124767780786602008536598555953906541020048478693439961796320200049741216777832639501995510435938371375402,
   1997938063788087222195019979613616174406386560199806187317661028861101998253226827856806074019985485889748492975100199896008905784256268501999498180584443996207020001709522362789703150200098340724194215541302001936733214281165635020030275883307690841410200424743289665260589802005581937778019599687020070105027395592267610200850591819922680030002010034203173659347160,
   1999972885090366793713019999151396094387315210199984255981051607263301999753986165029463285019996486562780877809090199952634163061516063801999387492788997137447019992333882473505074190199906628088465828290101998889534894864910402019987077450484069568080199852682933920673385201998354085534517467509019981982019474361488920199806921295950142913701997978390490501309533,
   2000022360702308029430020000286375893083676630200003580961903990932302000043796358809751727020000524383688502809900200006147890217298701602000070545280233463147020000791309222484242250200008657924543482485002000092070884990595001020000946158905825581270200009305272249517928302000086055975854318551020000721547851299540570200004976378338006547902000017228292889904596,
   1999999240660684434197019999991123644539034820199999899435516516978001999998903272358662686019999988621031825049020199999890136993920690001999999060258611253540019999993875774513946750199999994240429277904302000000794250279835044020000020225383800779560200000371517001135745002000005965935639851380020000088705189476716260200001252085311447014402000016997615983930815,
   2000000001053895163628019999999994967116282970199999999670280202076401999999992106215107029019999999849688073461900199999997435502034996201999999959113723038085019999999378732818666350199999990905800755497701999999870936296106565019999998217130072633050199999975968071334207901999999683446143097594019999995922491011037990199999948639095180643401999999367787943027031,
   2000000000028118552166020000000000460915038710200000000007322255104302000000000113122230087020000000001703152239700200000000025019990665802000000000358803198880020000000005021985521110200000000068540476357302000000000910524083832020000000011738120466460200000000146130342724502000000001742556821500020000000019620368169250200000000202764488325802000000001795960867914,
   1999999999999977251533019999999999999639055550199999999999994444157201999999999999917329403019999999999998817660800199999999999983904934601999999999999795128217019999999999997650508170199999999999978035294401999999999999900842070020000000000002327227590200000000000095554705302000000000002360981399020000000000049067204600200000000000928881726002000000000016534885366,
   2000000000000000000517020000000000000000005210200000000000000000005501999999999999999998306019999999999999999934870199999999999999998189201999999999999999956177019999999999999999023420199999999999999979461401999999999999999587038019999999999999992001610199999999999999850074201999999999999997272173019999999999999951736720199999999999999168800201999999999999986061783,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000602000000000000000000012020000000000000000000240200000000000000000004702000000000000000000087020000000000000000001520200000000000000000025202000000000000000000386,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1669131379117522301535017347169983893572792150180937668101386626669101892121912667051358227019817425772808296863510207682043902641557911202175747756058500318131022767508804087647038950237791858267354698855202477234724785071561430025726147917656981778480266194568656453892378102743128093479969586980028141206278251902909580287298491481247516015702917930681340614544488,
   1845785367222332946356017944447799767950114070174370700190739831692901694669546347403291921016484646585446160364880160623682534643371871801569118686962396295811015382058003984672428430151453075391488949481801499037172777365845611014925541873006018682670149577195354550874028901509218824052535642053015332407599347326442020156798355603819579353501613378417511515304725,
   2204441609311990564874022155908913122079877970222313819800685219047702226627555678909910440022256590296353303767290221990200694599899712702209107767655852612837021931210006681901558900217188992534015941925902145474693090730863103021140537650976253519640207792799235375772814002037522162661936933429019933838250589129789150194617925496405520044401896686482137687941069,
   1932548598427822471599019400768822414811410460194974328571496654175101961536070140082992130019753909404680788709950199118797592954744648402008749719784557178860020278405660451239711500204816755671018479767702069382674230605983594020910866810887244389370211283452217424104965502134142266825701549340021544955268480539310970217335924546148891215502190188710999573358830,
   1990321877518982133701019842539877772014073530197774721058070873554301970913215744882831588019638858412977705210930195681988732172587761001949889191051036542077019432839700148647242150193720744040353756834501931871739611209673000019274932045076521524470192428707979631632040701922461753162365948475019222126351161595446460192371582080281643838301927121687900460928091,
   2011454443191550331439020129251524929624806050201429150847228362569002015495649360511935613020164756170001851505220201716670816175881126402017503097615744241990020174197132591473911180201685433278934682971302015749860534769984542020140567324657157692450201173538751732081614602008758734564612090626020051145370951320759660200080763220505412652701995861897341555861978,
   1997938921331983635912019979575577724413574860199805249568192332471001998237375542404954003019985254116706193521570199892882187505168954101999458192360295940835020001217916416100530590200092485138584597770102001868836117694430012020029507274386361338490200416235160763243856502005489781833534635005020069128482423332039960200840478903600365179702009932075706300804682,
   1999976241268616350000019999194361766324107050199984788505705695026401999760406487647338871019996562074608503258680199953501941869102781801999397243035131834963019992440969904775790060199907776479779099519801998901532611242017830019987199099362344413460199853872434143949005301998365180716121476076019982078753938290498380199807675564222050984201997983015656165110988,
   2000021974823652369335020000281907811032344160200003530486458627766502000043241280569725422020000518464174218063370200006087059583901553402000069949438346473567020000785858198058073970200008613360032427981502000091784574495419415020000945602809577111460200009331048601149293502000086720264999436196020000733276350106713860200005155362209629314602000019746456906387420,
   1999999249273215609428019999991207494318214970199999900160010749196601999998908083635599992019999988627269230625270199999889551363869108401999999045019796706569019999993593877299492000199999989699917332056202000000726677198461636020000019272172144921390200000358602184129437502000005796596369439747020000086546543948360550200001225259102115321902000016672107838980327,
   2000000001124788486613019999999996336265749160199999999693802536010601999999992482531950527019999999855413162882220199999997519265286785401999999960300120750843019999999395065615776960199999991124880484066601999999873803330109094019999998253752627232710199999976424520566803601999999688990138243457019999995987956290674930199999949387651025179201999999376021469280108,
   2000000000027173754256020000000000446432752900200000000007106132136302000000000109979217963020000000001658603024260200000000024404945814302000000000350545230081020000000004914453323110200000000067188688973802000000000894244073547020000000011552800929160200000000144188240401202000000001724947345065020000000019509351801400200000000203060566414202000000001824490260835,
   1999999999999977963483019999999999999649674630199999999999994596200801999999999999919398123019999999999998843914630199999999999984203662701999999999999797859927019999999999997661123160199999999999977692166701999999999999887728992020000000000002009198500200000000000089009843402000000000002237965359020000000000046891161940200000000000892105302002000000000015935951655,
   2000000000000000000510020000000000000000005290200000000000000000011301999999999999999998491019999999999999999939640199999999999999998299601999999999999999958562019999999999999999072380199999999999999980425101999999999999999605342019999999999999992338340199999999999999856087601999999999999997376556019999999999999953498790199999999999999197719001999999999999986522706,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000502000000000000000000012020000000000000000000230200000000000000000004502000000000000000000084020000000000000000001470200000000000000000024502000000000000000000376,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1665101549765294215208017300526863707400079340180413567500400859725101886377127464204303229019755813388893846537240207034342524940929557102169067598229150818511022699904395592464664900237120892117142626906202470712802094808064149025664209203404825874360265622079076718161622302738010820697777280786028097443664164539430300286947477804556523610802915400519919463207139,
   1849203594592346417313017978605992842097854770174704899523556446495301697863227387517344730016514339051731887876810160890543335414287899301571412016919584035128015400524860467589178380151586443741647784450301499798229728536344393014926914027090820051660149524410905476979349101507996156628203666107015313062530501641454900156533402613122624930801610025361136058731742,
   2203582266258959609494022149543508282024317670222275651735375120952102226529539462298840095022258693273766880006530222044024590136781987802209987743771973163117021943499505374086068040217346790143293201384402147394063395688133237021162988565833418978150208047489539652999042302040338710786682648562019964297610561292943050194940659072824983550601900040055488044179070,
   1932122095555552469971019395086346472279463430194903230189271700623001960684727711815633280019744052282640717929030199007766419872902785302007528448599565426585020265258434162170073490204678065968778506553402067948448328900986127020896332356642025730030211139282189674680517902132745622031481878810021531789883038660399520217215891183057406043002189140960014962305685,
   1990708489166105058489019846732740333271217610197819253148534543353701971376427639829313826019643573523611598093840195728876008292265164701950343293448607694132019437101752623235544310193759187451936043250401932200073985741608159019277509893593780464200192446011285642485805101922536476464709438151019221765514057831449240192355791985607090208101926832872017538406378,
   2011354008879123009986020128297391856286676090201420480014208237120802015421644252672979062020164185474931522414710201713094206751343204302017493021858183183466020174396015771973197440201690819983829752952702015841305479928290915020141887758510664590740201191030582157788719402008977897400915221068020053782524426249488880200111500535647173447901996210709389381143218,
   1997940057496162248624019979540930153902891750199804351808269341834001998221983093478337605019985027477391364162960199889811536866322997401999418801827758268962020000732522609447372630200086692351810015136002001801553843837420262020028744452635114258440200407778732111346598802005398053377916940233020068155023586257657860200830381946094994550802009829928775575969369,
   1999979538279553288177019999236671090572077170199985313937232803592901999766752304182939531019996636828903213339010199954362317909966175901999406924615469604541019992547467210986355950199908920425859944590901998913505882151430189019987320762565713270670199855065279223378341101998376347566711752431019982176647572531271660199808446405825655141101997987861163148917284,
   2000021593020402908538020000277479868616630420200003480379358097584602000042689209824368976020000512563707189137880200006026258148951785102000069351685067562143020000780359391315934000200008567958806766409502000091485548791240816020000944868414597372030200009354456913690802102000087354365049571487020000744632619068415870200005329887466564588702000022212607308052003,
   1999999257876374697433019999991291741947041570199999900895666382867801999998913106204060211019999988636947918439450199999889017254938964501999999030509902743657019999993321863191640110199999985288840665618302000000660749163022521020000018339304619987270200000345932508727572402000005630135935917740020000084420820347815350200001198798769620747402000016350536562152170,
   2000000001192206529786019999999997652409564130199999999716548988454701999999992847873687400019999999860987607923070199999997601017280764301999999961460369139810019999999411067283133430199999991339879696035001999999876621528386998019999998289809600991220199999976874670110744701999999694467362470617019999996052761407109950199999950130375158608001999999384214343127555,
   2000000000026256391323020000000000432345079920200000000006895530523002000000000106911263355020000000001615042711960200000000023802475589702000000000342440487665020000000004808688202770200000000065855730740802000000000878139520130020000000011368675491760200000000142245453052402000000001707097195002020000000019392015868770200000000203232129936902000000001850858982416,
   1999999999999978655811019999999999999660026720199999999999994744863801999999999999921428644019999999999998869826410199999999999984501273101999999999999800641230019999999999997673531860199999999999977391867301999999999999875489703020000000000001707485030200000000000082751852302000000000002119767958020000000000044793078940200000000000856549702002000000000015355577124,
   2000000000000000000503020000000000000000005360200000000000000000016601999999999999999998663019999999999999999944130199999999999999998404301999999999999999960833019999999999999999119110199999999999999981347301999999999999999622898019999999999999992661960199999999999999861878101999999999999997477258019999999999999955201900199999999999999225723301999999999999986969948,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000502000000000000000000011020000000000000000000220200000000000000000004302000000000000000000080020000000000000000001420200000000000000000023702000000000000000000367,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1661115695294594663089017254290455256401241090179893101106128806117801880663365239383507936019694448728017936556240206388408278947786830302162397263952486946955022632313523906650318340236449166553523953881102464174021027062763810025602007861107584227110265046027546673141968202732848815564092932643028053147041949155139790286590321728006771665402912801753573452285002,
   1852619543087534874538018012787593751006324210175039820106824893525601701069154130138312693016544204926171891647260161159643239543261405401573732631161246562461015419310771368603541500151723425963769661935301500599156886395352702014928716086083001189750149476166188211745623201506820487434229678663015294194592838043481970156273197285505143713801606718545140767127636,
   2202709271990749619494022143019287499490011110222235690904489961605502226411794707949099150022260584001946296562340222095612430157498206502210844636122427458761021955555514165144696580217502275930371861823202149291071326055252079021185228855583359903990208300258753505090444802043138447011883275362019994618145155346518380195262347356906344443201903387062530633423009,
   1931704930057609286154019389499032065301328000194833079855798980957901959842597231185988363019734282125742086510530198897527774977056326102006314072495646961564020252167297790047707650204539783939578816949802066516537319931950770020881801372745849597240210994932520269543650602131344898801906892580021518559939095942418720217094969821736095947802188081911567670223622,
   1991092723608380500913019850905717667662251760197863635366715917437601971838729637133927027019648286362377436604150195775817391987484897201950798779142832302149019441386651579434743760193797953582515722283701932532598451758039992019280139241667864367630192463922715939013932801922618156556271539911019221482161078896195100192340844650274535350801926553022354141295262,
   2011253361904032414939020127338804004684909010201411739017977936221802015346662691897061472020163602139723025178300201709361880084179753002017481098445726296488020174573637071291266520201695968420664562840202015930143974418216307020143180327374070127620201208231230496579251102009194088485956266622020056390114550887995840200141952179596196621301996556855931526442546,
   1997941468308906343225019979509632821373223100199803493635689840398201998207045658971936018019984805937370109786120199886796667039206088901999380006902974646423020000253330112347781830200080962377285565273902001734887952377126138020027987449818682927990200399374499505543775502005306759278755278780020067184739473255759890200820302034988840144102009727775235048434970,
   1999982776583698821711019999278328071804016760199985832306228206183301999773023787496127431019996710825644469685280199955215269103024918901999416537046151385107019992653366494895874980199910059813239799106301998925453195093726986019987442420952324386020199856261236368677343801998387583347350861585019982275669078968119350199809233472706842255001997992923242407393891,
   2000021215288828494630020000273092182438419720200003430643792779191002000042140203998035817020000506683172082170480200005965498415254712502000068752187184791410020000774814932626775910200008521747127361883202000091174121701233312020000943959365312766490200009375538351986608202000087958728049516663020000755621475131739980200005500003728180802502000024627234880153085,
   1999999266467570413348019999991376348155767080199999901641923781652501999998918332445727487019999988649967968877020199999888533398249644601999999016713285367109019999993059544719233370199999981005015976706702000000596441500068835020000017426511523368520200000333505139800606402000005466525969253914020000082327753572814480200001172702094287698502000016032887339671189,
   2000000001256251517151019999999998916947608470199999999738538169666201999999993202480732612019999999866414425925640199999997680794753959001999999962594900794369019999999426742720699030199999991550851278826801999999879391425465566019999998325305870681780199999977318556370327101999999699877949919422019999996116903995401950199999950867188925646501999999392365007064441,
   2000000000025365780544020000000000418642899920200000000006690332743702000000000103916914525020000000001572454305050200000000023212395369102000000000334487198008020000000004704677119530200000000064541583595202000000000862212376379020000000011185799871790200000000140303109509902000000001689026232563020000000019268682303320200000000203284109647302000000001875139328362,
   1999999999999979328956019999999999999670116720199999999999994890189301999999999999923421081019999999999998895389090199999999999984797521101999999999999803466357019999999999997687617480199999999999977132228701999999999999864086311020000000000001421454560200000000000076770565502000000000002006231195020000000000042770574570200000000000822180086302000000000014793266658,
   2000000000000000000495020000000000000000005420200000000000000000021501999999999999999998824019999999999999999948360199999999999999998503401999999999999999962992019999999999999999163700199999999999999982229701999999999999999639733019999999999999992972950199999999999999867453301999999999999997574398019999999999999956847810199999999999999252838501999999999999987403856,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000502000000000000000000011020000000000000000000210200000000000000000004102000000000000000000077020000000000000000001370200000000000000000023002000000000000000000357,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000]]

theorem exactFThree : check gridFThree 861401955 3 (-48437670) = true := by
  decide +kernel
#print axioms exactFThree

def gridDThree : List (List ℕ) :=
  [[
   1856261188530864829210018967619488638147199760193992580568965788518701984924871032635399283020308798203899829816390207687894822512936096202121998217533230316525021653218231682624551270220596277084989452375702243082968937897501471022759123384010596490630230376646778066428478302326062373856730768327023423319743189101797840235223293484563046606902355556618131471516524,
   1864632581698858890015018323278810760302603490180203593949668264312201774459648686383439492017502662192054920929840173007062326167448295701714419813868971050248017037781388364708641950169851434724553189826301698890554047624215363017050534858469425183540171702827879737300443901734715039105981021912017578883094156660695440178619951207531573967101819182364903167230572,
   2174978402555284016606021799058897719414319970218147187607424448252702179442010832105429107021736516609870693864810216401353593871349106602150523725642464553930021332659213313491822820211241362830159888459602088230227131400007000020610667924113141034510203135763522447583287801999613595722343740353019664131735634660170570193239164499854673902401898228374239081697548,
   1944286469842739109462019530918645141611641080196373970131651121374601976141610379998627418019901588486291777762000200560205139820356237102022232332611350122482020397637918401382008320205786744922774237422602076176589209054718223020942934522457131167270211179717163835236977902128252811141595904598021432213198906076650260215627018534203420909002166984533776811403086,
   1985581063112763489019019793893854291646595900197290108313010410237701966247050008896557933019595773634585096373660195305906709782838220501946873236723325315139019412113533753659528540193627103120401182709501932251172053327568982019293466424693932901400192774259135166251876101927608546875516676063019290924487992441966580193231478606191638644201937363018987063687099,
   2012616318366602218938020139748764281806983220201517750201101757183402016163582283641151272020168699104432896934050201723231944572772599602017187563686157945059020166754154418289415890201564093153516969265002014036834710737649095020118259440842584647410200898358017125604602702005499862882496699923020013818159047482198730199665518844583791938101991365905729124262520,
   1997954635226245225918019980388869952827929310199821108235592159068501998484417850295428040019988711461875584987570199938194685273228875202000025244853626110517020008064955028175848060200172745725091404503102002785478398759874291020039728268188789262630200527609440603359779202006675709654520226698020081455923415076354920200965298362133757329102011158482778846351359,
   1999927848523606441389019998583588289550139720199977309005941661812701999671193386375644619019995523264283975502420199941679709247820217201999265712023588729449019991011238431931643470199892617021045160278601998745196704806945958019985638546763859243960199838916461472172714701998229535319821484907019980947292913992760030199799576534269764435301997944750542723725695,
   2000027308821280906095020000343058350735368560200004213931140842345202000050667027318928201020000596531640946517570200006874968033432574002000077478126262487034020000852130698269994680200009116853961294796202000094389103846098842020000937473811296214450200008794989770403129702000075553247609646136020000549924558690011710200002462327164815660401999982779811871182054,
   1999999137635203396689019999990164198021659830199999891833323457078901999998864997845072943019999988853352812893980199999901671472570499201999999305955745486025019999998100505948804540200000059643980038156802000001742644995198132020000033350368370203320200000546649657284274702000008232721004622724020000117269261943250040200001603272930691850102000021215034499426103,
   1999999999891694761409019999999973853817151950199999999320248079817201999999986641442767033019999999768079479478400199999996259490167772401999999942674273877883019999999155085163310840199999987939143215960001999999832530599318044019999997731855854750540199999969987798756542201999999611690462926465019999995086719932033000199999939236517300745401999999266467827982036,
   2000000000041864289991020000000000669033274360200000000010391691452102000000000157245430496020000000002321239536720200000000033448719796902000000000470467711873020000000006454158357930200000000086221237607402000000001118579986616020000000014030310940980200000000168902623086402000000001926868227613020000000020328410924710200000000187513932323802000000001256251512411,
   1999999999999967011672019999999999999489018930199999999999992342108101999999999999889538909019999999999998479752110199999999999980346635701999999999999768761748019999999999997713222870199999999999986408631102000000000000142145456020000000000007677056550200000000000200623119502000000000004277057457020000000000082218008630200000000001479326665802000000000025365780544,
   2000000000000000000542020000000000000000002150199999999999999999882401999999999999999994836019999999999999999850340199999999999999996299201999999999999999916370019999999999999998222970199999999999999963973301999999999999999297295019999999999999986745330199999999999999757439801999999999999995684781019999999999999925283850199999999999998740385601999999999999979328956,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000102000000000000000000002020000000000000000000050200000000000000000001102000000000000000000021020000000000000000000410200000000000000000007702000000000000000000137020000000000000000002300200000000000000000035702000000000000000000495,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1853674864820990315398018939702460277504042750193698164629765214973101981885251349409825850020278045865935611656640207382948994662446524102119036109799268597010021625074494602072093870220335396078077471181402240733683960844412632022738714379981507570180230207658675878978569802324758938741793491162023414423834584860490330235177592279126473277002355541820281712567057,
   1866840164736111447452018344268285892512119070180397853697013015036101776199960660879494956017517612102290490551280173128124225686775982301715312013559626179622017043238028560883069850169869209929214931222501698686425921917183580017044614243582428933060171605047527166675049601733362069488184792384017561790776169658060360178416099415344042533501816849156747840580387,
   2174537298699204732508021796790099347638731830218147710986988792503202179692905167779886714021741568616007056883800216477632568696221368702151541676148369395471021345306722008597472120211391080522374469582302089939506854914688899020629621189223801673860203340758753048465905302001781903579866126220019686593733871455411410193467186416770824119801900496228197643862930,
   1943766191361306547649019524468242223276788650196297402956802670316401975262755498052099332019891776393398017519770200453267228022129071702021092207434216375401020385733720271925376870205664990726714003103602074957419569430861145020930999851618907975290211065800793163870412002127197188943457040718021422784266609469861070215546843082899104607202166350801473703422662,
   1985980473707655219477019798127244765137202450197334034724821784431901966692895717924836686019600192293749783764800195348534418563798691701947271485842712793367019415685678085118078420193657394022400053582601932486579992541484188019295017961880080891280192780556756227713468901927568649501490299516019289406054853233555350193204393216543947055601936968456899649867524,
   2012521617996738899150020138885065613252717350201510337627275518067602016105838796248269286020168328123257913351700201722013788262285593002017204445372361577636020167252369714270424920201572714405115742828402014162302843109539995020119927838445499308300200919300101269163000402005752019547113699687020016756759353150407610199698842131760864975701991734799435616804610,
   1997951813152995688883019980306835008500081240199819659833595540300101998462796285933114463019988416119020632441340199934385025819777715501999978108644989134366020007500629756065432310200166174065194365427202002710805478457368194020038898835536853527900200518596171291107313702006579891839916672314020080460350258183821510200955207896668312946902011059060030054503615,
   1999931948353343782508019998634705806571904690199977928496547112160701999678513826449429754019995607766240142242150199942633331664838926701999276232671175642687019991124597865020461780199893807593826994918201998757342807242751714019985758222875131290950199840044245531556827101998239519988567354119019981027294305101052300199800101024918494759901997946403706910444829,
   2000026874100045312778020000338122412544353570200004159344844030060002000050081083563947831020000590461461705635150200006814865275719018002000076919387909449482020000847431817569757630200009084510359731125102000094281177651531041020000939354063962296820200008852501050445101502000076615841825809634020000566498767109747080200002698653216805929201999985959250179496077,
   1999999146127844359162019999990239829062874230199999892375566069207701999998866624145474408019999988809867219272320199999900361594127453001999999280674950014162019999997684633232578340200000053372821313600902000001653346685292606020000032131586434879140200000530570990727320502000008026655380801920020000114695767494170850200001571899184263032802000020841377697888312,
   2000000000013125201666019999999975978835800330199999999354658970322201999999987169659325715019999999775863403928480199999996370414494157701999999944209681180807019999999175784828461600199999988211356331005701999999836024648300622019999997775621896642230199999970522209035588901999999618038260177685019999995159802804438170199999940047212368824001999999275044539737044,
   2000000000040531725782020000000000649042310590200000000010099473788502000000000153082094960020000000002263452098070200000000032668357260502000000000460240654883020000000006324621928050200000000084646441231402000000001100422679156020000000013836229243080200000000167075363959102000000001913966341980020000000020322130475750200000000189740185211302000000001317023437261,
   1999999999999967994955019999999999999503222150199999999999992537558401999999999999892059638019999999999998509217770199999999999980632983101999999999999770326825019999999999997691116640199999999999985348225202000000000000115049493020000000000007105612190200000000000189720149502000000000004082132988020000000000078896245710200000000001424853616202000000000024501252929,
   2000000000000000000546020000000000000000002590199999999999999999897401999999999999999995234019999999999999999859730199999999999999996504601999999999999999920626019999999999999998307380199999999999999965587601999999999999999327175019999999999999987282050199999999999999766808901999999999999995843824019999999999999927908950199999999999998782476901999999999999979983349,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000102000000000000000000002020000000000000000000050200000000000000000001002000000000000000000020020000000000000000000400200000000000000000007402000000000000000000132020000000000000000002220200000000000000000034802000000000000000000487,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1851103993620471511624018911906403499559424320193404591619447903094301978850158494581004465020247298270633794557230207077639232744798285602116066279565609766719021596813922546533448130220072971807118814500902238365514521848456833022718085777571572724750230036211778057918736702323428795542709512728023405245215073283411710235128967005573398964602355497428122283549308,
   1869053271289192831830018365345161351073686160180593301260383619412401777955135204458099233017532738206032470282360173251193917606297692701716226386154602980176017048933127578260162350169889489840198898234901698508034518367216605017038952492956061220090171509815173764486284701732033614015146690136017544928446770247064820178214343358999823789101814534374375035751088,
   2174082643957391879972021794372473807131798690218146639674665040337602179927096238896564997021746449448768365725550216552195372359326212202152542809664791082418021357793504056064150810211539305436840021996602091635395242285697465020648459629471834749390203544830942453775204202003943537473441803971019709017121953966343290193695123578205636841601902766385623965543528,
   1943254298332177919820019518100089412822610180196221620541230540195101974391146725302219799019882028490850969654130200346866398917079433702019956194455040269069020373856124340321754160205543340355907854133502073737525616790912019020919039255772469528730210951431784546695641402126135084877628942530021413271217305086081640215465640977870573146002165705072990037768890,
   1986378038899288759058019802347019333055486810197377882610443424855301967138618562627141513019604617112524687737570195391303964945124184901947672003405942574929019419289295754036408950193688088287752338360101932726891700284074704019296626824279337760920192787503741611527196401927535912672311541035019287964692206384064050193178118645753115346401936582235834476480483,
   2012426494325073629971020138014625582438975860201502830750908363552702016046871322861457278020167942043816297276850201720616407764233563202017219265102593646801020167727495830920412400201581083402192641661502014285078962362103071020121568170207817841410200939956588485203536202006001345498324523191020019668133750326810750199731912918810424740101992101459791478769462,
   1997949317517517541670019980228669942608221430199818256034878871125301998441675805855190197019988126269743765515150199930634149584241527901999931585764184394074020006942530519986891410200159663652360295323102002636712479342744075020038074625578428146480200509626631925884294302006484397442962289803020079466575107893929670200945118084820501555102010959442029061169694,
   1999935983797265558015019998685123864146002370199978540597525402123101999685758625882533624019995691522793934170100199943579960703207045201999286692155682552379019991237481261600931010199894995296597401251801998769484904289315202019985878166759590179530199841178404712595358001998249611440372723456019981108850323705709050199800646422331675997601997948323405065124776,
   2000026443423986440244020000333224217240039320200004105075917964554602000049497302647387344020000584397868326301150200006754620459877754702000076356500056721202020000842657035622523970200009050988320098918502000094156505252032109020000941009786278949160200008907128622731267302000077642659252722142020000582642084701961140200002929926983833371101999989080934042491845,
   1999999154648785482420019999990316412004067750199999892936695961596201999998868565103115415019999988771158720640450199999899119975280982801999999256326846553454019999997281055039010390200000047258817244516202000001566002252415846020000030936469557738330200000514771678015041302000007823801782702860020000112158182695472340200001540914487821541202000020471782328724468,
   2000000000129666754658019999999978031749677710199999999388043320233401999999987683703885371019999999783457090885710199999996478852401183401999999945713435256232019999999196092254508950199999988478846514874201999999839463617563531019999997818769222457540199999971049988197474001999999624319420437958019999995232280192646910199999940853392577016201999999283604338107103,
   2000000000039235936173020000000000629568773840200000000009814331810902000000000149012593990020000000002206866880260200000000031902780989302000000000450186251307020000000006196959984060200000000083089722274902000000001082400609068020000000013642403992630200000000165229794151802000000001900526223132020000000020304838709070200000000191771541579402000000001374620097302,
   1999999999999968953009019999999999999517100550199999999999992729233401999999999999894544274019999999999998538502870199999999999980922644801999999999999772037723019999999999997672667680199999999999984364225102000000000000089401394020000000000006559895870200000000000179252960402000000000003894308666020000000000075686364320200000000001372091238002000000000023662153128,
   2000000000000000000548020000000000000000002990199999999999999999911401999999999999999995609019999999999999999868630199999999999999996700001999999999999999924685019999999999999998388120199999999999999967135201999999999999999355881019999999999999987798680199999999999999775844301999999999999995997488019999999999999930450050199999999999998823302101999999999999980619417,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000102000000000000000000002020000000000000000000040200000000000000000001002000000000000000000019020000000000000000000380200000000000000000007102000000000000000000127020000000000000000002150200000000000000000033902000000000000000000478,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1848548785750210890047018884233660612312196040193111886810446587210701975819858265608874210020216558148723926416630206771992967898982939102113088996250936695644021568439100014548598530219809028433003688447602235978679865676911241022697239495215447100550229862322086261670642802322072068745911432471023395784745336697597460235077422228885950455302355423445822587142699,
   1871271685979247302018018386507308832052289650180789916114175592511701779724979634306914749017548038750632139256360173376256073637268137901717162804514022022297017054865711879898322050169912268002884475783701698355350407482689185017033549678697351967320171417135272909727032801730729754351853547275017528297283130857863860178014698219885170792401812238200895966237020,
   2173614535559269370564021791806830460789932010218143979849023649049002180144624165818345541021751159271811587027770216625041107039266194602153527090844559406193021370118938199846995940211686028707430662087302093317778012080825154020667181861753443155870203747964081923523589202006098318417958648319019731399955608124161250193922955393504502655801905038633519143823001,
   1942750794006748778182019511814360090817104600196146626093172358502301973526831193378440935019872345399653862135360200241010310445687476002018824383820550972915020362006154391690939460205421805096503816829802072517028556507819942020907054005472097113940210836623148431138400602125066629048349887231021403675319747837462540215383424250785008982602165047458736475495510,
   1986773729822139773370019806552826137867200790197421647851086686866701967584171881572012408019609047576987040271800195434209832007270290201948074731622229107952019422923796033958450190193719180031002000947501932972050169097005825019298292477492768470480192795095280937300568501927510295388671597052019286600078268663031810193152652719139695432901936204345926140283856,
   2012330963308884827178020137137617620060013160201495231409429899703702015986698831777822195020167541056577135720850201719041657055604249202017232040264563300969020168179688229175624940201589201443548903162202014405172775655439320020123180493332403636010200960327585681686388702006247836557494738470020022552182954145246750199764729599728910907001992465864368532807396,
   1997947144284345942585019980154334600002248910199816896455311363474301998421052918613966222019987841884566662523620199926941836875648155101999885674980277891143020006390656828318558520200153214620695322375402002563202324811712996020037255685031823374720200500701477538462875602006389234976339789372020078474702995056888910200935030172259764403902010859643076828634283,
   1999939955269723621329019998734845731123273360199979145329035183189201999692927819699099825019995774532194584471080199944519553415154257301999297089750034287283019991349877975989756300199896179985739465544401998781621162571882346019985998355968988041060199842318673388814194501998259806624602206248019981191926886758785470199801212355763749733901997950505712553272669,
   2000026016801319528832020000328364039330943780200004051129551704190902000048915766389267770020000578342033720009810200006694249391100771202000075789666179171723020000837808877316826470200009016318194269514402000094015441085958173020000942445003677682690200008958916942036964502000078634176505690221020000598359455701291940200003156197793069838501999992145331693319017,
   1999999163194392753220019999990393894498778870199999893515994593139701999998870811228014913019999988737106056406350199999897945112352318001999999232893313508722019999996889559098290860200000041299554040538302000001480585125959761020000029764736059961080200000499248869361624402000007624133152763488020000109656274722943040200001510317185078584602000020106242122767735,
   2000000000241451196513019999999980014320850210199999999420424023092201999999988183865459093019999999790864081256340199999996584845877872801999999947186015705106019999999216012673691190199999988741667458356401999999842848009444225019999997861301794722310199999971571155262985301999999630533794402681019999995304145494429910199999941654919563728701999999292144861536204,
   2000000000037976058125020000000000610601458240200000000009536125819802000000000145035272179020000000002151465583840200000000031151809663702000000000440303060383020000000006071167794710200000000081551223174002000000001064518478170020000000013448934618770200000000163367701343502000000001886577249450020000000020276990125210200000000193614718990302000000001429137128735,
   1999999999999969886320019999999999999530658720199999999999992917153901999999999999896992333019999999999998567587430199999999999981215127601999999999999773884217019999999999997657683410199999999999983453228602000000000000065143873020000000000006038980370200000000000169207049102000000000003713364616020000000000072585128330200000000001320993271202000000000022847839246,
   2000000000000000000549020000000000000000003350199999999999999999924401999999999999999995962019999999999999999877050199999999999999996885701999999999999999928557019999999999999998465340199999999999999968618601999999999999999383455019999999999999988295910199999999999999784556801999999999999996145935019999999999999932909520199999999999998862893801999999999999981237580,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000002020000000000000000000040200000000000000000000902000000000000000000019020000000000000000000360200000000000000000006802000000000000000000123020000000000000000002080200000000000000000032902000000000000000000470,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1846009450310162697019018856686559784165778520192820075368274697092001972794615765325327984020185828227944581503270206466037642057653380202110104529790557273726021539952620674539156210219543590246539966080902233573400890827976450022676177471066101373050229686005826702053274602320688885305812247037023386043312393263561600235022962787863804143502355319880331147616110,
   1873495193434526482989018407752596773153128070180987677666639081544901781509300276286911549017563511970371175003890173503295205489743440301718121139635481655599017061034787057489030630169937537735919212056201698228341762231777208017028405848178794785840171327012028778632926101729450569711638780548017511898438901794486550177817178959875901076901809960817438613512992,
   2173133071712122048877021789093990455540115470218139737824554146267602180345530583391148539021755698265183566672690216696169047717686005002154494486118213614371021382282421034276713550211831241642826398805302094986542548809512551020685786518355234858780203950142299610489968902008246068586693916254019753740299673739205410194150661335311688431801907312759213530277393,
   1942255680728589404289019505611218005260719800196072422721212033488801972669855028720979327019862727730936925989130200135706526387335113802017696864809880565638020350184826555943795890205300396171002912497102071296049111585182577020895045368212391696380210721387884184493181602123991951658731914150021393997845874309079120215300204987476453553402164378069887256471295,
   1987167518038346566941019810744317459423591150197465326366568801667401968029509357492735118019613483176094190027320195477246524631088605301948479612835805260755019426588588602559118110193750663360295076164001933221998215647693084019300014384195688430210192803326522721838466601927491756123366918839019285311884860477152650193127993187763144744501935834776476057163634,
   2012235040802519004244020136254214333969606910201487541434665398587102015925340266898384873020167125352132081513090201717291395442325299702017242788343830811358020168609103818681640960201597069847293126004102014522594231153385737020124764867892707804320200980413232719637025402006491488912644905330020025408811646407495300199797290610298878054901992827991167258669699,
   1997945289421603546592019980083788766752706300199815580709076553588101998400924103588508890019987562933585311992310199923307862332900795201999840374991190801881020005845007335463680740200146827094416614234002002490277827262484423020036442059404737412690200491821350319054058002006294412820366851257020077484837627419464780200924945391887745541902010759677356319535833,
   1999943863189656317643019998783874746002102820199979742712195551480701999700021455364096392019995856792845183651520199945452068685631771201999307424748285932873019991461777598891538500199897361520204184528101998793749775780418522019986118768331104087400199843464788643881254201998270102515999852686019981276490133967576720199801798456235084401601997952946716182390257,
   2000025594239152124889020000323542138925338130200003997510754502940002000048336554441014072020000572295105458782410200006633767587420204002000075219086597331002020000832889834035208660200008980529991600582202000093858336251546520020000943663711024061380200009007910209499451402000079590868455690662020000613655817833000700200003377515048165962001999995152913877431386,
   1999999171761126875744019999990472225374955400199999894112757536572601999998873353194555069019999988707589817231120199999896835521746664901999999210356437587939019999996509935177691260200000035492636182099802000001397068875857809020000028616104985017290200000483999712265712802000007427622271293076020000107189807388725850200001480105564526737502000019744750000850752,
   2000000000348607640320019999999981928279140380199999999451823596360501999999988670428864204019999999798087871742410199999996688436484438101999999948627898518420019999999235551296720660199999988999872888323301999999846178330524934019999997903223674359510199999972085731002136801999999636681260293954019999995375392509619780199999942451660535696701999999300663822408152,
   2000000000036751244587020000000000592129338280200000000009264717956102000000000141148489658020000000002097229980750200000000030415260963502000000000430589601117020000000005947239737130200000000080031069987402000000001046780715907020000000013255916307420200000000161490810263402000000001872147902019020000000020239026873330200000000195276270374002000000001480668040646,
   1999999999999970795374019999999999999543901300199999999999993101343601999999999999899403399019999999999998596452860199999999999981509963501999999999999775856531019999999999997645978790199999999999982611954602000000000000042221528020000000000005541966750200000000000159568324502000000000003539086776020000000000069589381080200000000001271514503602000000000022057682656,
   2000000000000000000549020000000000000000003670199999999999999999936401999999999999999996294019999999999999999885010199999999999999997062201999999999999999932249019999999999999998539170199999999999999970040401999999999999999409938019999999999999988774410199999999999999792956901999999999999996289326019999999999999935289690199999999999998901284101999999999999981838254,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000002020000000000000000000040200000000000000000000902000000000000000000018020000000000000000000350200000000000000000006602000000000000000000118020000000000000000002010200000000000000000032002000000000000000000461,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1843486194660386563774018829267414826689359070192529182349125878446801969774695376209355999020155111232775021624130206159800705217394961102107113150609307250690021511357087102479585410219276681665981061638002231149900126934561568022654901662795742330250229507279448472119372502319279374631689546019023376021829505173359870234965593794622845884202355186741374890589731,
   1875723578312289118540018429078890577434941310181186565262107848286301783307902486574553638017579156086665957751560173632295666739771287801719101260670457142925017067439337967949428140169965292132270117116201698126974365075649530017023521024071378145750171239449396286107987101728196136851646365612017495733044126764036890177621800320115628083901807702403131978215917,
   2172638351587170209824021786234786594136411030218133920050533049043902180529858631493339796021760066625248580215990216765578641704264365902155444963691980294050021394283367012800503010211974935726899792928402096641577909801010777020704272247052506562400204151349861823796434802010386611326534468372019776036228279553110810194378220941512351468301909588550387633448804,
   1941768959937858117242019499490817301952005780195999013434427462553501971820263352349725724019853176085936921793260200030962515967762377502016573725828749463468020338393149231174276650205179124737318310075202070074707511655342615020883014608304403575520210605738978742605025102122911182996426099216021384240070654631758110215215995326454171973002163697018365575130867,
   1987559375538167580210019814921149728450826810197508914115541335077101968474585020525730667019617923401725417686960195520408570006147114701948886589531833787558019430283083607986963650193782532378101718341301933476678488370356623019301792004216363896830192812192575167715394301927480252828970799047019284099777478042234460193104137729073718489301935473515958042624672,
   2012138742556213862444020135364587493667004680201479762652643721747702015862814545456916512020166695121169474183780201715367487273671974202017251526920747335432020169015900925927498630201604689950519070030302014637353514868118198020126321356802987466500201000213702144672158302006732299116177557202020028237928458135215660199829594427978388412601993187818616426106454,
   1997943748901574910601019980016992176946740420199814308408749893675601998381285811842624839019987289386479214690690199919731995020474813401999795684424662385150020005305579851181825260200140501187938732494702002417941688846794457020035633793000194285210200482986879656462374102006199939223141877841020076497081388222259070200914864963792168481502010659558931687015975,
   1999947707980440392701019998832214315255718050199980332769067753958001999707039592589744768019995938303300703686650199946377467212971940701999317696465443294617019991573169955852064990199898539761498688865401998805868964601459075019986239381949688419480199844616490278553943701998280496114845299323019981362506430321963720199802404356567658904301997955642514667307259,
   2000025175743505081193020000318758761961997380200003944224358253104302000047759744310218281020000566258206012861840200006573190281821059002000074644958493919065020000827902363751260320200008943653378979464402000093685538495503350020000944669872359164590200009054152368340568202000080513208167479445020000628536101485535430200003593928218784075301999998104153725778755,
   1999999180345541817576019999990551354619371150199999894726294320078801999998876181839984465019999988682492432439140199999895789739870239401999999188698513634613019999996141975089225170200000029835686620846602000001315427216154047020000027490296153343300200000469021352279038602000007234241766657332020000104758541270245620200001450277861010157002000019387298092272711,
   2000000000451262573074019999999983775322500480199999999482264184781801999999989143674746113019999999805131914898790199999996789665349932101999999950039556010575019999999254713311516470199999989253516547070601999999849455091324352019999997944539016357010199999972593737876077001999999642761723111765019999995446015430796940199999943243488156023801999999309159005746653,
   2000000000035560664327020000000000574141567790200000000008999972206702000000000137350622428020000000002044141922260200000000029692951717702000000000421044354808020000000005825169336580200000000078529372989502000000001029191487833020000000013063440118060200000000159600784244502000000001857265784603020000000020191378999270200000000196762586995702000000001529304249014,
   1999999999999971680650019999999999999556833010199999999999993281828801999999999999901777115019999999999998625081840199999999999981806709301999999999999777945327019999999999997637376090199999999999981837239802000000000000020580790020000000000005067983650200000000000150323097702000000000003371266777020000000000066696043790200000000001223610752702000000000021291067806,
   2000000000000000000548020000000000000000003960199999999999999999947601999999999999999996605019999999999999999892550199999999999999997229901999999999999999935769019999999999999998609760199999999999999971402901999999999999999435371019999999999999989234830199999999999999801054801999999999999996427814019999999999999937592820199999999999998938504501999999999999982421847,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000040200000000000000000000802000000000000000000017020000000000000000000330200000000000000000006302000000000000000000114020000000000000000001950200000000000000000031102000000000000000000452,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1840979224402302127994018801978524979084113380192239232697487038584201966760360734758324651020124409884167398738030205853309612710032306702104115129594418984816021482655110518788060500219008327234541772425202228708401712008238344022633414047394778364850229326159621851351284802317843668574318013500023365721236084141690070234905320634065540684102355024041458134814907,
   1877956625320650312250018450484052836878741070181386558183230549689701785120590673364815604017594969308272855403900173763241654709948434501720103034940866441102017074078328871975312100169995524060297060871101698051211615242402515017018895204380163153260171154451081053377144501726966530068558065532017479802205160980709720177428576819818492436601805463135090557363780,
   2172130475305584823960021783230063206095051320218126533109880600275802180697652945449571255021764264564614317239920216833269508144281185602156378493545563397562021406121208454753934000212117102619082519379802098282774831882781577020722637711205596012430204351571174274375323502012519771173033190033019798285825016875335670194605613817163069115601911865795092937066782,
   1941290632175799167397019493453302555831313350195926401142549141116301970978100279750877338019843691055977901635220199926785653479136900402015455054403777065149020326632123008257803280205058001887845711197502068853123482077816205020870962986752610260430210489689405265158544702121824453419332301058021374403271944560028690215130807457410495709402163004416828924162374,
   1987949274740381604277019819082983539428679230197552407095712321746101968919353251385358363019622367748723131950470195563690518133232201701949295604342266505825019434006691734764089360193814781181934826422701933736033475084731416019303624794614623928550192821688506952442969301927475742945526628121019282963415365933941680193081083947569772415001935120552023962128109,
   2012042084214946213644020134468908015032402070201471896883407662944102015799140555771253859020166250554448658523810201713271801658279723002017258273667406027954020169400239262437113320201612063108983385910702014749461047496952672020127850025788370172650201019729198916201780302006970264082573069007020031039445951734470090199861639571785820831401993545325572675651263,
   1997942518701273695637019979953904519416119000199813079165375739664201998362134466977929797019987021212520551492060199916213998523959617401999751601839213554470020004772371349952114620200134237005960581895602002346196502229814286020034830928922600607550200474198682178726927702006105822300707430833020075511535334999234110200904790095202947756802010559301747488795747,
   1999951490069744269731019998879867911671342540199980915522636985145401999713982303142469381019996019062266022465600199947295711489491452601999327904237282107879019991684045105691375100199899714573674181546101998817976976646249800019986360175204360169170199845773520817088518301998290984447103809632019981449942368554726470199803029691420034718701997958589219088217861,
   2000024761319333400034020000314014140439761780200003891275019921847902000047185411385418074020000560232432989547310200006512532424377303302000074067475930748716020000822848891131944120200008905717680936240102000093497392202462448020000945467420651469500200009097687099709439702000081401666839035349020000643005228897414410200003805486830279040302000000999526629460876,
   1999999188944283364698019999990631233362091290199999895355928268762001999998879288162911227019999988661698157214640199999894806323043757501999999167902044407993019999995785472696594930200000024326346970801702000001235634008457441020000026387030215650570200000454310933759333902000007043964125289451020000102362233837286060200001420832257276024902000019033877753087017,
   2000000000549539892492019999999985557117386660199999999511767563783501999999989603879603042019999999811999619205590199999996888573170136001999999951421456756120019999999273503881983080199999989502652172263201999999852678805996825019999997985252065525920199999973095199980049101999999648775113896909019999995516008834100150199999944030280433469401999999317628267926834,
   2000000000034403501757020000000000556627478980200000000008741754409202000000000133640062673020000000001992183346470200000000028984698048102000000000411665767495020000000005704949305130200000000077046227249602000000001011754703905020000000012871593098150200000000157699226748102000000001841957643295020000000020134464690160200000000198079901390202000000001575135110443,
   1999999999999972542628019999999999999569458620199999999999993458638001999999999999904113189019999999999998653458340199999999999982104945801999999999999780141682019999999999997631704660199999999999981126035102000000000000000169868020000000000004616186550200000000000141458072602000000000003209701813020000000000063902114080200000000001177238848002000000000020547392033,
   2000000000000000000546020000000000000000004220199999999999999999958001999999999999999996898019999999999999999899680199999999999999997389301999999999999999939125019999999999999998677230199999999999999972708401999999999999999459791019999999999999989677780199999999999999808860301999999999999996561552019999999999999939821110199999999999998974585701999999999999982988761,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000802000000000000000000016020000000000000000000320200000000000000000006102000000000000000000109020000000000000000001880200000000000000000030302000000000000000000443,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1838488743360146512558018774822174694376355520191950251243765165306101963751874705958099448020093726899279527689460205546591822475267078302101110738068359061139021453849310524465861390218738551617902362839802226249131369525890155022611716620968852272480229142663236588405615402316381901412351732345023355142497594200630050234842148963323071695302354831795861296085224,
   1880194119240377925637018471965943555787370980181587635653204064708301786947168318632513954017610949831494464778770173896117212363115284101721126327955800531467017080950703574536251680170028226164848119465001698001014536240595885017014528362482400574210171072020539401835252801725761821194584057523017464107004591850572900177237522755096496785201803243188399049070227,
   2171609543924445282917021780080676017785743010218117583718006488520402180848959646310561880021768292312056312674060216899241437508865673902157295047429747181224021417795395550168296960212257734154711843549602099910025737858886892020740881589854296822710204550790783302229784902014645373865300301252019820487183111787790070194832819636410692960801914144281772631871285,
   1940820697089324274627019487498808803294300090195854588656129604542601970143408920880797407019834273222453203621800199823183217912729950902014340937176917787383020314902740596660209330204937038648545034632802067631416233138964687020858891761132753950810210373252121797708539602120731893341354898147021364488730337771791880215044653619728319013202162300378654407941884,
   1988337188492631018077019823229483662860505150197595801344062083790101969363768784475094539019626815714933444433380195607086942321000627801949706600051650725624019437758824269237346040193847403865065172650001934000005510591587491019305512209760374457240192831809348018130700501927478183408261752437019281902451590006455990193058829375460368825801934775871509450251445,
   2011945081317304698635020133567345945312136460201463945940826718112202015734337155017238044020165791842774502943440201711006212181789543002017263046344604842553020169762279893021996800201619190696783319696002014858927481251835383020129350943354769627700201038959960134359988302007205381086054931384020033813280602777784060199893424602180141057001993900491320047679908,
   1997941594803002650227019979894485444396926140199811892588543728878101998343466465981914713019986758380583315944860199912753631045432031601999708125725110956868020004245377980366528150200128034643552935183202002275044751358739879020034033509083919227950200465457361795229289302006012070037231172727020074528299198577902780200894721980450522767802010458919627925093007,
   1999955209889382703435019998926839072701357900199981490996794276564401999720849670650396768019996099068593948894610199948206765782042347001999338047420166043080019991794393338917133930199900885823313596868601998830072086375235002019986481126750460537250199846935625513116552201998301564564570250524019981538764771535169810199803674097321618555401997961782953341424358,
   2000024350970546917005020000309308492645877760200003838667223981094402000046613628960884969020000554218859373097110200006451808684410466402000073486829865991451020000817731807645105070200008866751879825364102000093294238385303184020000946060257559042060200009138557818644222002000082256713742330244020000657068113358378900200004012240453526842502000003839510115846836,
   1999999197554087685710019999990711813860989490199999896000996346024701999998882663321786766019999988645093059593180199999893883847412489101999999147949740312299019999995440223921437850200000018962277690421502000001157663265282941020000025306028704880660200000439865600607646802000006856761701528087020000100000639577221000200001391766885507202202000018684479584208581,
   2000000000643560943678019999999987275299133720199999999540355142918601999999990051315811610019999999818694349155150199999996985200205674201999999952774065529789019999999291928146834020199999989747333477466201999999855849992038934019999998025367152348340199999973590142987393801999999654721389005567019999995585367670161360199999944811920612986701999999326069535398318,
   2000000000033278956765020000000000539576581220200000000008489932253902000000000130015219045020000000001941336285510200000000028290315508202000000000402452252326020000000005586571579170200000000075581713194902000000000994474026584020000000012680458395260200000000155787682862202000000001826249385864020000000020068690515900200000000199234290266002000000001618247955650,
   1999999999999973381783019999999999999581782930199999999999993631802101999999999999906411381019999999999998681567510199999999999982404276101999999999999782437083019999999999997628800650199999999999980475402101999999999999980938701020000000000004185757100200000000000132960336302000000000003054194521020000000000061204664400200000000001132356613202000000000019826065375,
   2000000000000000000543020000000000000000004440199999999999999999967601999999999999999997172019999999999999999906410199999999999999997540601999999999999999942323019999999999999998741720199999999999999973959001999999999999999483235019999999999999990103890199999999999999816383201999999999999996690686019999999999999941976740199999999999999009558101999999999999983539394,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000702000000000000000000015020000000000000000000310200000000000000000005802000000000000000000105020000000000000000001820200000000000000000029402000000000000000000433,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1836014953562636483155018747800633427359306190191662262701928165348101960749499357854707555020063064991208257655460205239674792334941606002098100247761637741443021424942314836514285520218467379601701166201902223772316385361598509022589811398533963963210228956807400161598508802314894209838457816027023344286605451808915120234776084711169311144502354610022639303424432,
   1882435844946633813043018493522420373991388540181789776838008615543201788787437999949435162017627095840386784596660174030906230208956151501722171003428416187493017088055385567294316510170063390868376716866601697976341783611222700017010420447168179464390170992160978373059301201724582079593717071878017448648501162242767830177048652197811545056901801042736097286185874,
   2171075659422641478462021776787492021696854890218107078721644718067102180983826331000337486021772150112440838276500216963494391068032908002158194598863812848034021429305396362618169090212396822345357024902402101523224742788143781020759002577810329956910204748993377085393323002016763246360728266361019842638405595901488680195059818144399338416401916423799282258905357,
   1940359153435676863547019481627461575466916770195783578686723634590801969316231380286593863019824923156808675888580199720162392604190870302013231459900022648203020303205986751461297130204816245978033465441602066409704449353805239020846802185470549862550210256440069940585266602119633633218206025693021354497729018406221190214957546100988424357902161585017924027522312,
   1988723090071708358686019827360319056936652360197639092937052743645401969807786710935058130019631266801246121818800195650592439676750769101950119519602882480843019441538893164574912580193880394517232962757601934268536784244221549019307453701412005095300192842550090361538518801927487530655320868395019280916533110668191900193037371473333078420501934439460439697642953,
   2011847749294387260423020132660070448353741910201455911632412290103802015668423167025417621020165319176972119706320201708572596626153567102017265862798821362558020170102185204099254060201626074106034437100602014965763696682010273020130824180758657871740201057906254764717281802007437647758224952685020036559352781408717440199924948120936678733401994253295569460134829,
   1997940973194906360775019979838694570120574500199810748286464541647901998325278180070924375019986500859152410456200199909350645498647762201999665254505331402243020003724595074551517590200121894186246514677502002204488812239864274020033241574209957738000200456763509740248691302005918690285204130546020073547471382278587460200884661800926401063202010358426276100292450,
   1999958867875172819532019998973131398826620420199982059216318481017801999727641790411432715019996178321283249013470199949110596112515097701999348125390863554385019991904205176118845810199902053379518985643501998842152595018950749019986602215518861291630199848102552354993769301998312233545007050309019981628940694596414470199804337212706217763501997965219854582793183,
   2000023944700030823625020000304642023383088000200003786405284830359902000046044468261416445020000548218533765627760200006391033452669900202000072903208171796827020000812553471672054800200008826784616074737802000093076414676316236020000946452253201924730200009176807670151889802000083078816165417972020000670729658424762070200004214238694900799802000006624583726162933,
   1999999206171779905484019999990793049486320360199999896660848994904201999998886298633380759019999988632565007256230199999893020908852971701999999128824519076143019999995106026748885350200000013741158255689002000001081489153280810020000024247014086820860200000425682496990191102000006672606727283224020000097673510118405560200001363079828836087502000018339093449339867,
   2000000000733444555647019999999988931472330380199999999568047969342001999999990486251653226019999999825219425353450199999997079586280353001999999954097843249761019999999309991218459660199999989987614133257001999999858969170003370019999998064888688913560199999974078594094585101999999660600529395467019999995654087255164810199999945588297067512701999999334480803419932,
   2000000000032186244531020000000000522978559960200000000008244375286102000000000126474516929020000000001891582872350200000000027609619215902000000000393402191849020000000005470027355930200000000074135897161002000000000977352878757020000000012490115366890200000000153867640772402000000001810166100795020000000019994451667320200000000200231677376302000000001658728122672,
   1999999999999974198585019999999999999593810790199999999999993801353801999999999999908671509019999999999998709395630199999999999982704325601999999999999784823402019999999999997628506840199999999999979882509501999999999999962838910020000000000003775902410200000000000124817349802000000000002904552860020000000000058600840530200000000001088922848902000000000019126510380,
   2000000000000000000539020000000000000000004640199999999999999999976501999999999999999997430019999999999999999912780199999999999999997684201999999999999999945370019999999999999998803340199999999999999975156901999999999999999505739019999999999999990513740199999999999999823632601999999999999996815360019999999999999944061790199999999999999043451101999999999999984074136,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000702000000000000000000015020000000000000000000290200000000000000000005602000000000000000000101020000000000000000001760200000000000000000028502000000000000000000424,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1833558055224837081661018720916155424304953830191375291667159966909101957753495936230222082020032426868723470811540204932585977269222946202095083930785593209956021395936759022658121680218194836089015981245002221278185584566326088022567700413809705901320228768609436017325873102313380732945202920419023333154576923286957360234707134077406688985202354358742619727729071,
   1884681587430657583595018515151338789836828460181992960848644431784901790641201412354740362017643405506967295657830174167592448223272683601723236923292989051476017095391278172927726550170101010372080406150101697977149652916920648017006571382683599488050170914875355774947564901723427372158250126958017433427729696352480630176861978994452284040301798861949165400270142,
   2170528924686722029927021773351389344892212000218095025097677796973702181102302062332459702021775838226646267615960217026028500346618097102159077123132769705225021440650696830114157400212534359379125663491102103122267660061844709020776999385747866238110204946163786830496135802018873216849549036710019864737605475649353460195286589159165322314601918704136910262160127,
   1939905999087178041681019475839376932433460530195713373847079160780801968496608757342896314019815641420527126914870199617730264891410230002012126707429526539438020291542838201596888740204695634766689932532102065188106278870840218020834695510121276490970210139266173524806147402118529803533257810165021344431553613856324310214869497235476811615202160858449409938982598,
   1989106953183786541433019831475162878593480180197682277990831441746001970251362481625862958019635720511633913702610195694201631591283354901950534306102906121599019445346311105302452930193913747225355756429101934541569347495088712019309448718794679354200192853905688824419965101927503740635517889146019280005300856503707940193016707630826870331401934111304035304737966,
   2011750103468723328442020131747249790090971780201447795759135335327702015601417380100651890020164832747861789070590201705972836690627905502017266740959199995724020170420118872078796350201632714746548412037002015069980799490349873020132269811976699055560201076568383360827000802007667062085668911014020039277586733373943010199956208771018456916101994603718458135312051,
   1997940649871516756019019979786491489335787660199809645866045041014801998307565955527965299019986248616332705004900199906004789604037701201999622986536526488388020003210017157616196770200115815710120611647402002134530953723934259020032455163846769841140200448117704617944901202005825690765656098713020072569148961311133730200874610725045897983202010257835273308276752,
   1999962464466791547993019999018748551932075000199982620206858353821301999734358769201945425019996256819476673476050199950007170238297933801999358137546363619799019992013471366343435480199903217113898632240601998854216830495380920019986723420715729291800199849274052070626515001998322988492276184160019981720437427796714000199805018677944890760001997968896073663929735,
   2000023542509666026976020000300014924195441250200003734493349212095702000045477998467126332020000542232480628939230200006330220843533852302000072316795652255557020000807316208625123580200008785844188501071302000092844255319205410020000946647245944608540200009212479525405050302000083868439355833552020000683994757149019060200004411531186395199502000009355228894551752,
   1999999214794272688435019999990874894705350190199999897334849979411401999998890185571248013019999988624003654137000199999892216122876488601999999110509505383345019999994782681232448200200000008660687324388502000001007085996355691020000023209709809395150200000411758768044859702000006491471321530977020000095380594351732710200001334769122839675202000017997708492714842,
   2000000000819307077677019999999990527211194870199999999594866731322201999999990908951341257019999999831578124635180199999997171770779715301999999955393246924075019999999327698181838470199999990223547748905401999999862036863219993019999998103821164941740199999974560581967290201999999666412539923574019999995722163262029650199999946359303191013901999999342860134806168,
   2000000000031124595356020000000000506823275400200000000008004954906302000000000123016398688020000000001842905347250200000000026942423981602000000000384513940228020000000005355307128930200000000072708831927102000000000960394451476020000000012300639688090200000000151940533205402000000001793732076028020000000019912132190990200000000201077836358802000000001696658989806,
   1999999999999974993500019999999999999605547080199999999999993967328001999999999999910893438019999999999998736930110199999999999983004740201999999999999787292889019999999999997630672400199999999999979344630301999999999999945823746020000000000003385854380200000000000117016939002000000000002760589994020000000000056087860180200000000001046897315002000000000018448161919,
   2000000000000000000535020000000000000000004820199999999999999999984601999999999999999997671019999999999999999918790199999999999999997820601999999999999999948273019999999999999998862200199999999999999976304201999999999999999527339019999999999999990907890199999999999999830617801999999999999996935711019999999999999946078340199999999999999076293801999999999999984593371,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000702000000000000000000014020000000000000000000280200000000000000000005302000000000000000000098020000000000000000001700200000000000000000027702000000000000000000414,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1831118246730238507135018694170979514467264270191089362613530129005501954764124839385536535020001815236002736632630204625352826695001525402092062059605153579868021366835286235404794470217920946097834541257202218766969307997971588022545385719010634293160228578086881786615264102311841612210694215423023321747455019589107480234635303532224028217202354077979400623076009,
   1886931131821390591678018536850552382930477570182197166743369706184801792508259390276124774017659876991423923577620174306159457779696835901724323947722124877108017102957264691340539400170141076657061132708501698003392087967206335017002981068776458729010170840166380253946519601722297763305557914055017418445701028160736260176677516765035842321501796700996509217269956,
   2169969443496690475725021769773257116677261220218081429951950411560202181204437358896785621021779356931482928040670217086844066563219534502159942597284401667492021451830800764045999220212670337620950007322802104707052007280867214020794870740292094500550205142286987944848437702020975114769222382035019886782905900099496930195513112573519862898101920985084398448469479,
   1939461231036053360227019470134661498409195690195643976651338786009901967684581146604298002019806428565113998808190199515893825784960482302011026763721261313239020279914263579323086580204575215835771076651002063966739322980769141020822572981650258757290210021743337295124375802117420534783445088350021334291492047832511480214780519402692205130702160120788559686940413,
   1989488751964593052396019835573692493970256230197725352661427270419601970694451910048785367019640176353191254665830195737909164217822905301950950902828359836641019449180491571373135800193947456074232677617601934819045121416750582019311496708678499013210192865871061884055383301927526768816105223222019279168389798230959240192996835167309982571901933791386718201200604,
   2011652159053220666265020130829051324278857170201439600115246458999902015533338544864746202020164332746234089323760201703208817714479315902017265698834551863331020170716245831823671960201639114045510923613502015171590117343833287020133687913675249936550201094946677784658532402007893622407533179496020041967910560687849650199987205236443120213401994951740548976111873,
   1997940620834291354091019979737835775761220970199808584932962784856101998290326114535261380019986001619858057318320199902715805983495973501999581320109987268220020002701637957125376250200109799281892224690102002065173338299593623020031674316367167569190200439520512448749098802005733079068387996729020071593427682367447150200864569908213059347802010157160078341324441,
   1999966000107634457675019999063694253694804690199983173994914733032101999741000725086082212019996334562458986740770199950896457632696545201999368083303690420186019992122182885452722670199904376900553909083501998866263147323833617019986844721822247607010199850449878131781190101998333826536465233671019981813222498115165990199805718135378094865501997972807775561079648,
   2000023144400349344628020000295427373592793040200003682935398619127402000044914286738227971020000536261700527196600200006269384697230518902000071727774061696741020000802022311070073360200008743958554690400702000092598091161913962020000946649042188476820200009245615978054757402000084626046465294289020000696868291323361020200004604167575896150602000012031928828604831,
   1999999223418564831617019999990957305067049330199999898022376225919101999998894315764187829019999988619300426845540199999891468124529405801999999092988030456281019999994469989498241220200000003718582891705502000000934428278676917020000022193840350644990200000398091560572533302000006313327499638342020000093121638550361630200001306832757015813602000017660313156660057,
   2000000000901262415489019999999992064059950680199999999620831761782401999999991319675048939019999999837773680192230199999997261792649806201999999956660729600111019999999345054093490560199999990455187854613301999999865053597523986019999998142169143893940199999975036136687443501999999672157448655213019999995789591711716070199999947124837292787201999999351205658685473,
   2000000000030093254479020000000000491100761280200000000007771544369402000000000119639323887020000000001795286063950200000000026288544431002000000000375785825383020000000005242400722350200000000071300557238102000000000943601711521020000000012112103456810200000000150007738846902000000001776970817380020000000019822105220930200000000201778393542302000000001732122008274,
   1999999999999975766992019999999999999616996700199999999999994129760901999999999999913077083019999999999998764159360199999999999983305186401999999999999789838157019999999999997635152640199999999999978859138001999999999999929848049020000000000003014869060200000000000109547285602000000000002622124171020000000000053663011430200000000001006240713702000000000017790467001,
   2000000000000000000529020000000000000000004970199999999999999999992201999999999999999997897019999999999999999924460199999999999999997950001999999999999999951038019999999999999998918440199999999999999977402801999999999999999548067019999999999999991286900199999999999999837347501999999999999997051877019999999999999948028380199999999999999108114401999999999999985097477,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000602000000000000000000013020000000000000000000270200000000000000000005102000000000000000000094020000000000000000001640200000000000000000026902000000000000000000405,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1828695724613042991146018667567328903397774110190804499891678198552201951781645593032683789019971232792366650151730204318002781746798100302089034907011579626614021337640546945468348840217645734758514334969002216238899388804387392022522869384635799245200228385257487480008567602310276991483976423586023310066308388424957940234560599815526418955402353767759348080937341,
   1889184263407037868705018558617913036618364490182402373529939591094101794388411929499208502017676508442324859389640174446590703593608748101725431935144126779959017110752208547739302820170183581485506819410901698055020689278489027016999649380744448522320170768036511393323422801721193314975141855935017403703401932495767770176495278902034558666501794560044945886254080,
   2169397320511751245436021766053995335492416850218066300518072756630402181290284184818310810021782706519611453262930217145941560052262950602160791000126129956434021462845229846181417860212804749612853240843202106277477011932021049020812615384105830240090205337348101189953319202023068770818654088600019908772440327273521820195739368356919358403401923266431962352566659,
   1939024845399339390926019464513412497848958910195575389515251864695801966880187638272916945019797285132084260081700199414659969651101349402009931711825394791459020268321223350906293230204454999936538769195402062745720625729931305020810435842714254835910209903884445600343568102116305957465220086670021324078834393713429380214690625025853912285702159372151481415029070,
   1989868460979528441683019839655589488266260570197768313144941936195301971137011175202244541019644633836172339200120195781709708944972020101951369253231166684109019453040848901765893810193981515147244845180601935100905904196323236019313597115456533437930192878441092443874929501927556570190559407085019278405429022983044360192977751332562664950601933479692117630050616,
   2011553931150136832019020129905641478478831190201431326488098465292702015464205372122246528020163819362825234653250201700282428401431834202017262754510367709908020170990732245187378320201645273447159705488502015270603196678652657020135078565179732205770201113041500924969873902008117327413072848676020044630256201934707480200017936242145508005901995297342829892159213,
   1997940882092144242015019979692686990468404720199807565091739904918901998273554956001477467019985759837100293463240199899483432254946789701999540253452608807211020002199450412595726020200103844959005698394702001996418022894715649020030899068977342336760200430972486717143027402005640862652220996274020070620401963408205010200854540492787753651002010056414026822477285,
   1999969475244675999729019999107972283984649870199983720607822820680001999747567787225746801019996411549654998312540199951778429465318264601999377962099717004370019992230330934463312550199905532616065874178701998878289926535395497019986966098594293796740199851629786757881994201998344744834007567651019981907263671582193320199806435229347134025401997976951139796765274,
   2000022750372013533170020000290879537273969500200003631735251693783302000044353398239804688020000530307170370399610200006208538582078251302000071136322123309670020000796674038853265640200008701155331442624402000092338249650263781020000946461416174107310200009276259340658295002000085352098495694220020000709355130737433680200004792197517599414302000014655168391370958,
   1999999232041739867808019999991040237186849050199999898722817664643601999998898680994696484019999988618348510921000199999890775568290468901999999076243631592937019999994167755748560520199999998912582437294002000000863490647581536020000021199131265414520200000384678023713318402000006138147182518990020000090896386487624060200001279268676240670102000017326895198972162,
   2000000000979422067253019999999993543533202290199999999645963041871901999999991718678937999019999999843809281715090199999997349690396143801999999957900740317097019999999362063980473080199999990682587884306301999999868019900990986019999998179937259167510199999975505289701325201999999677835306184564019999995856368964654190199999947884802493018901999999359515569270461,
   2000000000029091481893020000000000475801223500200000000007544018782902000000000116341769499020000000001748707495460200000000025647795123302000000000367216151060020000000005131297324490200000000069911100312802000000000926977408785020000000011924575297100200000000148070583732402000000001759905066686020000000019724733206910200000000202338830721502000000001765196734594,
   1999999999999976519519019999999999999628164540199999999999994288690801999999999999915222404019999999999998791072800199999999999983605349801999999999999792452168019999999999997641808880199999999999978423504101999999999999914868199020000000000002662226000200000000000102396918502000000000002488978613020000000000051323651360200000000000966914672202000000000017152884577,
   2000000000000000000523020000000000000000005100199999999999999999999101999999999999999998108019999999999999999929820199999999999999998072801999999999999999953670019999999999999998972140199999999999999978454601999999999999999567957019999999999999991651300199999999999999843830201999999999999997163988019999999999999949913870199999999999999138940801999999999999985586826,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000030200000000000000000000602000000000000000000013020000000000000000000260200000000000000000004902000000000000000000090020000000000000000001580200000000000000000026002000000000000000000395,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1826290683540663388746018641107410968094380160190520727726513054217201948806316825299339663019940682232014882402810204010563272560472296602086002746095191214393021308355198674587500440217369227311232059360602213694209128761966694022500153499256457313520228190139213660976992002308687016970186559927023298112231203741781670234483029936237206468002353428111593497577335,
   1891440767656565720538018580451271160173243660182608560167845984937101796281458209182634123017693297996829213269000174588869485678023835501726560742260516323278017118774953442557415170170228516401894111501801698131984722767595137016996576169485846560200170698487959837439551501720114086625938832867017389201795058700412030176315278569327789016701792439259189742524128,
   2168812661256007229476021762194514735051434150218049644156213691441502181359895939389659263021785887299459650330160217203321619669301684802161622312221692866331021473693523623726347440212937588074195777119302107833443616863504852020830232075974159861840205531332393816364066802025154016972242824736019930704352688954580490195965336557323062252701925547970311505230291,
   1938596837423869146560019458975717792483082790195507614756397060683801966083466318780518217019788211652950514309040199314035493907335668002008841633881495790507020256764669748542373910204334997749399240577302061525166663639311094020798285331943757310800209785702361091026267402115186202060560525236021313794872728200231340214599826570410206538602158612654929055136498,
   1990246055223729451600019843720539675000497220197811155677734163498601971578996824374601511019649092474028568204700195825597962863671621801951789300944070718457019456926798357606391410194015918527051955134001935387093378602616424019315749381222704711790192891610628624071673501927593099286382036453019277716041808903606700192959453307464686367001933176203076195431389,
   2011455434750075197354020128977185740293911130201422976657971368257202015394036530749516169020163292788292622749250201697195560545879057102017257926145844155665020171243745469631981220201651194412462791154102015367031799500426951020136441848443881741360201130853246413672094502008338176139171870663020047264559412213451940200048400553835919512701995640506713076203998,
   1997941429661969778859019979651004688194708060199806585945816347414301998257248756383532662019985523235078147818280199896307401126677325801999499784727854480402020001703446685013361070200097952789722843656402001928266959685427992020030129457723592823380200422474168420806640102005549048845262231268020069650164893642077780200844523608054919997302009955610330561277157,
   1999972890328331166748019999151586479277526920199984260073734566959001999754060095691263785019996487780627596372680199952653058582424780301999387773390977987046019992337906937869421530199906684139481617247201998890295575580021525019987087531062075923770199852813536919302363101998355740567796691816019982002528955345178740199807169606224908987001997981322360854167334,
   2000022360423647148755020000286371568348566970200003580896566618315802000043795396166562253020000524369843658572500200006147695796744099302000070542615548080755020000791273619233478940200008657461795278930502000092065054822395836020000946088109793319120200009304451641220885402000086047054246383208020000721460132449979360200004975670662574944402000017225433984841833,
   1999999240660964678775019999991123648731465890199999899435577071263901999998903273197413418019999988621042836918830199999890137127965153501999999060260051658803019999993875786264826200199999994240443063955602000000794247916371547020000020225309230755030200000371515309607846602000005965902205621159020000088704579553115550200001252074782207411702000016997441710111159,
   2000000001053895159389019999999994967116310750199999999670280204563001999999992106215187952019999999849688075546580199999997435502082889201999999959113724061536019999999378732839416220199999990905801158964101999999870936303679098019999998217130210375810199999975968073768635901999999683446184966439019999995922491712295480199999948639106619600801999999367788124640118,
   2000000000028118552166020000000000460915038700200000000007322255104102000000000113122230083020000000001703152239600200000000025019990663602000000000358803198834020000000005021985520180200000000068540476339202000000000910524083487020000000011738120460120200000000146130342612802000000001742556819623020000000019620368139640200000000202764487899402000000001795960862678,
   1999999999999977251533019999999999999639055550199999999999994444157201999999999999917329403019999999999998817660800199999999999983904934601999999999999795128217019999999999997650508170199999999999978035294401999999999999900842070020000000000002327227590200000000000095554705302000000000002360981399020000000000049067204600200000000000928881726002000000000016534885366,
   2000000000000000000517020000000000000000005210200000000000000000005501999999999999999998306019999999999999999934870199999999999999998189201999999999999999956177019999999999999999023420199999999999999979461401999999999999999587038019999999999999992001610199999999999999850074201999999999999997272173019999999999999951736720199999999999999168800201999999999999986061783,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000602000000000000000000012020000000000000000000240200000000000000000004702000000000000000000087020000000000000000001520200000000000000000025202000000000000000000386,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1823903316296435180864018614793417054003911740190238070214927474208301945838396241848136490019910166243762971174610203703061715560025493002082965850218080382538021278981905727767031410217091449103422985599402211133133274472421904022477240169301990062930227992750229598072245902307071837215468034064023285886343052580495480234402601171572171527602353059068030554938342,
   1893700430241132726790018602348475910666931740182815705570557858446601798187196613916345600017710243780898476573460174732978961311212417501727710224063706252294017127024323503207753370170275872734212116855501698234231128677509857016993761261552699251960170631522687441976184401719060135233893539974017374941818866909682770176137528701178878326701790338801838406395435,
   2168215572104110763656021758195736649742696990218031468351883892168602181413327446578794595021788899595137894891800217258985052179668781502162436515887643485829021484375239502452356180213068845901901578600402109374854485559368367020847719590887115865480205724225280679803248402027230686493754497107019952576797553970145850196190997303037974716101927829490669602462620,
   1938177201491335366726019453521655919271891140195440654594415311133001965294454271484627076019779208649212320901830199214027098730499892102007756611113725238253020245245546703508179900204215219883053875217502060305193335529921967020786122683826219159460209667209923424722764202114061399023032599620021303440900985290364630214508136542547407315102157842416287497201067,
   1990621510122077119520019847768233104676480640197853876536597853492301972020365775873291447019653551783445365865150195869568649228141207101952210989786117810948019460837756184805262660194050660296284946690101935677549119425162815019317952945849519506880192905374484552105552301927636310172914944285019277099845700045061190192941938204687498281801932880901655972971590,
   2011356684731005467546020128043848643853892840201414552397899868981802015322850645607213116020162753213190593991920201693950108760887322402017251231970923609468020171475454026930828470201656878418796998394302015460887900179999471020137777848018879867410201148382338340238178102008556167967835750227020049870759742730161960200078596977854117790201995981214034231216422,
   1997942259569159015066019979612748423586037420199805647097622469980001998241403770502926868019985291780466161411680199893187440491424011001999459912036719859861020001213618166371156930200092122813213521100002001860721996912633610020029365517499157674180200414026086121114416202005457644845186903409020068682808233695779830200834520370195957794502009854762076932769576,
   1999976245812318574244019999194540731081571950199984792421601159293801999760477801272756368019996563255075784128910199953520319487257387601999397516653481325897019992444902541949154950199907831352300360007801998902278528230317590019987208999529726870840199854000890340155511001998366810947294815538019982098986599669643300199807920914445972603401997985917648584262854,
   2000021974553314238133020000281903607557361320200003530422843496226402000043240341767558073020000518450650726607420200006086869372519884202000069946827054036192020000785823247018270960200008612904883010987802000091778827304000270020000945532832410850510200009330234619850271702000086711370262721811020000733188140074418780200005154636649477848402000019743213434916502,
   1999999249273488118871019999991207498403796370199999900160069908720601999998908084457561729019999988627280066340580199999889551496577165401999999045021238534736019999993593889409903610199999989699941628070002000000726675067006837020000019272102090063210200000358600574043773602000005796564327748774020000086545956866978640200001225248934846115702000016671939130208832,
   2000000001124788482184019999999996336265768970199999999693802538272601999999992482532026042019999999855413164847790199999997519265332210701999999960300121725516019999999395065635599360199999991124880870483901999999873803337377696019999998253752759711200199999976424522912554801999999688990178659275019999995987956968786160199999949387662106205301999999376021645534081,
   2000000000027173754256020000000000446432752890200000000007106132136102000000000109979217959020000000001658603024170200000000024404945812202000000000350545230037020000000004914453322220200000000067188688956402000000000894244073216020000000011552800923060200000000144188240293402000000001724947343249020000000019509351772610200000000203060565996502000000001824490255629,
   1999999999999977963483019999999999999649674630199999999999994596200801999999999999919398123019999999999998843914630199999999999984203662701999999999999797859927019999999999997661123160199999999999977692166701999999999999887728992020000000000002009198500200000000000089009843402000000000002237965359020000000000046891161940200000000000892105302002000000000015935951655,
   2000000000000000000510020000000000000000005290200000000000000000011301999999999999999998491019999999999999999939640199999999999999998299601999999999999999958562019999999999999999072380199999999999999980425101999999999999999605342019999999999999992338340199999999999999856087601999999999999997376556019999999999999953498790199999999999999197719001999999999999986522706,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000502000000000000000000012020000000000000000000230200000000000000000004502000000000000000000084020000000000000000001470200000000000000000024502000000000000000000376,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1821533813762543558172018588627522273898845440189956551323528163240801942878140601113397200019879687510779880099150203395525510747790280702079924492986814058160021249523338924971860730216812425587210520330502208555907993420391080022454131518844052447380227793108911396020108302305431603091645802422023273389788819317830490234319321066285984534402352660663311915354735,
   1895963037055451890316018624307375414503436200183023788607761870778001800105424755820522495017727343909508767348580174878902147015814238001728880233854822676156017135499123437643947330170325641595206975029501698361704530734017592016991204459206484046360170567142407450062519301718031515289794409845017360924387566942370630175962042001237380528101788258833359118913005,
   2167606160266869846004021754058592879311340920218011780714709172314502181450634944413537221021791743746353068809320217312932831630598783502163233595189666284332021494889952737897311010213198516170664533638002110901614007212900154020865076720120378551020205916012325338463251302029298613950022943763019974387940289934655680196416330804550772763701930110784794573658449,
   1937765931123430684886019448151296129269939270195374511151253121583701964513187577478050628019770276632346724118240199114641386777371946502006676723826153443474020233764789780548485340204095676873661728590602059085915952455369065020773949128590214912150209548419947978845340402112931678763910281779021293018214810586863870214415567487699828485102157061553557741355810,
   1990994801529150200785019851798364072854632490197896472038934012592201972461075321690312428019658011284378365815850195913616517910774111201952634263768080770625019464773139676208272970194085734538234685112101935972214600884343923019320207247065638685560192919727441152999429301927686156469168576367019276556452581558827060192925203069390946044001932593769144681689576,
   2011257695857308642022020127105793756550474470201406055473503304034202015250666295476282206020162200827946404029980201690547970208014584202017242690283348155935020171686027571959606630201662326959626695834002015552183682245292838020139086651022371680780201165629230964208669602008771302623657308580020052448800520043325070200108524361019120050701996319447051748596226,
   1997943367848108821831019979577877757368997650199804748148650989983201998226016232356505710019985065439603537625040199890123273520199763401999420633418696044892020000729955489224114350200086355059646669162602001793784879705831926020028607282051151010440200405628755994960481602005366657719536594733020067718422415973252350200824531882262244006402009753882228279668381,
   1999979542153524970702019999236838984376230990199985317681155618147901999766821065292263005019996637972832719212650199954380188320338740501999407191382519223864019992551309613054750080199908974138459316140001998914237244482073374019987330484574857533120199855191611500589519101998377953208635684322019982196605099876365930199808688804535893020201997990733228605731593,
   2000021592758173858688020000277475783491301270200003480317426724115502000042688294370901966020000512550498989695660200006026072075615003302000069349126385781077020000780325084704781120200008567511192370777102000091479884304324530020000944799260695553170200009353649725523115802000087345500785902955020000744543983078287780200005329145095405450802000022208995877845661,
   1999999257876639649133019999991291745927884810199999900895724169236401999998913107009383535019999988636958577413800199999889017386257183701999999030511344521915019999993321875629815840199999985288874861919102000000660747252695291020000018339238895968060200000345930977087611202000005630105239716909020000084420255392385450200001198788953724929202000016350373265891769,
   2000000001192206525191019999999997652409576560199999999716548990505901999999992847873757799019999999860987609775390199999997601017323835201999999961460370067812019999999411067302066280199999991339880066065201999999876621535362893019999998289809728390310199999976874672370775501999999694467401479246019999996052762062762100199999950130385891618401999999384214514159059,
   2000000000026256391322020000000000432345079910200000000006895530522902000000000106911263351020000000001615042711870200000000023802475587802000000000342440487624020000000004808688201930200000000065855730724202000000000878139519812020000000011368675485910200000000142245452948502000000001707097193245020000000019392015840790200000000203232129527902000000001850858977248,
   1999999999999978655811019999999999999660026720199999999999994744863801999999999999921428644019999999999998869826410199999999999984501273101999999999999800641230019999999999997673531860199999999999977391867301999999999999875489703020000000000001707485030200000000000082751852302000000000002119767958020000000000044793078940200000000000856549702002000000000015355577124,
   2000000000000000000503020000000000000000005360200000000000000000016601999999999999999998663019999999999999999944130199999999999999998404301999999999999999960833019999999999999999119110199999999999999981347301999999999999999622898019999999999999992661960199999999999999861878101999999999999997477258019999999999999955201900199999999999999225723301999999999999986969948,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000502000000000000000000011020000000000000000000220200000000000000000004302000000000000000000080020000000000000000001420200000000000000000023702000000000000000000367,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000],
   [
   1819182364903167230572018562611885308648292100189676194886381471997601939925805689657885187019849248710326353992830203087982038998298163902076878948225129360962021219982175332303165250216532182316826245512702205962770849894523757022430829689378975014710227591233840105964906302303766467780664284783023260623738567307683270234233197431891017978402352232934845630466069,
   1898228374239081697548018646325816988588900150183232788107603026034901802035939496682643122017744596486863834394920175026621920549209298401730070623261674482957017144198138689710502480170377813883647086419501698514347245531898263016988905540476242153630170505348584694251835401717028278797373004439017347150391059810219120175788830941566606954401786199512075315739671,
   2166984533776811403086021749784025552840166060217990588977194143199702181471876074244482527021794420108321054291070217365166098706938648102164013535938713491066021505237256424645539300213326592133134918228202112413628301598884596020882302271314000070000206106679241131410345102031357635224475832878019996135957223437403530196641317356346601705701932391644998546739024,
   1937363018987063687099019442864698427391094620195309186451416116410801963739701316511213746019761416103799986274180199015884862917777620002005602051398203562371020222323326113501224820203976379184013820083202057867449227742374226020761765892090547182230209429345224571311672702111797171638352369779021282528111415959045980214322131989060766502602156270185342034209090,
   1991365905729124262520019855810631127634890190197938938542916465959001972901083130104102377019662470500088965579330195957736345850963736601953059067097828382205019468732367233253151390194121135337536595285401936271031204011827095019322511720533275689820192934664246939329014001927742591351662518761019276085468755166760630192909244879924419665801932314786061916386442,
   2011158482778846351359020126163183666022189380201397487642818069832202015177502011017571834020161635822836411512720201686991044328969340502017232319445727725996020171875636861579450590201667541544182894158902015640931535169692650020140368347107376490950201182594408425846474102008983580171256046027020054998628824966999230200138181590474821987301996655188445837919381,
   1997944750542723725695019979546352262452259180199803888699528279293101998211082355921590685019984844178502954280400199887114618755849875701999381946852732288752020000252448536261105170200080649550281758480602001727457250914045031020027854783987598742910200397282681887892626302005276094406033597792020066757096545202266980200814559234150763549202009652983621337573291,
   1999982779811871182054019999278485236064413890199985835882895501397201999773090059416618127019996711933863756446190199955232642839755024201999416797092478202172019992657120235887294490199910112384319316434701998926170210451602786019987451967048069459580199856385467638592439601998389164614721727147019982295353198214849070199809472929139927600301997995765342697644353,
   2000021215034499426103020000273088212809060950200003430583507353685602000042139311408423452020000506670273189282010200005965316409465175702000068749680334325740020000774781262624870340200008521306982699946802000091168539612947962020000943891038460988420200009374738112962144502000087949897704031297020000755532476096461360200005499245586900117102000024623271648156604,
   1999999266467827982036019999991376352033966890199999901641980216598301999998918333234570789019999988649978450729430199999888533528128939801999999016714725704992019999993059557454860250199999981005059488045402000000596439800381568020000017426449951981320200000333503683702033202000005466496572842747020000082327210046227240200001172692619432500402000016032729306918501,
   2000000001256251512411019999999998916947614090199999999738538171519501999999993202480798172019999999866414427670330199999997680794794784001999999962594901677724019999999426742738778830199999991550851633108401999999879391432159600019999998325305993180440199999977318558547505401999999699877987565422019999996116904629264650199999950867199320330001999999392365173007454,
   2000000000025365780544020000000000418642899910200000000006690332743602000000000103916914521020000000001572454304960200000000023212395367202000000000334487197969020000000004704677118730200000000064541583579302000000000862212376074020000000011185799866160200000000140303109409802000000001689026230864020000000019268682276130200000000203284109247102000000001875139323238,
   1999999999999979328956019999999999999670116720199999999999994890189301999999999999923421081019999999999998895389090199999999999984797521101999999999999803466357019999999999997687617480199999999999977132228701999999999999864086311020000000000001421454560200000000000076770565502000000000002006231195020000000000042770574570200000000000822180086302000000000014793266658,
   2000000000000000000495020000000000000000005420200000000000000000021501999999999999999998824019999999999999999948360199999999999999998503401999999999999999962992019999999999999999163700199999999999999982229701999999999999999639733019999999999999992972950199999999999999867453301999999999999997574398019999999999999956847810199999999999999252838501999999999999987403856,
   2000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000001020000000000000000000020200000000000000000000502000000000000000000011020000000000000000000210200000000000000000004102000000000000000000077020000000000000000001370200000000000000000023002000000000000000000357,
   1999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990199999999999999999999901999999999999999999999019999999999999999999990200000000000000000000002000000000000000000000020000000000000000000000200000000000000000000002000000000000000000000]]

theorem exactDThree : check gridDThree 861401955 0 (22506539) = true := by
  decide +kernel
#print axioms exactDThree

end OrbThetaComplete.Quad

/-! Arithmetic soundness of the eight discrete enclosures. -/
open Set
namespace OrbThetaComplete.Quad
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def dot (w : List ℤ) (x : List ℝ) :=
  (List.zipWith (fun (a : ℤ) (b : ℝ) => (a:ℝ)*b) w x).sum

/-- The j-th true column is the sum of all 256 integrand values for node
j, scaled by 10^21. One integer unit per node gives 256 per column. -/
def Close (xs : List (List ℕ)) (ys : List ℝ) : Prop :=
  List.Forall₂ (fun x y => |y - (column x:ℝ)| ≤ 256) xs ys

theorem error_propagation {xs : List (List ℕ)} {ys : List ℝ} (h : Close xs ys) :
    |dot weights ys - (total xs:ℝ)| ≤ (err:ℝ) := by
  suffices ∀ ws : List ℤ, |dot ws ys -
      (((List.zipWith (fun w x => w * column x) ws xs).sum : ℤ) : ℝ)| ≤
      ((256 * (ws.map fun w => |w|).sum : ℤ) : ℝ) from this weights
  unfold Close at h
  induction h with
  | nil =>
    intro ws
    have hp : (0:ℤ) ≤ (ws.map fun w => |w|).sum := by
      induction ws with
      | nil => simp
      | cons w ws ih =>
        rw [List.map_cons,List.sum_cons]
        exact add_nonneg (abs_nonneg _) ih
    have hp' : (0:ℝ) ≤ ((256 * (ws.map fun w => |w|).sum : ℤ) : ℝ) :=
      Int.cast_nonneg (mul_nonneg (by norm_num) hp)
    cases ws with
    | nil => simp [dot]
    | cons w ws => simpa [dot] using hp'
  | @cons x y xs ys hxy _ ih =>
    rintro (_ | ⟨w,ws⟩)
    · simp [dot]
    have h := ih ws
    unfold dot at h ⊢
    simp only [List.zipWith_cons_cons,List.sum_cons,List.map_cons,Int.cast_add,
      Int.cast_mul,Int.cast_abs,Int.cast_ofNat] at h ⊢
    rw [add_sub_add_comm, ← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [h,mul_le_mul_of_nonneg_left hxy (abs_nonneg (w:ℝ))]

def interpolant (ys : List ℝ) (t A : ℤ) : ℝ :=
  dot weights ys / (denominator:ℝ) - (correction A:ℝ)/(divisor t:ℝ)

theorem numerical_sound {xs : List (List ℕ)} {t A n : ℤ}
    (cert : check xs t A n = true) {ys : List ℝ} (data : Close xs ys) :
    (n:ℝ)/10^13 ≤ interpolant ys t A ∧ interpolant ys t A ≤ ((n:ℝ)+1)/10^13 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at cert
  have h₀ := cert.1.2
  have h₁ := cert.2
  have hd : 0 < (divisor t:ℝ) := by unfold divisor; push_cast; positivity
  have hp : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hL := (Int.cast_le (R:=ℝ)).mpr h₀
  have hU := (Int.cast_le (R:=ℝ)).mpr h₁
  push_cast at hL hU
  obtain ⟨ha,hb⟩ := abs_le.mp (error_propagation data)
  unfold interpolant
  constructor
  · field_simp
    linarith only [hL,mul_le_mul_of_nonneg_right ha hd.le]
  · field_simp
    linarith only [hU,mul_le_mul_of_nonneg_right hb hd.le]

/-- The truncated integrand. For the quadratic row A = 3, for the class
character row A = 0. The integer coefficient table omits the origin. -/
def integrand (t A : ℤ) (x : ℝ) :=
  Real.exp (x/2) * Real.cos ((t:ℝ)/10^8 * x) *
    ∑ k ∈ Finset.range 24,
      let n := (k:ℤ)+1
      let c := if A = 3 then (coeffs n).1 else (coeffs n).2
      (c:ℝ) * Real.exp (-alpha * (n:ℝ) * Real.exp x)

/-- Sixteen columns, each formed by summing across the 256 panels. -/
def panels (t A : ℤ) : List ℝ :=
  (List.range 16).map fun (j : ℕ) => 10^21 *
    ∑ i ∈ Finset.range 256, integrand t A ((15*(i:ℝ)+(j:ℝ))/960)

theorem same_weights : weights = numerators := rfl

/-- Independent analytic hypotheses. The first compares the compressed
table with the transcendental integrands. The second is the quadrature
and truncation error before any numerical evaluation. -/
def Accurate (xs : List (List ℕ)) (f : ℝ → ℝ) (t A : ℤ) : Prop :=
  Close xs (panels t A) ∧
    |f ((t:ℝ)/10^8) - interpolant (panels t A) t A| ≤ 1/10^12

theorem to_sample {xs : List (List ℕ)} {f : ℝ → ℝ} {t A n : ℤ}
    (hc : check xs t A n = true) (he : Accurate xs f t A) :
    Sample f ((t:ℝ)/10^8) n := by
  obtain ⟨hys,hy⟩ := he
  obtain ⟨hl,hu⟩ := numerical_sound hc hys
  exact ⟨_,hl,hu,hy⟩

theorem to_input {f d : ℝ → ℝ} (hf : Motion f) (hd : Motion d)
    (fa : Accurate gridFA f 287133975 3) (da : Accurate gridDA d 287133975 0)
    (fb : Accurate gridFB f 287133995 3) (db : Accurate gridDB d 287133995 0)
    (f2 : Accurate gridFTwo f 574267970 3) (d2 : Accurate gridDTwo d 574267970 0)
    (f3 : Accurate gridFThree f 861401955 3) (d3 : Accurate gridDThree d 861401955 0) :
    Input f d := by
  refine ⟨hf,hd,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert to_sample exactFA fa using 1; norm_num [left]
  · convert to_sample exactFB fb using 1; norm_num [right]
  · convert to_sample exactDA da using 1; norm_num [left]
  · convert to_sample exactDB db using 1; norm_num [right]
  · convert to_sample exactFTwo f2 using 1; norm_num [middle,left,right]
  · convert to_sample exactDTwo d2 using 1; norm_num [middle,left,right]
  · convert to_sample exactFThree f3 using 1; norm_num [middle,left,right]
  · convert to_sample exactDThree d3 using 1; norm_num [middle,left,right]

#print axioms same_weights
#print axioms error_propagation
#print axioms numerical_sound
#print axioms to_sample
#print axioms to_input
end
end OrbThetaComplete.Quad


namespace OrbThetaComplete
open Real Set Metric
noncomputable section
set_option maxHeartbeats 600000

/-- Entire continuation of the finite integrand in (435). -/
def trunc (c : ℕ → ℝ) (t : ℝ) (z : ℂ) :=
  Complex.exp (z/2) * Complex.cos (t*z) *
    ∑ n ∈ Finset.range 25, (c n:ℂ) * Complex.exp (-((n:ℂ)*(alpha:ℂ)*Complex.exp z))

theorem cosine_growth {t : ℝ} {z : ℂ} (ht : |t| ≤ 9) (hz : |z.im| ≤ 1/2) :
    ‖Complex.cos (t*z)‖ ≤ Real.exp (9/2) := by
  have h : |t*z.im| ≤ 9/2 := by
    rw [abs_mul]
    exact (mul_le_mul ht hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hp := (abs_le.mp h).1
  have hq := (abs_le.mp h).2
  rw [Complex.cos,norm_div]
  norm_num
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp, Complex.norm_exp]
  have e₁ : Real.exp (-(t*z.im)) ≤ Real.exp (9/2) :=
    Real.exp_le_exp.mpr (by linarith)
  have e₂ : Real.exp (t*z.im) ≤ Real.exp (9/2) := Real.exp_le_exp.mpr hq
  simp only [Complex.mul_re, Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,
    mul_zero,zero_mul,add_zero,mul_one,zero_sub,neg_neg]
  linarith

theorem trunc_disk {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 4) (ht : |t| ≤ 9)
    {c : ℕ → ℝ} (hc : ∀ n ≤ 24, |c n| ≤ 2*n)
    {z : ℂ} (hz : ‖z-x‖ ≤ 1/2) : ‖trunc c t z‖ < 5000 := by
  have hre := (Complex.abs_re_le_norm (z-x)).trans hz
  have him := (Complex.abs_im_le_norm (z-x)).trans hz
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hre him
  obtain ⟨hm,hp⟩ := abs_le.mp hre
  obtain ⟨hx₁,hx₂⟩ := hx
  have hex : ‖Complex.exp (z/2)‖ ≤ Real.exp (9/4) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    norm_num [Complex.div_re]
    linarith
  have hcos : Real.cos (1/2) ≤ Real.cos z.im := by
    simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg _) (by linarith [Real.pi_gt_three] : (1:ℝ)/2 ≤ π) him
  have hdec : 2/3 ≤ alpha * (Complex.exp z).re := by
    rw [Complex.exp_re,← mul_assoc]
    have h₀ : 0 ≤ Real.cos (1/2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩
    have ha := alpha_gt
    refine disk_decay.le.trans ?_
    exact mul_le_mul (mul_le_mul ha.le (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (by linarith)) hcos h₀ (mul_nonneg (by linarith) (Real.exp_pos _).le)
  let r := Real.exp (-(2/3))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hu : (∑ n ∈ Finset.range 25, (n:ℝ)*r^n) ≤ r/(1-r)^2 := by
    rw [← hg.tsum_eq]
    exact hg.summable.sum_le_tsum _ (fun i _ => by dsimp [r]; positivity)
  unfold trunc
  rw [norm_mul,norm_mul]
  refine lt_of_le_of_lt ?_ disk_majorant
  refine mul_le_mul (mul_le_mul hex (cosine_growth ht him) (norm_nonneg _) (by positivity))
    ?_ (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.range 25, 2*((n:ℝ)*r^n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,← mul_assoc]
      refine mul_le_mul (hc n (by simp only [Finset.mem_range] at hn; omega))
        ?_ (by positivity) (by positivity)
      dsimp [r]
      rw [← Real.exp_natCast_mul,Real.exp_le_exp]
      simp [Complex.mul_re, Complex.mul_im]
      nlinarith [mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg n)]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      change 2 * _ ≤ 2 * r / (1-r)^2
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hu (by norm_num)

theorem trunc_derivative {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 4) (ht : |t| ≤ 9)
    {c : ℕ → ℝ} (hc : ∀ n ≤ 24, |c n| ≤ 2*n) :
    ‖iteratedDeriv 16 (trunc c t) (x:ℂ)‖ ≤ ((Nat.factorial 16):ℝ) * 5000 * 2^16 := by
  have h : Differentiable ℂ (trunc c t) := by unfold trunc; fun_prop
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 16
    (by norm_num : (0:ℝ)<1/2) (c:=(x:ℂ)) (C:=5000) h.diffContOnCl
    (fun _ hz => (trunc_disk hx ht hc (mem_sphere_iff_norm.mp hz).le).le)
  exact hb.trans (by norm_num [Nat.factorial])

#print axioms cosine_growth
#print axioms trunc_disk
#print axioms trunc_derivative
end
end OrbThetaComplete

#print axioms OrbThetaComplete.small_exp
#print axioms OrbThetaComplete.Reading.local_eq

-- ThetaTail.lean
set_option maxHeartbeats 600000
namespace OrbThetaComplete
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
end OrbThetaComplete


namespace OrbThetaComplete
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
end OrbThetaComplete



namespace OrbThetaComplete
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
end OrbThetaComplete

namespace OrbThetaComplete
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
end OrbThetaComplete

namespace OrbThetaComplete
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
end OrbThetaComplete

-- ThetaPanel-snippet.txt
namespace OrbThetaComplete.Panel
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def wi (j : ℕ) : ℤ :=
  ([176550115,1327769325,-1164680325,5238887925,-7814203425,12309423345,
   -10001664025,5094038025,5094038025,-10001664025,12309423345,
   -7814203425,5238887925,-1164680325,1327769325,176550115] : List ℤ)[j]?.getD 0

def weight (j : ℕ) : ℝ := wi j / 661263482880

theorem moments : ∀ k : Fin 16, 960 * ((k.val:ℤ)+1) *
    (∑ j ∈ Finset.range 16, wi j * (j:ℤ)^k.val) = 661263482880 * 15^(k.val+1) := by
  decide +kernel

theorem total_variation : (∑ j ∈ Finset.range 16, |weight j|) ≤ 1 := by
  have h : (∑ j ∈ Finset.range 16, |wi j|) = 86254433020 := by decide +kernel
  have he : (∑ j ∈ Finset.range 16, |(wi j:ℝ)|) = 86254433020 := by exact_mod_cast h
  simp only [weight,abs_div,abs_of_pos (by norm_num : (0:ℝ)<661263482880),
    ← Finset.sum_div, he]
  norm_num

theorem monomial (a : ℝ) {k : ℕ} (hk : k < 16) :
    (∫ x in a..a+1/64, (x-a)^k) =
      ∑ j ∈ Finset.range 16, weight j * ((a+j/960)-a)^k := by
  have h : (960:ℝ)*(k+1) * (∑ j ∈ Finset.range 16, (wi j:ℝ)*(j:ℝ)^k) =
      661263482880 * 15^(k+1) := by exact_mod_cast (moments ⟨k,hk⟩)
  have h' := intervalIntegral.integral_comp_sub_right (a:=a) (b:=a+1/64)
    (f:=fun x : ℝ => x^k) a
  rw [h',sub_self,add_sub_cancel_left,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  rw [show (1/64:ℝ) = 15/960 by norm_num]
  simp_rw [add_sub_cancel_left,weight,div_pow,div_mul_div_comm,← Finset.sum_div]
  rw [pow_succ (960:ℝ)]
  field_simp
  linarith only [h]

def evaluate (a : ℝ) (f : ℝ → ℝ) :=
  ∑ j ∈ Finset.range 16, weight j * f (a+j/960)

theorem polynomial (a : ℝ) (c : ℕ → ℝ) :
    (∫ x in a..a+1/64, ∑ k ∈ Finset.range 16, c k * (x-a)^k) =
    evaluate a (fun x => ∑ k ∈ Finset.range 16, c k * (x-a)^k) := by
  rw [intervalIntegral.integral_finsetSum]
  · unfold evaluate
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_const_mul, monomial a (Finset.mem_range.mp hk),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _

def approx (f : ℝ → ℝ) (a : ℝ) (x : ℝ) :=
  taylorWithinEval f 15 (Icc a (a+1/64)) a x

theorem exact_approx (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in a..a+1/64, approx f a x) = evaluate a (approx f a) := by
  let c := fun k : ℕ => (k.factorial:ℝ)⁻¹ * iteratedDerivWithin k f (Icc a (a+1/64)) a
  have h : approx f a = fun x => ∑ k ∈ Finset.range 16, c k * (x-a)^k := by
    funext x
    rw [approx,taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul,c]
    ring
  rw [h]
  exact polynomial a c

def maj : ℝ := ((Nat.factorial 16):ℝ) * 5000 * 2^16

theorem remainder {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 16 f)
    (hb : ∀ y ∈ Icc a (a+1/64), ‖iteratedDeriv 16 f y‖ ≤ maj)
    {x : ℝ} (hx : x ∈ Icc a (a+1/64)) :
    |f x - approx f a x| ≤ 1/10^19 := by
  have h : ∀ y ∈ Icc a (a+1/64), ‖iteratedDerivWithin 16 f (Icc a (a+1/64)) y‖ ≤ maj := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      (hf.contDiffAt.of_le (by norm_num)) hy]
    exact hb y hy
  have hi := taylor_mean_remainder_bound (n:=15) (hf.contDiffOn.of_le (by norm_num)) hx h
  rw [Real.norm_eq_abs] at hi
  refine hi.trans ?_
  have he : x-a ≤ 1/64 := by linarith [hx.2]
  have hu := pow_le_pow_left₀ (sub_nonneg.mpr hx.1) he 16
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ maj by unfold maj; positivity)
  exact (div_le_div_of_nonneg_right hv (by positivity)).trans (by norm_num [maj,Nat.factorial])

theorem panel_error {a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 16 f)
    (hb : ∀ y ∈ Icc a (a+1/64), ‖iteratedDeriv 16 f y‖ ≤ maj) :
    |(∫ x in a..a+1/64, f x) - evaluate a f| ≤ 2/10^19 := by
  let p := approx f a
  have hp : Continuous p := by
    change Continuous (fun x => approx f a x)
    simp only [approx,taylor_within_apply,smul_eq_mul]
    fun_prop
  have hle : a ≤ a+1/64 := by linarith
  have hi : |(∫ x in a..a+1/64, f x) - evaluate a p| ≤ 1/10^19 := by
    rw [show evaluate a p = ∫ x in a..a+1/64, p x from (exact_approx a f).symm,
      ← intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
        (hp.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(1:ℝ)/10^19) ?_).trans ?_
    · intro x hx
      rw [uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs]
      exact remainder hf hb (Ioc_subset_Icc_self hx)
    · rw [add_sub_cancel_left,abs_of_pos (by norm_num : (0:ℝ)<1/64)]
      norm_num
  have he : |evaluate a p - evaluate a f| ≤ 1/10^19 := by
    unfold evaluate
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range 16, |weight j| * (1/10^19) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← mul_sub, abs_mul,abs_sub_comm]
        have hj' : (j:ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact mul_le_mul_of_nonneg_left (remainder hf hb (x:=a+j/960)
          ⟨le_add_of_nonneg_right (by positivity), by linarith⟩) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        simpa using mul_le_mul_of_nonneg_right total_variation
          (by norm_num : (0:ℝ) ≤ 1/10^19)
  exact (abs_sub_le _ (evaluate a p) _).trans ((add_le_add hi he).trans (by norm_num))

theorem composite_error {f : ℝ → ℝ} (hf : ContDiff ℝ 16 f)
    (hb : ∀ y ∈ Icc (0:ℝ) 4, ‖iteratedDeriv 16 f y‖ ≤ maj) :
    |(∫ x in (0:ℝ)..4, f x) -
      ∑ i ∈ Finset.range 256, evaluate (i/64) f| ≤ 1/10^15 := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun i : ℕ => (i:ℝ)/64) (f:=f) (μ:=volume) (n:=256)
    (fun _ _ => hf.continuous.intervalIntegrable _ _)
  simp only [Nat.cast_zero,zero_div,Nat.cast_ofNat,show (256:ℝ)/64 = 4 by norm_num] at he
  rw [← he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range 256, (2:ℝ)/10^19 := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Nat.cast_add,Nat.cast_one,add_div]
      refine panel_error hf fun y hy => hb y ⟨le_trans (by positivity) hy.1, ?_⟩
      have hi' : (i:ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      linarith [hy.2]
    _ ≤ _ := by norm_num

theorem iterated_real {g : ℂ → ℂ} (hg : ContDiff ℂ ∞ g) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (g x).re) =
      fun x : ℝ => (iteratedDeriv k g x).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact (hg.differentiable_iteratedDeriv k (by simp) (x:ℂ)).hasDerivAt.real_of_complex.deriv

#print axioms moments
#print axioms total_variation
#print axioms monomial
#print axioms polynomial
#print axioms exact_approx
#print axioms remainder
#print axioms panel_error
#print axioms composite_error
#print axioms iterated_real
end
end OrbThetaComplete.Panel

-- Growth.txt
/-! Elementary representation bounds and the logarithmic derivative in Appendix B. -/

namespace OrbThetaComplete
open Finset Set Filter Topology
set_option maxHeartbeats 750000

/-- For n ≤ 24 the same fixed rectangle as in the quadrature certificate
suffices. At larger n this square also contains the complete level set. -/
def radius (n : ℕ) : ℤ := if n ≤ 24 then 6 else n

def reps (q : ℤ → ℤ → ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  let g := Finset.Icc (-radius n) (radius n)
  (g ×ˢ g).filter fun p => q p.1 p.2 = n

theorem mem_reps {q : ℤ → ℤ → ℤ} (hq : q = q₀ ∨ q = q₁)
    {x y : ℤ} {n : ℕ} : (x,y) ∈ reps q n ↔ q x y = n := by
  simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  unfold radius
  split
  · have hs : q₀ x y ≤ 24 ∨ q₁ x y ≤ 24 := by
      rcases hq with rfl|rfl <;> omega
    obtain ⟨a,b,c,d⟩ := search_complete x y hs
    exact ⟨⟨a,b⟩,c,d⟩
  · have hs : x*x + y*y ≤ 2*(n:ℤ) := by
      obtain ⟨h0,h1⟩ := forms_bound x y
      rcases hq with rfl|rfl <;> omega
    have aux (z : ℤ) (hz : z*z ≤ 2*(n:ℤ)) : -(n:ℤ) ≤ z ∧ z ≤ n := by
      constructor
      · by_contra! ht
        have : z ≤ -(n:ℤ)-1 := by omega
        nlinarith
      · by_contra! ht
        have : z ≥ (n:ℤ)+1 := by omega
        nlinarith
    exact ⟨aux x (by nlinarith), aux y (by nlinarith)⟩

def rows (n : ℕ) : ℤ × ℤ :=
  let r : ℤ := (reps q₀ n).card
  let s : ℤ := (reps q₁ n).card
  (r + 2*s, r-s)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem initial_rows : ∀ i : Fin 24,
    rows (i.val+1) = coeffs ((i.val:ℤ)+1) ∧
    (rows (i.val+1)).1 ≤ 2*((i.val:ℤ)+1) := by
  decide +kernel

/-- Encode by y and the sign of the square root in the completed square.
For n ≥ 25, every such y lies in the interval |6y| ≤ n - 3. -/
theorem card_large {n : ℕ} (hn : 25 ≤ n) {q : ℤ → ℤ → ℤ} {a b : ℤ}
    (ha : 0 < a) (hb : b ≤ 8) (hq : q = q₀ ∨ q = q₁)
    (he : ∀ x y, (a*x+y)^2 + 23*y^2 = b*q x y) :
    (reps q n).card ≤ 2 * (2*((n-3)/6) + 1) := by
  let B := ((n:ℤ)-3)/6
  let enc := fun p : ℤ × ℤ => (p.2, decide (0 ≤ a*p.1+p.2))
  have bound {x y : ℤ} (h : (x,y) ∈ reps q n) : -B ≤ y ∧ y ≤ B := by
    have hy : 23*y^2 ≤ 8*(n:ℤ) := by
      have hv := he x y
      rw [(mem_reps hq).mp h] at hv
      nlinarith [sq_nonneg (a*x+y), mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg n)]
    have h25 : (25:ℤ) ≤ n := by omega
    have hu : (6*y)^2 ≤ ((n:ℤ)-3)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h25) (sub_nonneg.mpr h25)]
    unfold B
    constructor
    · by_contra! h'
      have : 6*y < -((n:ℤ)-3) := by omega
      nlinarith
    · by_contra! h'
      have : 6*y > (n:ℤ)-3 := by omega
      nlinarith
  have ht : (reps q n).card ≤ ((Finset.Icc (-B) B) ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn enc
    · rintro ⟨x,y⟩ h
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (bound h),Finset.mem_univ _⟩
    · rintro ⟨x,y⟩ h ⟨u,v⟩ k hxy
      simp only [enc,Prod.mk.injEq,decide_eq_decide] at hxy
      obtain ⟨hy,hs⟩ := hxy
      subst v
      have hx := he x y
      have hu := he u y
      rw [(mem_reps hq).mp h] at hx
      rw [(mem_reps hq).mp k] at hu
      have hsquare : (a*x+y)^2 = (a*u+y)^2 := by linarith
      have heq : a*x+y = a*u+y := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h'|h'
        · exact h'
        · omega
      exact Prod.ext (mul_left_cancel₀ ha.ne' (add_right_cancel heq)) rfl
  rw [Finset.card_product,Int.card_Icc,show (Finset.univ : Finset Bool).card = 2 by decide] at ht
  unfold B at ht
  omega

theorem rows_bound (n : ℕ) (hn : 1 ≤ n) :
    |(rows n).1| ≤ 2*(n:ℤ) ∧ |(rows n).2| ≤ 2*(n:ℤ) := by
  have h : (rows n).1 ≤ 2*(n:ℤ) := by
    by_cases h : n ≤ 24
    · have hi := (initial_rows ⟨n-1,by omega⟩).2
      simp only [Nat.sub_add_cancel hn] at hi
      omega
    · have h₀ := card_large (n:=n) (by omega) (a:=2) (b:=4) (by decide) (by decide)
        (Or.inl (rfl : q₀ = q₀)) (by intros; unfold q₀; ring)
      have h₁ := card_large (n:=n) (by omega) (a:=4) (b:=8) (by decide) (by decide)
        (Or.inr (rfl : q₁ = q₁)) (by intros; unfold q₁; ring)
      simp only [rows]
      omega
  simp only [rows,abs_le] at h ⊢
  omega

#print axioms mem_reps
#print axioms initial_rows
#print axioms card_large
#print axioms rows_bound
end OrbThetaComplete

-- Factor.txt
namespace OrbThetaComplete
open Set Filter Topology
noncomputable section

/-- The combination in (primary) interpreted as a punctured germ. -/
def primary (F K : ℂ → ℂ) (w : ℂ) := -(3/2)*logDeriv F w + (1/2)*logDeriv K w

theorem orderrow_at {F D K : ℂ → ℂ} {w : ℂ}
    (hc : K =ᶠ[𝓝 w] fun v => F v * D v ^ 2)
    (hf : DifferentiableAt ℂ F w) (hd : DifferentiableAt ℂ D w)
    (hfw : F w ≠ 0) (hdw : D w ≠ 0) :
    primary F K w = logDeriv D w - logDeriv F w := by
  unfold primary
  rw [(logDeriv_congr_nhds hc).eq_of_nhds,
    logDeriv_fun_mul (f:=F) (g:=fun v => D v ^ 2) w hfw (pow_ne_zero 2 hdw)
      hf (hd.pow 2), logDeriv_fun_pow hd]
  ring

theorem orderrow_local {F D K : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hc : K =ᶠ[𝓝 z] fun v => F v * D v ^ 2)
    (hf : AnalyticAt ℂ F z) (hd : AnalyticAt ℂ D z)
    (hdz : D z ≠ 0) (ho : analyticOrderAt F z = (n:ℕ∞)) :
    ∀ᶠ w in 𝓝[≠] z, primary F K w = logDeriv D w - logDeriv F w := by
  obtain ⟨g,hg,hg₀,he⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  simp only [smul_eq_mul] at he
  filter_upwards [self_mem_nhdsWithin, hc.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds,
    hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hd.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hd.continuousAt.eventually_ne hdz).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg₀).filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with w hw hc' hf' hd' hDw hgw hFw
  have hn : w-z ≠ 0 := sub_ne_zero.mpr hw
  have hF : F w ≠ 0 := by rw [hFw]; exact mul_ne_zero (pow_ne_zero n hn) hgw
  exact orderrow_at hc' hf'.differentiableAt hd'.differentiableAt hF hDw

/-- With the discriminant −23 factorization, the pole conclusion now refers
directly to the quadratic/sextic derivative in the paper. -/
theorem primary_transfer {F D K : ℂ → ℂ} {f d : ℝ → ℝ}
    (hF : Reading F f) (hD : Reading D d) (h : Input f d)
    (fac : ∀ t ∈ Ioo left right, K =ᶠ[𝓝 (axis t)] fun v => F v * D v ^ 2) :
    (∃ t ∈ Ioo left right, F (axis t) = 0 ∧ D (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt F (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t), primary F K w = -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, F (axis t) ≠ 0 ∧ D (axis t) ≠ 0) := by
  obtain ⟨⟨t,ht,hfz,hdz,n,hn,hpos,ho,R,hr,hpole⟩,hh⟩ := theta_transfer hF hD h
  have hi : t ∈ Ioo (2:ℝ) 9 := by
    norm_num [left,right,Set.mem_Ioo] at ht
    constructor <;> linarith
  refine ⟨⟨t,ht,hfz,hdz,n,hn,hpos,ho,R,hr,?_⟩,hh⟩
  filter_upwards [orderrow_local (fac t ht) (hF.analytic t hi) (hD.analytic t hi) hdz ho,
    hpole] with w hw hw'
  exact hw.trans hw'

#print axioms orderrow_at
#print axioms orderrow_local
#print axioms primary_transfer
end
end OrbThetaComplete

-- Variable-link.txt
namespace OrbThetaComplete
open Real Set MeasureTheory
open scoped Interval

/-- Substitution for any one of the 24 summands on the compact remainder. -/
theorem compact_substitution (t b c : ℝ) :
    (∫ y in (1:ℝ)..exp 4, wave t y * c * exp (b*y)) =
    ∫ x in (0:ℝ)..4, exp (x/2)*Real.cos (t*x)*(c*exp (b*exp x)) := by
  let g := fun y => wave t y * c * exp (b*y)
  have hg : ContinuousOn g (exp '' [[(0:ℝ), 4]]) := by
    rintro _ ⟨x,_,rfl⟩
    have hp := exp_pos x
    apply ContinuousAt.continuousWithinAt
    unfold g wave
    have hz := (Real.sqrt_pos.mpr hp).ne'
    have ht := hp.ne'
    fun_prop (disch := assumption)
  have he := intervalIntegral.integral_comp_mul_deriv' (a:=(0:ℝ)) (b:=4)
    (f:=exp) (f':=exp) (g:=g) (fun x _ => Real.hasDerivAt_exp x) continuous_exp.continuousOn hg
  rw [Real.exp_zero] at he
  change (∫ y in (1:ℝ)..exp 4, g y) = _
  rw [← he]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply,g,wave,Real.log_exp,Real.exp_half]
  have hp : 0 < √(exp x) := by positivity
  field_simp
  ring_nf
  simp [Real.sq_sqrt (Real.exp_pos x).le]
#print axioms compact_substitution
end OrbThetaComplete

-- Compact.txt
namespace OrbThetaComplete
open Real Set MeasureTheory
noncomputable section

def coefficient (A : ℤ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if A = 3 then (rows n).1 else (rows n).2

theorem coeff_growth (A : ℤ) (n : ℕ) : |coefficient A n| ≤ 2*n := by
  by_cases hn : n = 0
  · simp [coefficient,hn]
  obtain ⟨hf,hd⟩ := rows_bound n (Nat.one_le_iff_ne_zero.mpr hn)
  simp only [coefficient,ite_eq_right hn]
  split
  · exact_mod_cast hf
  · exact_mod_cast hd

def sampleReading (A : ℤ) := readingIntegral alpha A (coefficient A)

theorem sample_motion {A : ℤ} (hA : |A| ≤ 3) : Motion (sampleReading A) := by
  intro t ht
  have ha : 0 < alpha := by linarith [alpha_gt]
  obtain ⟨hd, hb⟩ := folded_motion ha (by exact_mod_cast hA : |(A:ℝ)| ≤ 3)
    (by linarith [ht.1] : 0 < t) (c:=coefficient A) (fun n _ => coeff_growth A n)
  exact ⟨hd, hb.trans ((motion_majorant ht.1).le.trans (by norm_num))⟩

def compact (t : ℝ) (A : ℤ) (x : ℝ) :=
  exp (x/2) * Real.cos (t*x) * ∑ k ∈ Finset.range 24,
    coefficient A (1+k) * exp ((-alpha*(1+(k:ℝ)))*exp x)

theorem compact_eq (t A : ℤ) : compact (t/10^8) A = Quad.integrand t A := by
  funext x
  unfold compact Quad.integrand
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := (initial_rows ⟨k,Finset.mem_range.mp hk⟩).1
  dsimp only at hk' ⊢
  rw [coefficient, ite_eq_right (by omega : 1+k ≠ 0), Nat.add_comm 1 k, hk']
  push_cast
  rw [add_comm (k:ℝ)]


theorem compact_tail (A : ℤ) (t : ℝ) :
    |sampleReading A t - ((∫ x in (0:ℝ)..4, compact t A x) - A/2/(t^2+1/4))| ≤
      3/10^14 + 1/10^29 := by
  have h := folded_truncation (a:=alpha) (by linarith [alpha_gt]) t
    (c:=coefficient A) (fun n _ => coeff_growth A n)
  simp_rw [compact_substitution] at h
  unfold sampleReading readingIntegral compact
  rw [sub_sub_sub_cancel_right]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · exact h.trans (add_le_add coefficient_tail.le height_tail.le)
  · exact fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _

theorem compact_re (A : ℤ) (t : ℝ) :
    compact t A = fun x : ℝ => (trunc (coefficient A) t x).re := by
  funext x
  have he : (compact t A x:ℂ) = trunc (coefficient A) t x := by
    unfold compact trunc
    rw [Finset.sum_range_succ' _ 24]
    simp only [Nat.cast_zero,show coefficient A 0 = 0 by simp [coefficient],
      Complex.ofReal_zero,zero_mul,add_zero]
    push_cast
    apply congrArg (fun q : ℂ => Complex.exp ((x:ℂ)/2) * Complex.cos ((t:ℂ)*x) * q)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm 1 k]
    apply congrArg (fun z : ℂ => (coefficient A (k+1):ℂ) * Complex.exp z)
    ring
  rw [← he,Complex.ofReal_re]

#print axioms coeff_growth
#print axioms sample_motion
#print axioms compact_eq
#print axioms compact_tail
#print axioms compact_re
end
end OrbThetaComplete

-- Mellin.txt
namespace OrbThetaComplete
open MeasureTheory Set
noncomputable section

def thetaSeries (a : ℝ) (c : ℕ → ℝ) (y : ℝ) :=
  ∑' k : ℕ, c (1+k) * Real.exp ((-a*(1+(k:ℝ)))*y)

def foldedMellin (a A : ℝ) (c : ℕ → ℝ) (s : ℂ) :=
  (1/2:ℂ) * (∫ y in Ioi (1:ℝ), (thetaSeries a c y:ℂ) *
    ((y:ℂ)^s + (y:ℂ)^((1:ℂ)-s)) / y) +
    A/2 * (1/(s-1)-1/s)

/-- Combining the two powers at the conjugate points of the line. -/
theorem axis_wave (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ((y:ℂ)^axis t + (y:ℂ)^((1:ℂ)-axis t)) / (2*y) = (wave t y:ℂ) := by
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hs : (↑(Real.sqrt y):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  have hsq : (↑(Real.sqrt y):ℂ)^2 = y := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hy.le]
  have hr : Complex.exp (Complex.log y / 2) = Real.sqrt y := by
    rw [← Complex.ofReal_log hy.le, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_div, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log hy]
  rw [Complex.cpow_def_of_ne_zero hy',Complex.cpow_def_of_ne_zero hy',
    show Complex.log y * axis t = Complex.log y / 2 + (t*Complex.log y)*Complex.I by
      unfold axis; ring,
    show Complex.log y * (1-axis t) = Complex.log y / 2 + -(t*Complex.log y)*Complex.I by
      unfold axis; ring,
    Complex.exp_add,Complex.exp_add,hr]
  simp only [wave,Complex.ofReal_div,Complex.ofReal_cos,Complex.ofReal_mul,
    Complex.ofReal_log hy.le,Complex.cos]
  field_simp
  ring_nf
  rw [hsq]
  ring

theorem axis_divisor (t A : ℝ) :
    (A:ℂ)/2 * (1/(axis t-1)-1/axis t) = -(↑(A/2/(t^2+1/4):ℝ):ℂ) := by
  have he : axis t * (axis t - 1) = -((t:ℂ)^2 + 1/4) := by
    unfold axis
    linear_combination (t:ℂ)^2 * Complex.I_sq
  have hs : (t:ℂ)^2+1/4 ≠ 0 := by
    have hn := Complex.ofReal_ne_zero.mpr (by positivity : t^2 + (1:ℝ)/4 ≠ 0)
    push_cast at hn
    exact hn
  have hk : axis t * (axis t - 1) ≠ 0 := by rw [he]; exact neg_ne_zero.mpr hs
  have ha := left_ne_zero_of_mul hk
  have hb := right_ne_zero_of_mul hk
  push_cast
  rw [div_sub_div _ _ hb ha]
  rw [mul_comm (axis t - 1) (axis t),he,div_neg_eq_neg_div]
  ring

theorem folded_identity (a A t : ℝ) (c : ℕ → ℝ) :
    foldedMellin a A c (axis t) = (readingIntegral a A c t:ℂ) := by
  unfold foldedMellin readingIntegral foldedTail
  rw [axis_divisor,Complex.ofReal_sub, ← sub_eq_add_neg,← integral_const_mul,
    ← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hp : 0 < y := lt_trans zero_lt_one hy
  have h : (∑' k : ℕ, wave t y * c (1+k) * Real.exp ((-a*((↑(1:ℕ):ℝ)+k))*y)) =
      wave t y * thetaSeries a c y := by
    unfold thetaSeries
    rw [← tsum_mul_left]
    simp only [Nat.cast_one,mul_assoc]
  dsimp only
  rw [h,Complex.ofReal_mul,← axis_wave t hp]
  ring

/-- The desired reading from the complex folded identity before taking the
real critical line. The completed L-function remains an explicit input. -/
theorem reading_of_mellin {F : ℂ → ℂ} {A : ℝ} {c : ℕ → ℝ}
    (hf : ∀ t ∈ Ioo (2:ℝ) 9, AnalyticAt ℂ F (axis t))
    (he : ∀ t ∈ Ioo (2:ℝ) 9, completion (axis t) * F (axis t) =
      foldedMellin alpha A c (axis t)) :
    Reading F (readingIntegral alpha A c) :=
  ⟨hf,fun t ht => (folded_identity _ _ _ _).symm.trans (he t ht).symm⟩

#print axioms axis_wave
#print axioms axis_divisor
#print axioms folded_identity
#print axioms reading_of_mellin
end
end OrbThetaComplete

-- Decay.txt
namespace OrbThetaComplete
open Real Filter Topology Set MeasureTheory Asymptotics
noncomputable section

def spike (c : ℕ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  c (1+k) * exp ((-alpha*(1+(k:ℝ)))*y)

def cutoff (c : ℕ → ℝ) : ℝ → ℂ := (Ioi (1:ℝ)).indicator fun y => (thetaSeries alpha c y:ℂ)

variable {c : ℕ → ℝ} (hc : ∀ n ≥ 1, |c n| ≤ 2*n)
include hc

theorem spike_majorant (k : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖spike c k y‖ ≤ 2 * exp (-alpha*y) * (3/5)^k := by
  have ha : 0 < alpha := by linarith [alpha_gt]
  have hq : 2 * exp (-alpha * y) ≤ 3/5 := by
    have hh := Real.exp_le_exp.mpr (show -alpha*y ≤ -alpha by nlinarith)
    linarith [small_exp]
  have hk : |c (1+k)| ≤ 2*(2:ℝ)^k := by
    refine (hc (1+k) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hh : k < 2^k := Nat.lt_two_pow_self
    exact_mod_cast (show 1+k ≤ (2:ℕ)^k by omega)
  simp only [spike,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [show -alpha*(1+(k:ℝ))*y = -alpha*y+(-alpha*y)*k by ring,
    Real.exp_add,Real.exp_mul_natCast]
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans (by
    rw [show 2 * 2^(k:ℕ) * (exp (-alpha*y)*exp (-alpha*y)^k) =
      2*exp (-alpha*y)*(2*exp (-alpha*y))^k by rw [mul_pow]; ring]
    gcongr)

theorem series_decay {y : ℝ} (hy : 1 ≤ y) :
    ‖thetaSeries alpha c y‖ ≤ 5 * exp (-alpha*y) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/5)
    (by norm_num : (3:ℝ)/5<1)).mul_left (2 * exp (-alpha*y))
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (spike c k y))
    (fun k => spike_majorant hc k hy) h.summable
  change ‖∑' k, spike c k y‖ ≤ _
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (fun k => spike_majorant hc k hy) h.summable).trans ?_)
  rw [h.tsum_eq]
  norm_num
  linarith

theorem series_int : LocallyIntegrableOn (cutoff c) (Ioi 0) := by
  have ha : 0 < alpha := by linarith [alpha_gt]
  have ht : ContinuousOn (thetaSeries alpha c) (Ioi 1) := by
    have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/5)
      (by norm_num : (3:ℝ)/5<1)).mul_left 2
    refine continuousOn_tsum (f:=spike c) (fun i => by unfold spike; fun_prop) hs ?_
    intro k y hy
    have hy' : 1 ≤ y := le_of_lt hy
    have hle : exp (-alpha*y) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    exact (spike_majorant hc k hy').trans (by
      rw [show 2 * ((3:ℝ)/5)^k = 2*1*((3:ℝ)/5)^k by ring]
      gcongr)
  have hi : IntegrableOn (fun y => (thetaSeries alpha c y:ℂ)) (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 1).const_mul (5:ℝ)).mono'
      (Complex.continuous_ofReal.comp_continuousOn ht |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Complex.norm_real]
    exact series_decay hc (le_of_lt hy)
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr hi).locallyIntegrable.locallyIntegrableOn _

theorem cutoff_top : cutoff c =O[atTop] fun t => exp (-alpha*t) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
  rw [cutoff,Set.indicator_of_mem (show y ∈ Ioi 1 from hy),Complex.norm_real,
    Real.norm_eq_abs (exp _), abs_of_pos (Real.exp_pos _)]
  exact series_decay hc hy.le

omit hc in
theorem cutoff_bottom (c : ℕ → ℝ) (b : ℝ) :
    cutoff c =O[𝓝[>] (0:ℝ)] fun y => y^(-b) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with y hy
  rw [cutoff,Set.indicator_of_notMem (show y ∉ Ioi 1 from not_lt.mpr (le_of_lt hy)),
    norm_zero, zero_mul]

theorem mellin_entire : Differentiable ℂ (mellin (cutoff c)) :=
  fun s => mellin_differentiableAt_of_isBigO_rpow_exp (by linarith [alpha_gt] : 0<alpha)
    (series_int hc) (cutoff_top hc) (cutoff_bottom c (s.re-1)) (by linarith)

theorem mellin_int (s : ℂ) : MellinConvergent (cutoff c) s :=
  mellinConvergent_of_isBigO_rpow_exp (by linarith [alpha_gt] : 0<alpha)
    (series_int hc) (cutoff_top hc) (cutoff_bottom c (s.re-1)) (by linarith)

#print axioms spike_majorant
#print axioms series_decay
#print axioms series_int
#print axioms cutoff_top
#print axioms cutoff_bottom
#print axioms mellin_entire
#print axioms mellin_int
end
end OrbThetaComplete

-- Entire.txt
namespace OrbThetaComplete
open Filter Topology Set MeasureTheory
noncomputable section

theorem folded_mellin_eq {c : ℕ → ℝ} (hc : ∀ n ≥ 1, |c n| ≤ 2*n)
    (A : ℝ) (s : ℂ) :
    foldedMellin alpha A c s =
      1/2 * (mellin (cutoff c) s + mellin (cutoff c) (1-s)) +
      A/2 * (1/(s-1)-1/s) := by
  unfold foldedMellin mellin
  rw [← integral_add (mellin_int hc s) (mellin_int hc (1-s))]
  congr 2
  let g := fun y : ℝ => (thetaSeries alpha c y:ℂ) *
    ((y:ℂ)^s + (y:ℂ)^((1:ℂ)-s)) / y
  have he : (∫ y in Ioi (1:ℝ), g y) =
      ∫ y in Ioi (0:ℝ), (Ioi (1:ℝ)).indicator g y := by
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]
  rw [he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  by_cases h : y ∈ Ioi (1:ℝ)
  · have hn := Complex.ofReal_ne_zero.mpr (show y ≠ 0 from ne_of_gt hy)
    simp only [cutoff,Set.indicator_of_mem h,smul_eq_mul,
      Complex.cpow_sub s 1 hn,Complex.cpow_sub (1-s) 1 hn,Complex.cpow_one]
    unfold g
    ring
  · simp [cutoff,Set.indicator_of_notMem h]

theorem folded_analytic {c : ℕ → ℝ} (hc : ∀ n ≥ 1, |c n| ≤ 2*n)
    (A : ℝ) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    AnalyticAt ℂ (foldedMellin alpha A c) z := by
  have hf := mellin_entire hc
  rw [show foldedMellin alpha A c = _ from funext (folded_mellin_eq hc A)]
  have hd : Differentiable ℂ (fun s : ℂ => mellin (cutoff c) (1-s)) :=
    hf.comp ((differentiable_const (1:ℂ)).sub differentiable_id)
  exact (analyticAt_const.mul ((hf.analyticAt z).add (hd.analyticAt z))).add
    (analyticAt_const.mul ((analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr h1)).sub (analyticAt_const.div analyticAt_id h0)))

/-- Canonical analytic factors specified by the two folded theta integrals.
Identifying them with arithmetic L-functions is a separate step. -/
def analyticRow (A : ℤ) (s : ℂ) :=
  foldedMellin alpha A (coefficient A) s / completion s

theorem analytic_reading (A : ℤ) : Reading (analyticRow A) (sampleReading A) := by
  constructor
  · intro t _
    have ht : (axis t).re = 1/2 := by norm_num [axis,Complex.div_re]
    have h0 : axis t ≠ 0 := by intro h; rw [h,Complex.zero_re] at ht; norm_num at ht
    have h1 : axis t ≠ 1 := by intro h; rw [h,Complex.one_re] at ht; norm_num at ht
    exact (folded_analytic (fun n _ => coeff_growth A n) A h0 h1).div
      (completion_unit t).1 (completion_unit t).2
  · intro t _
    unfold analyticRow sampleReading
    rw [mul_div_cancel₀ _ (completion_unit t).2]
    exact (folded_identity _ _ _ _).symm

#print axioms folded_mellin_eq
#print axioms folded_analytic
#print axioms analytic_reading
end
end OrbThetaComplete

-- Regroup.txt
namespace OrbThetaComplete
noncomputable section
open Real
/-- Same convention as FieldTarget.classThetaStar in Discriminant23ThetaEnvelope. -/
def lattice (Q : ℤ → ℤ → ℤ) (q : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, if p = (0,0) then 0 else q ^ (Q p.1 p.2).toNat

def repCount (Q : ℤ → ℤ → ℤ) (n : ℕ) : ℝ := (reps Q n).card

theorem count_growth {Q : ℤ → ℤ → ℤ} (hq : Q = q₀ ∨ Q = q₁)
    (n : ℕ) (hn : 1 ≤ n) : |repCount Q n| ≤ 2*n := by
  have h := (abs_le.mp (rows_bound n hn).1).2
  simp only [rows] at h
  rw [repCount,abs_of_nonneg (Nat.cast_nonneg _)]
  have hh : ((reps Q n).card:ℤ) ≤ 2*n := by rcases hq with rfl|rfl <;> omega
  exact_mod_cast hh


def levelTerm (Q : ℤ → ℤ → ℤ) (u : ℝ) (z : ℕ × (ℤ × ℤ)) : ℝ :=
  if z.2 ∈ reps Q (1+z.1) then u^(1+z.1) else 0

variable {Q : ℤ → ℤ → ℤ} {y : ℝ}
set_option maxHeartbeats 800000
theorem level_row (Q : ℤ → ℤ → ℤ) (y : ℝ) (k : ℕ) : (∑' p : ℤ × ℤ, levelTerm Q (exp (-alpha*y)) (k,p)) = spike (repCount Q) k y := by
  let u := exp (-alpha*y)
  unfold levelTerm
  rw [tsum_eq_sum (s:=reps Q (1+k)) (fun p hp => ite_eq_right hp)]
  have he : u^(1+k) = exp ((-alpha*(1+(k:ℝ)))*y) := by
    unfold u
    rw [← exp_mul_natCast,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  calc
    _ = ∑ _p ∈ reps Q (1+k), u^(1+k) := Finset.sum_congr rfl fun p hp => ite_eq_left hp
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,he]; rfl

theorem level_sum (hq : Q = q₀ ∨ Q = q₁) (hy : 1 ≤ y) : Summable (levelTerm Q (exp (-alpha*y))) := by
  refine (summable_prod_of_nonneg (f:=levelTerm Q (exp (-alpha*y))) ?_).mpr ⟨?_,?_⟩
  · intro z
    simp only [levelTerm,Pi.zero_apply]
    split <;> positivity
  · intro k
    exact summable_of_ne_finset_zero (s:=reps Q (1+k)) fun p hp => ite_eq_right hp
  · simp_rw [level_row]
    exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/5)
      (by norm_num : (3:ℝ)/5<1)).mul_left (2*exp (-alpha*y))).of_norm_bounded
      (fun k => spike_majorant (count_growth hq) k hy)

theorem level_point (hq : Q = q₀ ∨ Q = q₁) (u : ℝ) (p : ℤ × ℤ) : (∑' k, levelTerm Q u (k,p)) =
    if p = (0,0) then 0 else u ^ (Q p.1 p.2).toNat := by
  obtain ⟨x,z⟩ := p
  by_cases hz : (x,z) = (0,0)
  · rw [ite_eq_left hz,hz]
    have hh : (∑' k : ℕ, (0:ℝ)) = 0 := tsum_zero
    refine Eq.trans ?_ hh
    apply tsum_congr
    intro k
    simp only [levelTerm,mem_reps hq]
    rcases hq with rfl|rfl <;> simp [q₀,q₁] <;> omega
  · have hpos : 1 ≤ Q x z := by
      have h : x*x+z*z ≤ 2*Q x z := by
        rcases hq with rfl|rfl
        · exact (forms_bound _ _).1
        · exact (forms_bound _ _).2
      simp only [Prod.mk.injEq] at hz
      by_cases hx : x = 0
      · have hh : z ≠ 0 := by tauto
        nlinarith [sq_pos_of_ne_zero hh]
      · nlinarith [sq_pos_of_ne_zero hx]
    rw [ite_eq_right hz,tsum_eq_single ((Q x z).toNat-1)]
    · simp only [levelTerm,mem_reps hq]
      rw [ite_eq_left (by omega), show 1+((Q x z).toNat-1)=(Q x z).toNat by omega]
    · intro k hk
      simp only [levelTerm,mem_reps hq]
      rw [ite_eq_right (by omega)]

theorem regroup {Q : ℤ → ℤ → ℤ} (hq : Q = q₀ ∨ Q = q₁) {y : ℝ} (hy : 1 ≤ y) :
    lattice Q (exp (-alpha*y)) = thetaSeries alpha (repCount Q) y := by
  let g := levelTerm Q (exp (-alpha*y))
  have eq : (∑' k, ∑' p, g (k,p)) = ∑' p, ∑' k, g (k,p) := 
    (Summable.tsum_comm (f := fun k p => g (k,p)) (level_sum hq hy)).symm
  unfold lattice thetaSeries
  exact (tsum_congr (level_point hq (exp (-alpha*y)))).symm.trans
    (eq.symm.trans (tsum_congr (level_row Q y)))
#print axioms count_growth
#print axioms level_row
#print axioms level_sum
#print axioms level_point
#print axioms regroup
end
end OrbThetaComplete

-- Normalization.txt
namespace OrbThetaComplete
open Real MeasureTheory Set
noncomputable section

/-- At one complex place the earlier Dedekind gamma factor has the
extra factor two in Gammaℂ. -/
theorem gamma_normalization (s : ℂ) :
    (23:ℂ)^(s/2) * Complex.Gammaℂ s = 2 * completion s := by
  have hp : 0 < 2*π := by positivity
  have ha : 0 < alpha := by linarith [alpha_gt]
  have hlog : Complex.log (alpha:ℂ) = Complex.log (2*π) - Complex.log 23 / 2 := by
    rw [← Complex.ofReal_log ha.le]
    unfold alpha
    rw [Real.log_div hp.ne' (by positivity),Real.log_sqrt (by norm_num),
      Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_log hp.le,
      Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 23)]
    push_cast
    rfl
  have hpi : (2:ℂ) * π ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [completion,Complex.Gammaℂ_def,Complex.cpow_def_of_ne_zero (by norm_num : (23:ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero hpi,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), hlog,
    show (Complex.log (2*π)-Complex.log 23/2)*(-s) =
      Complex.log 23*(s/2)+Complex.log (2*π)*(-s) by ring,Complex.exp_add]
  ring

theorem repr_add (A : ℤ) {y : ℝ} (hy : 1 ≤ y) :
    thetaSeries alpha (coefficient A) y =
      lattice q₀ (exp (-alpha*y)) +
      (if A = 3 then 2 else -1) * lattice q₁ (exp (-alpha*y)) := by
  rw [regroup (Or.inl rfl) hy,regroup (Or.inr rfl) hy]
  have hs (q : ℤ → ℤ → ℤ) (hq : q = q₀ ∨ q = q₁) :
      Summable (fun k => spike (repCount q) k y) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/5)
      (by norm_num : (3:ℝ)/5<1)).mul_left (2*exp (-alpha*y))).of_norm_bounded
      (fun k => spike_majorant (count_growth hq) k hy)
  change _ = (∑' k, spike (repCount q₀) k y) +
    (if A=3 then 2 else -1)*(∑' k, spike (repCount q₁) k y)
  rw [← tsum_mul_left, ← (hs q₀ (Or.inl rfl)).tsum_add ((hs q₁ (Or.inr rfl)).mul_left _)]
  apply tsum_congr
  intro k
  simp only [spike,coefficient, ite_eq_right (by omega : 1+k ≠ 0),rows,repCount]
  split <;> push_cast <;> ring

/-- The earlier class kernel with the origin removed. -/
def latticeWeight (Q : ℤ → ℤ → ℤ) (s : ℂ) (y : ℝ) :=
  ((y:ℂ)^(s-1)+(y:ℂ)^(-s)) * (lattice Q (exp (-alpha*y)):ℂ)

def oldFold (Q : ℤ → ℤ → ℤ) (s : ℂ) :=
  ∫ y in Ioi 1, latticeWeight Q s y

theorem lattice_integrable {Q : ℤ → ℤ → ℤ} (hq : Q = q₀ ∨ Q = q₁) (s : ℂ) :
    IntegrableOn (latticeWeight Q s) (Ioi 1) := by
  have h1 := (mellin_int (count_growth hq) s)
  have h2 := (mellin_int (count_growth hq) (1-s))
  unfold MellinConvergent at h1 h2
  refine (((h1.add h2).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1)))).congr_fun
    (fun y hy => ?_) measurableSet_Ioi
  simp only [Pi.add_apply,cutoff,Set.indicator_of_mem hy,smul_eq_mul,latticeWeight,
    regroup hq (le_of_lt hy),show 1-s-1 = -s by ring,add_mul]

theorem folded_old (A : ℤ) (s : ℂ) :
    2*foldedMellin alpha A (coefficient A) s =
      oldFold q₀ s + (if A=3 then 2 else -1) * oldFold q₁ s +
      A * (1/(s-1)-1/s) := by
  unfold foldedMellin oldFold
  rw [← integral_const_mul (if A=3 then (2:ℂ) else -1),← integral_add (lattice_integrable (Or.inl rfl) s)
    ((lattice_integrable (Or.inr rfl) s).const_mul _)]
  rw [mul_add,← mul_assoc,show (2:ℂ)*(1/2)=1 by norm_num,one_mul]
  refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hp : 0 < y := lt_trans zero_lt_one hy
    have hn := Complex.ofReal_ne_zero.mpr hp.ne'
    dsimp only
    rw [repr_add A (le_of_lt hy), latticeWeight,latticeWeight,
      show -s = 1-s-1 by ring, Complex.cpow_sub (1-s) 1 hn,Complex.cpow_sub s 1 hn,
      Complex.cpow_one]
    split <;> push_cast <;> ring
  · push_cast; ring

#print axioms gamma_normalization
#print axioms repr_add
#print axioms lattice_integrable
#print axioms folded_old
end
end OrbThetaComplete

-- EndJoin.txt
namespace OrbThetaComplete
open MeasureTheory Set
open scoped ContDiff

theorem quadrature (t : ℝ) (A : ℤ) (ht : |t| ≤ 9) :
    |(∫ x in (0:ℝ)..4, compact t A x) -
      ∑ i ∈ Finset.range 256, Panel.evaluate (i/64) (compact t A)| ≤ 1/10^15 := by
  have hg : ContDiff ℂ ∞ (trunc (coefficient A) t) := by unfold trunc; fun_prop
  rw [compact_re]
  refine Panel.composite_error (hg.real_of_complex.of_le (by simp)) ?_
  intro y hy
  rw [Panel.iterated_real hg,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    (trunc_derivative hy ht (fun n _ => coeff_growth A n))

namespace Quad
set_option maxHeartbeats 1500000
theorem dot_rule (g : ℕ → ℝ) :
    dot weights ((List.range 16).map fun (j : ℕ) => 10^21 * g j) / (denominator:ℝ) =
      ∑ j ∈ Finset.range 16, Panel.weight j * g j := by
  rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
  norm_num [dot,weights,denominator,Panel.weight,Panel.wi,Finset.sum_range_succ]
  ring

theorem panel_sum (f : ℝ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range 16, Panel.weight j *
      ∑ i ∈ Finset.range n, f ((15*(i:ℝ)+(j:ℝ))/960)) =
    ∑ i ∈ Finset.range n, Panel.evaluate (i/64) f := by
  simp only [Panel.evaluate,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show (15*(i:ℝ)+j)/960 = i/64+j/960 by ring]

theorem dot_panels (t A : ℤ) :
    interpolant (panels t A) t A =
      (∑ i ∈ Finset.range 256, Panel.evaluate (i/64) (integrand t A)) -
        A/2/(((t:ℝ)/10^8)^2+1/4) := by
  unfold interpolant panels
  rw [dot_rule (fun j => ∑ i ∈ Finset.range 256, integrand t A ((15*(i:ℝ)+(j:ℝ))/960))]
  refine congrArg₂ (fun a b : ℝ => a - b) (panel_sum (integrand t A) 256) ?_
  · unfold correction divisor
    push_cast
    field_simp
    ring

theorem accurate {xs : List (List ℕ)} {t A : ℤ} (ht : |(t:ℝ)/10^8| ≤ 9)
    (hc : Close xs (panels t A)) : Accurate xs (sampleReading A) t A := by
  refine ⟨hc,?_⟩
  rw [dot_panels,← compact_eq]
  have hp := compact_tail A ((t:ℝ)/10^8)
  have hq := quadrature ((t:ℝ)/10^8) A ht
  let b := (∫ x in (0:ℝ)..4, compact ((t:ℝ)/10^8) A x) - A/2/(((t:ℝ)/10^8)^2+1/4)
  refine (abs_sub_le _ b _).trans ?_
  unfold b
  rw [sub_sub_sub_cancel_right]
  exact (add_le_add hp hq).trans (by norm_num)

end Quad
#print axioms quadrature
#print axioms Quad.dot_rule
#print axioms Quad.panel_sum
#print axioms Quad.dot_panels
#print axioms Quad.accurate
end OrbThetaComplete

-- EndResult.txt
namespace OrbThetaComplete
open Set Filter Topology
noncomputable section

/-- Node enclosures alone for the eight finite integer tables. -/
structure Nodes : Prop where
  fa : Quad.Close Quad.gridFA (Quad.panels 287133975 3)
  da : Quad.Close Quad.gridDA (Quad.panels 287133975 0)
  fb : Quad.Close Quad.gridFB (Quad.panels 287133995 3)
  db : Quad.Close Quad.gridDB (Quad.panels 287133995 0)
  f2 : Quad.Close Quad.gridFTwo (Quad.panels 574267970 3)
  d2 : Quad.Close Quad.gridDTwo (Quad.panels 574267970 0)
  f3 : Quad.Close Quad.gridFThree (Quad.panels 861401955 3)
  d3 : Quad.Close Quad.gridDThree (Quad.panels 861401955 0)

theorem Nodes.checked (h : Nodes) : Input (sampleReading 3) (sampleReading 0) :=
  Quad.to_input (sample_motion (by norm_num)) (sample_motion (by norm_num))
    (Quad.accurate (by norm_num) h.fa) (Quad.accurate (by norm_num) h.da)
    (Quad.accurate (by norm_num) h.fb) (Quad.accurate (by norm_num) h.db)
    (Quad.accurate (by norm_num) h.f2) (Quad.accurate (by norm_num) h.d2)
    (Quad.accurate (by norm_num) h.f3) (Quad.accurate (by norm_num) h.d3)

/-- For these explicit functions no analytic identity, local sign or zero
hypothesis enters. Only the eight finite transcendental enclosures remain. -/
theorem analytic_pole (h : Nodes) :
    (∃ t ∈ Ioo left right, analyticRow 3 (axis t) = 0 ∧ analyticRow 0 (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt (analyticRow 3) (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t), logDeriv (analyticRow 0) w - logDeriv (analyticRow 3) w =
          -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, analyticRow 3 (axis t) ≠ 0 ∧ analyticRow 0 (axis t) ≠ 0) :=
  theta_transfer (analytic_reading 3) (analytic_reading 0) h.checked

#print axioms Nodes.checked
#print axioms analytic_pole
end
end OrbThetaComplete

-- DigitLink.txt
namespace OrbThetaComplete.Quad
/-- Each word holds sixteen digits, earliest node first. -/
def block : ℕ → ℕ → (ℕ → ℝ) → Prop
  | 0,_,_ => True
  | n+1,u,x => |x 0 + 2*10^21 - ((u % 10^23:ℕ):ℝ)| ≤ 1 ∧
    block n (u/10^23) (fun k => x (k+1))

def blocks : List ℕ → (ℕ → ℝ) → Prop
  | [],_ => True
  | u::us,x => block 16 u x ∧ blocks us (fun k => x (16+k))

theorem join_digit {x y a b k : ℝ}
    (h : |x + k*2*10^21 - a| ≤ k) (hy : |y + 2*10^21 - b| ≤ 1) :
    |x + y + (k+1)*2*10^21 - (b+a)| ≤ k+1 := by
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp hy).1,(abs_le.mp hy).2])

#print axioms join_digit
theorem block_bound {n u : ℕ} {x : ℕ → ℝ} (h : block n u x) :
    |(∑ i ∈ Finset.range n, x i) + (n:ℝ)*2*10^21 - (digits n u:ℝ)| ≤ (n:ℝ) := by
  induction n generalizing u x with
  | zero => simp [digits]
  | succ n ih =>
    rw [block] at h
    have hi := ih h.2
    rw [Finset.sum_range_succ',digits]
    simp only [Nat.cast_add,Nat.cast_one]
    exact join_digit hi h.1

theorem blocks_bound {us : List ℕ} {x : ℕ → ℝ} (h : blocks us x) :
    |(∑ i ∈ Finset.range (16*us.length), x i) + (16*us.length:ℝ)*2*10^21 -
      ((us.map (digits 16)).sum:ℝ)| ≤ 16*(us.length:ℝ) := by
  induction us generalizing x with
  | nil => simp
  | cons u us ih =>
    rw [blocks] at h
    have hi := ih h.2
    have hu := block_bound h.1
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,Finset.sum_range_add,
      List.map_cons,List.sum_cons]
    simp only [Nat.cast_add,Nat.cast_one]
    norm_num only [Nat.cast_ofNat] at hu
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,
      (abs_le.mp hu).1,(abs_le.mp hu).2])

def cells (xs : List (List ℕ)) (t A : ℤ) : Prop :=
  ∀ j (hj : j < xs.length), blocks xs[j] fun i =>
    10^21 * integrand t A ((15*(i:ℝ)+(j:ℝ))/960)

theorem close_of_cells {xs : List (List ℕ)} {t A n : ℤ}
    (hc : check xs t A n = true) (hs : cells xs t A) :
    Close xs (panels t A) := by
  have hd : xs.length = 16 ∧ ∀ u ∈ xs, u.length = 16 := by
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
    exact hc.1.1
  rw [Close,List.forall₂_iff_get]
  refine ⟨by simp [panels,hd.1],?_⟩
  intro j hj hj'
  have he := blocks_bound (hs j hj)
  rw [hd.2 _ (List.getElem_mem hj)] at he
  simp only [panels,List.get_eq_getElem,List.getElem_map,List.getElem_range,
    column,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  norm_num only [Nat.cast_ofNat,show 16*(16:ℕ)=256 by decide] at he
  rw [Finset.mul_sum]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2])

#print axioms block_bound
#print axioms blocks_bound
#print axioms close_of_cells
end OrbThetaComplete.Quad

namespace OrbThetaComplete
structure Cells : Prop where
  fa : Quad.cells Quad.gridFA 287133975 3
  da : Quad.cells Quad.gridDA 287133975 0
  fb : Quad.cells Quad.gridFB 287133995 3
  db : Quad.cells Quad.gridDB 287133995 0
  ftwo : Quad.cells Quad.gridFTwo 574267970 3
  dtwo : Quad.cells Quad.gridDTwo 574267970 0
  fthree : Quad.cells Quad.gridFThree 861401955 3
  dthree : Quad.cells Quad.gridDThree 861401955 0

theorem Cells.nodes (h : Cells) : Nodes where
  fa := Quad.close_of_cells Quad.exactFA h.fa
  da := Quad.close_of_cells Quad.exactDA h.da
  fb := Quad.close_of_cells Quad.exactFB h.fb
  db := Quad.close_of_cells Quad.exactDB h.db
  f2 := Quad.close_of_cells Quad.exactFTwo h.ftwo
  d2 := Quad.close_of_cells Quad.exactDTwo h.dtwo
  f3 := Quad.close_of_cells Quad.exactFThree h.fthree
  d3 := Quad.close_of_cells Quad.exactDThree h.dthree

#print axioms Cells.nodes
end OrbThetaComplete

-- Adapter.txt
namespace OrbThetaComplete
open Set Filter Topology
noncomputable section

def oldGamma (w : ℂ) := (23:ℂ)^(w/2) * Complex.Gammaℂ w
def oldTotal (w : ℂ) := oldFold q₀ w + 2*oldFold q₁ w
def oldCharacter (w : ℂ) := oldFold q₀ w - oldFold q₁ w

/-- Normalizations from the historical completed-product statements.
The assumptions encode the three arithmetic identifications, with no
derivative, zero or sign hypotheses. -/
structure ArithmeticGerms (F D K : ℂ → ℂ) : Prop where
  base : ∀ t ∈ Ioo (2:ℝ) 9, ∀ᶠ w in 𝓝 (axis t),
    w*(1-w)*oldGamma w*F w = w*(1-w)*oldTotal w - 3
  character : ∀ t ∈ Ioo (2:ℝ) 9, ∀ᶠ w in 𝓝 (axis t),
    oldGamma w*D w = oldCharacter w
  sextic : ∀ t ∈ Ioo (2:ℝ) 9, ∀ᶠ w in 𝓝 (axis t),
    w*(1-w)*(oldGamma w)^3*K w = (w*(1-w)*oldTotal w - 3)*(oldCharacter w)^2

theorem germs {F D K : ℂ → ℂ} (h : ArithmeticGerms F D K) {t : ℝ}
    (ht : t ∈ Ioo (2:ℝ) 9) :
    ∀ᶠ w in 𝓝 (axis t),
       F w = analyticRow 3 w ∧ D w = analyticRow 0 w ∧ K w = F w * D w^2 := by
  have hr : (axis t).re = 1/2 := by norm_num [axis,Complex.div_re]
  have h0 : axis t ≠ 0 := by intro he; rw [he,Complex.zero_re] at hr; norm_num at hr
  have h1 : axis t ≠ 1 := by intro he; rw [he,Complex.one_re] at hr; norm_num at hr
  filter_upwards [h.base t ht,h.character t ht,h.sextic t ht,
    (completion_unit t).1.continuousAt.eventually_ne (completion_unit t).2,
    eventually_ne_nhds h0,eventually_ne_nhds h1] with w hf hd hk hu hw hv
  have hh : 1-w ≠ 0 := sub_ne_zero.mpr hv.symm
  have hh' : w-1 ≠ 0 := sub_ne_zero.mpr hv
  have ha : oldGamma w = 2 * completion w := gamma_normalization w
  have hg : oldGamma w ≠ 0 := by rw [ha]; exact mul_ne_zero (by norm_num) hu
  have hf' := folded_old 3 w
  have hd' := folded_old 0 w
  simp only [Int.cast_ofNat,Int.cast_zero,ite_true,show (0:ℤ) ≠ 3 by decide,
    ite_false,zero_mul,add_zero] at hf' hd'
  refine ⟨?_,?_,?_⟩
  · unfold analyticRow
    rw [eq_div_iff hu]
    push_cast
    apply mul_left_cancel₀ (show 2*w*(1-w) ≠ 0 by exact mul_ne_zero (mul_ne_zero (by norm_num) hw) hh)
    rw [ha,oldTotal] at hf
    have hr' : w*(1-w)*(1/(w-1)-1/w) = -1 := by field_simp; ring
    linear_combination hf - w*(1-w)*hf' - 3*hr'
  · unfold analyticRow
    rw [eq_div_iff hu]
    push_cast
    rw [ha,oldCharacter] at hd
    linear_combination hd/2 - hd'/2
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hw hh) (pow_ne_zero 3 hg))
    rw [hk,← hf,← hd]
    ring

theorem arithmetic_pole {F D K : ℂ → ℂ} (h : ArithmeticGerms F D K) (hn : Nodes) :
    (∃ t ∈ Ioo left right, F (axis t) = 0 ∧ D (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt F (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t), primary F K w = -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, F (axis t) ≠ 0 ∧ D (axis t) ≠ 0) := by
  have hF (t : ℝ) (ht : t ∈ Ioo (2:ℝ) 9) : F =ᶠ[𝓝 (axis t)] analyticRow 3 :=
    (germs h ht).mono fun _ hw => hw.1
  have hD (t : ℝ) (ht : t ∈ Ioo (2:ℝ) 9) : D =ᶠ[𝓝 (axis t)] analyticRow 0 :=
    (germs h ht).mono fun _ hw => hw.2.1
  refine primary_transfer ?_ ?_ hn.checked ?_
  · exact ⟨fun t ht => ((analytic_reading 3).analytic t ht).congr (hF t ht).symm,
      fun t ht => by rw [(hF t ht).eq_of_nhds]; exact (analytic_reading 3).completed t ht⟩
  · exact ⟨fun t ht => ((analytic_reading 0).analytic t ht).congr (hD t ht).symm,
      fun t ht => by rw [(hD t ht).eq_of_nhds]; exact (analytic_reading 0).completed t ht⟩
  · intro t ht
    have hi : t ∈ Ioo (2:ℝ) 9 := by
      norm_num [left,right,Set.mem_Ioo] at ht
      constructor <;> linarith
    exact (germs h hi).mono fun _ hw => hw.2.2

#print axioms germs
#print axioms arithmetic_pole
end
end OrbThetaComplete

-- HighNode.txt
namespace OrbThetaComplete
open Real

/-- All heights and both rows on the last sixteen panels. The scale 10^21
matches the packed digits. -/
theorem high_node (A : ℤ) (t : ℝ) {x : ℝ} (ha : 15/4 ≤ x) (hb : x ≤ 4) :
    |10^21 * compact t A x| ≤ 1/16 := by
  have hx : 42.4 ≤ exp x := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (exp_pos x).le
    have h : (42.4:ℝ)^4 ≤ (2.718:ℝ)^15 := by norm_num
    rw [← Real.exp_mul_natCast]
    exact h.trans ((lower 15).trans (Real.exp_le_exp.mpr (by push_cast; linarith)))
  have he : exp (-alpha * exp x) ≤ ((2.718:ℝ)^55)⁻¹ := by
    rw [neg_mul,Real.exp_neg]
    apply inv_anti₀ (by positivity)
    exact (lower 55).trans (Real.exp_le_exp.mpr (by push_cast; nlinarith [alpha_gt]))
  have hsm : exp (x/2) ≤ 8 := by
    refine (Real.exp_le_exp.mpr (by push_cast; linarith : x/2 ≤ (↑(2:ℕ):ℝ))).trans ?_
    exact (upper 2).trans (by norm_num)
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/5)
    (by norm_num : (3:ℝ)/5<1)).mul_left (2 * exp (-alpha*exp x))
  have hs : |∑ k ∈ Finset.range 24, spike (coefficient A) k (exp x)| ≤
      5 * exp (-alpha * exp x) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ k ∈ Finset.range 24, 2 * exp (-alpha * exp x) * (3/5)^k) ?_ ?_ 
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [← Real.norm_eq_abs]
      exact spike_majorant (fun n _ => coeff_growth A n) k (by linarith : 1 ≤ exp x)
    · refine (h.summable.sum_le_tsum _ (fun k _ => by positivity)).trans ?_
      rw [h.tsum_eq]
      norm_num
      linarith
  change |10^21 * (exp (x/2) * Real.cos (t*x) *
    ∑ k ∈ Finset.range 24, spike (coefficient A) k (exp x))| ≤ 1/16
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10^21),abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  calc
    _ ≤ 10^21 * (8 * 1 * (5*(((2.718:ℝ)^55)⁻¹))) := by
      have hc := Real.abs_cos_le_one (t*x)
      have hd := hs.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 5))
      gcongr
    _ ≤ _ := by norm_num

#print axioms high_node
end OrbThetaComplete

namespace OrbThetaComplete.Quad
theorem omit_last_block (t A : ℤ) (j : ℕ) (hj : j < 16) (m : ℝ)
    (h : |10^21 * (∑ i ∈ Finset.range 240, integrand t A ((15*(i:ℝ)+(j:ℝ))/960)) - m| ≤ 255) :
    |10^21 * (∑ i ∈ Finset.range 256, integrand t A ((15*(i:ℝ)+(j:ℝ))/960)) - m| ≤ 256 := by
  let g := fun i : ℕ => 10^21 * integrand t A ((15*(i:ℝ)+(j:ℝ))/960)
  have hs : |∑ i ∈ Finset.range 16, g (240+i)| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _i ∈ Finset.range 16, (1:ℝ)/16) ?_ (by norm_num)
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : (i:ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hj' : (j:ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ hj
    unfold g
    rw [← compact_eq]
    apply high_node
    · push_cast
      linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    · push_cast
      linarith
  rw [Finset.mul_sum] at h ⊢
  change |(∑ i ∈ Finset.range (240+16), g i) - m| ≤ 256
  rw [Finset.sum_range_add,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add h hs).trans (by norm_num))

#print axioms omit_last_block
end OrbThetaComplete.Quad

namespace OrbThetaComplete.Quad
def early (xs : List (List ℕ)) (t A : ℤ) : Prop :=
  ∀ j (hj : j < xs.length),
    |10^21 * (∑ i ∈ Finset.range 240, integrand t A ((15*(i:ℝ)+(j:ℝ))/960)) -
        (column xs[j]:ℝ)| ≤ 255

theorem close_of_early {xs : List (List ℕ)} {t A n : ℤ}
    (hc : check xs t A n = true) (hs : early xs t A) :
    Close xs (panels t A) := by
  have hd : xs.length = 16 := by
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
    exact hc.1.1.1
  rw [Close,List.forall₂_iff_get]
  refine ⟨by simp [panels,hd],?_⟩
  intro j hj hj'
  simp only [panels,List.get_eq_getElem,List.getElem_map,List.getElem_range]
  exact omit_last_block t A j (hj.trans_eq hd) _ (hs j hj)

#print axioms close_of_early
end OrbThetaComplete.Quad

namespace OrbThetaComplete
structure Early : Prop where
  fa : Quad.early Quad.gridFA 287133975 3
  da : Quad.early Quad.gridDA 287133975 0
  fb : Quad.early Quad.gridFB 287133995 3
  db : Quad.early Quad.gridDB 287133995 0
  ftwo : Quad.early Quad.gridFTwo 574267970 3
  dtwo : Quad.early Quad.gridDTwo 574267970 0
  fthree : Quad.early Quad.gridFThree 861401955 3
  dthree : Quad.early Quad.gridDThree 861401955 0

theorem Early.nodes (h : Early) : Nodes where
  fa := Quad.close_of_early Quad.exactFA h.fa
  da := Quad.close_of_early Quad.exactDA h.da
  fb := Quad.close_of_early Quad.exactFB h.fb
  db := Quad.close_of_early Quad.exactDB h.db
  f2 := Quad.close_of_early Quad.exactFTwo h.ftwo
  d2 := Quad.close_of_early Quad.exactDTwo h.dtwo
  f3 := Quad.close_of_early Quad.exactFThree h.fthree
  d3 := Quad.close_of_early Quad.exactDThree h.dthree

#print axioms Early.nodes
end OrbThetaComplete

-- Continued.txt
namespace OrbThetaComplete
open Set Filter Topology
noncomputable section

def quarter := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}

theorem quarter_open : IsOpen quarter :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem axis_quarter {t : ℝ} (ht : t ∈ Ioo (2:ℝ) 9) : axis t ∈ quarter := by
  have hp : 0 < t := by linarith [ht.1]
  norm_num [quarter,axis,Complex.div_re,Complex.div_im,hp]

theorem quarter_transfer {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f quarter)
    (hg : AnalyticOnNhd ℂ g quarter) (h : ∀ w : ℂ, 1 < w.re → f w = g w)
    {t : ℝ} (ht : t ∈ Ioo (2:ℝ) 9) : f =ᶠ[𝓝 (axis t)] g := by
  have hq : IsPreconnected quarter :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have ha : (2+Complex.I) ∈ quarter := by norm_num [quarter]
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hz : (2+Complex.I) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have hb : f =ᶠ[𝓝 (2+Complex.I)] g :=
    eventually_of_mem (ho.mem_nhds hz) fun w hw => h w hw
  exact eventually_of_mem (quarter_open.mem_nhds (axis_quarter ht)) fun _ hx =>
    hf.eqOn_of_preconnected_of_eventuallyEq hg hq ha hb hx

theorem quarter_completion : AnalyticOnNhd ℂ completion quarter := by
  have ha : (alpha:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [alpha_gt])
  have hg : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro n h
    change 0 < z.re at hz
    rw [h] at hz
    simp at hz
    exact (Nat.cast_nonneg n : (0:ℝ) ≤ n).not_gt hz
  have hd : Differentiable ℂ (fun z : ℂ => (alpha:ℂ)^(-z)) :=
    differentiable_id.neg.const_cpow (.inl ha)
  intro z hz
  exact (hd.analyticAt z).mul (hg.analyticAt
    (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hz.1))

theorem quarter_reading {F : ℂ → ℂ} (A : ℤ)
    (hf : AnalyticOnNhd ℂ F quarter)
    (hr : ∀ w : ℂ, 1 < w.re → completion w * F w =
      foldedMellin alpha A (coefficient A) w) :
    Reading F (sampleReading A) := by
  have hg : AnalyticOnNhd ℂ (foldedMellin alpha A (coefficient A)) quarter := by
    intro z hz
    have hi : 0 < z.im := hz.2
    exact folded_analytic (fun n _ => coeff_growth A n) A
      (by intro e; rw [e,Complex.zero_im] at hi; exact lt_irrefl _ hi)
      (by intro e; rw [e,Complex.one_im] at hi; exact lt_irrefl _ hi)
  refine reading_of_mellin (A:=(A:ℝ)) (c:=coefficient A) (fun _ ht => hf _ (axis_quarter ht)) ?_
  intro t ht
  exact (quarter_transfer (quarter_completion.mul hf) hg hr ht).eq_of_nhds

/-- It suffices to use the older comparison formulas in the absolute
convergence region, plus analyticity in the open first quadrant. -/
structure HalfPlane (F D K : ℂ → ℂ) : Prop where
  aF : AnalyticOnNhd ℂ F quarter
  aD : AnalyticOnNhd ℂ D quarter
  aK : AnalyticOnNhd ℂ K quarter
  base : ∀ w : ℂ, 1 < w.re → oldGamma w * F w = oldTotal w - 3 / (w*(1-w))
  character : ∀ w : ℂ, 1 < w.re → oldGamma w * D w = oldCharacter w
  sextic : ∀ w : ℂ, 1 < w.re → K w = F w * D w^2

theorem halfPlane_pole {F D K : ℂ → ℂ} (h : HalfPlane F D K) (hn : Nodes) :
    (∃ t ∈ Ioo left right, F (axis t) = 0 ∧ D (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt F (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t), primary F K w = -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, F (axis t) ≠ 0 ∧ D (axis t) ≠ 0) := by
  refine primary_transfer (quarter_reading 3 h.aF ?_) (quarter_reading 0 h.aD ?_)
    hn.checked ?_
  · intro w hw
    have h0 : w ≠ 0 := by intro e; rw [e,Complex.zero_re] at hw; norm_num at hw
    have h1 : w ≠ 1 := by intro e; rw [e,Complex.one_re] at hw; norm_num at hw
    have hf := h.base w hw
    rw [oldGamma,gamma_normalization,oldTotal] at hf
    have hd := folded_old 3 w
    simp only [Int.cast_ofNat,ite_true] at hd
    have h2 : 1-w ≠ 0 := sub_ne_zero.mpr h1.symm
    have h3 : w-1 ≠ 0 := sub_ne_zero.mpr h1
    have hel : 1/(w-1) - 1/w = -(1/(w*(1-w))) := by field_simp; ring
    rw [hel] at hd
    push_cast
    linear_combination hf/2 - hd/2
  · intro w hw
    have hf := h.character w hw
    rw [oldGamma,gamma_normalization,oldCharacter] at hf
    have hd := folded_old 0 w
    simp only [Int.cast_zero,show (0:ℤ) ≠ 3 by decide,ite_false,zero_mul,add_zero] at hd
    push_cast
    linear_combination hf/2 - hd/2
  · intro t ht
    have hi : t ∈ Ioo (2:ℝ) 9 := by
      norm_num [left,right,Set.mem_Ioo] at ht
      constructor <;> linarith
    exact quarter_transfer h.aK (h.aF.mul (h.aD.pow 2)) h.sextic hi

#print axioms quarter_open
#print axioms axis_quarter
#print axioms quarter_completion
#print axioms quarter_transfer
#print axioms quarter_reading
#print axioms halfPlane_pole
end
end OrbThetaComplete

namespace OrbThetaComplete
open Set

/-- The continuation witnesses of zetaContinuation are only identified
with the Dirichlet series in the absolute convergence half-plane. -/
theorem of_series {F D K zF zK C₁ C₂ : ℂ → ℂ}
    (aF : DifferentiableOn ℂ F ({1}ᶜ : Set ℂ))
    (aK : DifferentiableOn ℂ K ({1}ᶜ : Set ℂ))
    (aD : Differentiable ℂ D)
    (hF : ∀ w : ℂ, 1 < w.re → F w = zF w)
    (hK : ∀ w : ℂ, 1 < w.re → K w = zK w)
    (h₁ : ∀ w : ℂ, 1 < w.re → D w = C₁ w)
    (h₂ : ∀ w : ℂ, 1 < w.re → D w = C₂ w)
    (hbase : ∀ w : ℂ, 1 < w.re → oldGamma w * zF w = oldTotal w - 3 / (w*(1-w)))
    (hchar : ∀ w : ℂ, 1 < w.re → oldGamma w * C₁ w = oldCharacter w)
    (hprod : ∀ w : ℂ, 1 < w.re → zK w = zF w * C₁ w * C₂ w) :
    HalfPlane F D K := by
  have hm (w : ℂ) (hw : w ∈ quarter) : ({1}ᶜ : Set ℂ) ∈ nhds w := by
    refine isOpen_compl_singleton.mem_nhds ?_
    change w ≠ 1
    have hi : 0 < w.im := hw.2
    intro he
    rw [he,Complex.one_im] at hi
    exact lt_irrefl _ hi
  refine ⟨fun w hw => aF.analyticAt (hm w hw),fun w _ => aD.analyticAt w,
    fun w hw => aK.analyticAt (hm w hw),?_,?_,?_⟩
  · intro w hw
    rw [hF w hw,hbase w hw]
  · intro w hw
    rw [h₁ w hw,hchar w hw]
  · intro w hw
    rw [hK w hw,hprod w hw,hF w hw,← h₁ w hw,← h₂ w hw,pow_two,mul_assoc]

#print axioms of_series
end OrbThetaComplete

-- NatEval
/- Exact fixed point evaluations for Appendix B. For the circular branch
the stored value represents (1 + cos x)/2. This keeps all iteration on
[0,1]. The other branch represents exp (-x). -/
namespace OrbThetaNat
def S : ℕ := 30000000000000000000000000000000000000000000000000000000000000000000000000000000000
def V : ℕ := 8246337208320000000000000000000000000000000000000000000000000000000000000000000000000000000000
def A0 : ℕ := 13101347027385727772685113367482242767531173191 * (S/10^46)

def polE (x : ℕ) : ℕ :=
  (5040*V^7+2520*x^2*V^5+210*x^4*V^3+7*x^6*V -
  (5040*x*V^6+840*x^3*V^4+42*x^5*V^2+x^7))*S / (5040*V^7)
def polC (x : ℕ) : ℕ :=
  (1440*V^6+30*x^4*V^2 - (360*x^2*V^4+x^6))*S / (1440*V^6)

def step (circ : Bool) (v : ℕ) : ℕ :=
  if circ then (4*v^2 + S^2 - 4*v*S)/S else v^2/S

def iter (circ : Bool) (x : ℕ) : ℕ → ℕ
  | 0 => min S (if circ then polC x else polE x)
  | n+1 => min S (step circ (iter circ x n))

def damp (i : ℕ) : ℕ := iter false (i*(S/1920)) 38
def base (i : ℕ) : ℕ := iter false (A0*S^2 / (damp i)^2) 38
def angle (i t : ℕ) : ℕ := iter true (i*t*(S/96000000000)) 38
def fpos (y : ℕ) : ℕ :=
  2*y^1*S^23 +
  4*y^2*S^22 +
  4*y^3*S^21 +
  6*y^4*S^20 +
  8*y^6*S^18 +
  8*y^8*S^16 +
  6*y^9*S^15 +
  12*y^12*S^12 +
  4*y^13*S^11 +
  10*y^16*S^8 +
  12*y^18*S^6 +
  2*y^23*S^1 +
  16*y^24*S^0
def dpos (y : ℕ) : ℕ :=
  2*y^1*S^23 +
  2*y^6*S^18 +
  2*y^8*S^16 +
  2*y^23*S^1
def dneg (y : ℕ) : ℕ :=
  2*y^2*S^22 +
  2*y^3*S^21 +
  2*y^13*S^11 +
  2*y^16*S^8 +
  2*y^24*S^0

def pos (row : Bool) (y : ℕ) := if row then fpos y else dpos y
def neg (row : Bool) (y : ℕ) := if row then 0 else dneg y

def chk (den p n c v : ℕ) : Bool :=
  let x := 10^33*(2*c*p + S*n + 2*den)
  let y := 10^33*(S*p + 2*c*n)
  (v*10^12*den+den+y).ble x && (x+den).ble ((v+1)*10^12*den+y)

def test (i t : ℕ) (row : Bool) (v : ℕ) :=
  chk (damp i * S^24) (pos row (base i)) (neg row (base i)) (angle i t) v

def word (i t : ℕ) (row : Bool) (v : ℕ) : ℕ → Bool
 | 0 => true
 | k+1 => test i t row (v%10^23) && word (i+15) t row (v/10^23) k

end OrbThetaNat

-- Round
namespace OrbThetaNat
noncomputable section
open Real
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def R (n : ℕ) : ℝ := n / (S : ℝ)
theorem sp : 0 < (S:ℝ) := by norm_num [S]
theorem V_eq : V = S*2^38 := by decide +kernel
theorem vp : 0 < (V:ℝ) := by norm_num [V,S]
theorem R_nonneg (n : ℕ) : 0 ≤ R n := div_nonneg (Nat.cast_nonneg _) sp.le

theorem quotient (a d : ℕ) (hd : 0 < d) :
    R (a/d) ≤ (a:ℝ)/((d:ℝ)*S) ∧
    (a:ℝ)/((d:ℝ)*S) ≤ R (a/d) + 1/S := by
  have hh : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs := sp
  have h : (((a/d:ℕ):ℝ))*d ≤ a := by exact_mod_cast Nat.div_mul_le_self a d
  have h' : (a:ℝ) < (((a/d:ℕ):ℝ)+1)*d := by
    have ht : a < (a/d+1)*d := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d)]
      have hm := Nat.mod_lt a hd
      have he := Nat.div_add_mod a d
      omega
    exact_mod_cast ht
  unfold R
  constructor <;> field_simp <;> linarith

theorem rounding (a b d : ℕ) (hd : 0 < d) {z e : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h : |((a:ℝ)-b)/((d:ℝ)*S) - z| ≤ e) :
    |R (min S ((a-b)/d)) - z| ≤ e + 1/S := by
  have hs := sp
  have he := (abs_nonneg _).trans h
  have hδ : 0 < 1/(S:ℝ) := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp h
  have hm : R S = 1 := div_self hs.ne'
  rcases le_total b a with hab|hab
  · have hq := quotient (a-b) d hd
    rw [Nat.cast_sub hab] at hq
    rcases le_total S ((a-b)/d) with hk | hk
    · rw [min_eq_left hk,hm]
      have hu : 1 ≤ R ((a-b)/d) := by
        rw [← hm]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hs.le
      exact abs_le.mpr (by constructor <;> linarith [hq.1])
    · rw [min_eq_right hk]
      exact abs_le.mpr (by constructor <;> linarith [hq.1,hq.2])
  · have hlo : ((a:ℝ)-b)/((d:ℝ)*S) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hab)) (by positivity)
    rw [Nat.sub_eq_zero_of_le hab,Nat.zero_div,min_eq_right (Nat.zero_le _)]
    simp only [R,Nat.cast_zero,zero_div,zero_sub,abs_neg,abs_of_nonneg hz]
    linarith

def E (x : ℝ) := 1-x+x^2/2-x^3/6+x^4/24-x^5/120+x^6/720-x^7/5040
def C (x : ℝ) := (1+(1-x^2/2+x^4/24-x^6/720))/2
def value (c : Bool) (x : ℝ) := if c then (1+cos x)/2 else exp (-x)

theorem unit_value (c : Bool) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ value c x ∧ value c x ≤ 1 := by
  cases c
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  · change 0 ≤ (1+cos x)/2 ∧ (1+cos x)/2 ≤ 1
    exact ⟨by linarith [Real.neg_one_le_cos x],by linarith [Real.cos_le_one x]⟩

def Tsin (x : ℝ) := x-x^3/6+x^5/120-x^7/5040

theorem exp_seed {x : ℝ} (hx : |x| ≤ 1) : |E x - exp (-x)| ≤ |x|^8 := by
  have h := Real.exp_bound (n:=8) (show |-x| ≤ 1 by rwa [abs_neg]) (by decide)
  rw [abs_neg] at h
  have he : (∑ i ∈ Finset.range 8, (-x)^i / (i.factorial:ℝ)) = E x := by
    norm_num [Finset.sum_range_succ,Nat.factorial,E]
    ring
  rw [he] at h
  rw [abs_sub_comm]
  exact h.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))

theorem trig_seed {x : ℝ} (hx : |x| ≤ 1) :
    |C x - (1+cos x)/2| ≤ |x|^8 ∧ |Tsin x - sin x| ≤ |x|^8 := by
  have hn : ‖(x:ℂ)*Complex.I‖ = |x| := by simp
  have h := Complex.exp_bound (n:=8) (hn.trans_le hx) (by decide)
  rw [hn] at h
  have he : (∑ i ∈ Finset.range 8, ((x:ℂ)*Complex.I)^i / (i.factorial:ℂ)) =
      ((2*C x - 1:ℝ):ℂ)+(Tsin x:ℂ)*Complex.I := by
    norm_num [Finset.sum_range_succ,Nat.factorial,C,Tsin,mul_pow,
      show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring,
      show Complex.I^4 = 1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num,
      show Complex.I^5 = Complex.I by rw [pow_succ,show 4=2*2 by decide,pow_mul,Complex.I_sq]; ring,
      show Complex.I^6 = -1 by rw [show 6=2*3 by decide,pow_mul,Complex.I_sq]; norm_num,
      show Complex.I^7 = -Complex.I by rw [pow_succ,show 6=2*3 by decide,pow_mul,Complex.I_sq]; ring]
    ring
  rw [he] at h
  have ht := h.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))
  have hr := (Complex.abs_re_le_norm _).trans ht
  have hi := (Complex.abs_im_le_norm _).trans ht
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,
    add_zero,zero_add] at hr hi
  refine ⟨abs_le.mpr ?_,by rw [abs_sub_comm]; exact hi⟩
  constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,show 0 ≤ |x|^8 by positivity]

theorem seed_ok (c : Bool) (x : ℕ) (hx : R x ≤ 100) :
    |R (iter c x 0) - value c ((x:ℝ)/V)| ≤ 1/10^74 := by
  have hv := vp
  have hs := sp
  have hz : 0 ≤ (x:ℝ)/V := by positivity
  have ht : |(x:ℝ)/V| ≤ 1/10^9 := by
    rw [abs_of_nonneg hz,div_le_iff₀ hv,V_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold R at hx
    have h' := (div_le_iff₀ hs).mp hx
    linarith
  have hb := ht.trans (show (1:ℝ)/10^9 ≤ 1 by norm_num)
  have he : |(x:ℝ)/V|^8 + 1/(S:ℝ) ≤ 1/10^74 := by
    have h' : |(x:ℝ)/V| ≤ 4/10^10 := by
      rw [abs_of_nonneg hz,div_le_iff₀ hv,V_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      unfold R at hx
      have hu := (div_le_iff₀ hs).mp hx
      linarith
    refine (add_le_add_left (pow_le_pow_left₀ (abs_nonneg _) h' 8) _).trans ?_
    norm_num [S]
  have hu := unit_value c _ hz
  refine le_trans ?_ he
  cases c
  · simp only [iter, Bool.false_eq_true, ite_false]
    unfold polE
    rw [Nat.mul_sub_right_distrib]
    have hv' : 0 < V := by exact_mod_cast vp
    refine rounding _ _ _ (by positivity) hu.1 hu.2 ?_
    rw [show value false ((x:ℝ)/V) = exp (-((x:ℝ)/V)) from rfl]
    convert exp_seed hb using 3
    push_cast
    unfold E
    field_simp
    ring
  · simp only [iter, ite_true]
    unfold polC
    rw [Nat.mul_sub_right_distrib]
    have hv' : 0 < V := by exact_mod_cast vp
    refine rounding _ _ _ (by positivity) hu.1 hu.2 ?_
    rw [show value true ((x:ℝ)/V) = (1+cos ((x:ℝ)/V))/2 from rfl]
    convert (trig_seed hb).1 using 3
    push_cast
    unfold C
    field_simp
    ring

theorem step_ok (c : Bool) (x : ℕ) {z e : ℝ} (hx : R x ≤ 1) (hz : 0 ≤ z)
    (he : |R x - value c z| ≤ e) :
    |R (min S (step c x)) - value c (2*z)| ≤ 4*e + 1/(S:ℝ) := by
  have hs := sp
  have hs' : 0 < S := by exact_mod_cast sp
  have hu := unit_value c z hz
  have hw := unit_value c (2*z) (by positivity)
  have h0 := R_nonneg x
  have h1 := (abs_nonneg _).trans he
  have hf : |(R x)^2 - (value c z)^2| ≤ 2*e := by
    rw [sq_sub_sq,abs_mul]
    have ha : |R x + value c z| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact mul_le_mul ha he (abs_nonneg _) (by norm_num)
  cases c
  · simp only [step, Bool.false_eq_true, ite_false]
    rw [show x^2/S=(x^2-0)/S by simp]
    refine rounding _ _ _ hs' hw.1 hw.2 ?_
    have hv : value false (2*z) = (value false z)^2 := by
      change exp (-(2*z)) = exp (-z)^2
      rw [sq,← Real.exp_add]; congr 1; ring
    rw [hv,Nat.cast_zero,sub_zero,Nat.cast_pow,← sq (S:ℝ),← div_pow]
    exact hf.trans (by linarith)
  · simp only [step, ite_true]
    refine rounding _ _ _ hs' hw.1 hw.2 ?_
    have hv : value true (2*z) = (2*value true z-1)^2 := by
      change (1+cos (2*z))/2 = (2*((1+cos z)/2)-1)^2
      rw [Real.cos_two_mul]; ring
    rw [hv,show ((↑(4*x^2+S^2:ℕ):ℝ)-↑(4*x*S:ℕ))/((S:ℝ)*S) = (2*R x-1)^2 by
      unfold R; push_cast; field_simp; ring]
    rw [show (2*R x-1)^2 - (2*value true z-1)^2 =
      4*(R x-value true z)*(R x+value true z-1) by ring,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine (mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem iter_unit (c : Bool) (x n : ℕ) : R (iter c x n) ≤ 1 := by
  unfold R
  apply (div_le_iff₀ sp).mpr
  rw [one_mul]
  exact_mod_cast (show iter c x n ≤ S by cases n <;> rw [iter] <;> exact min_le_left _ _)

theorem iter_ok (c : Bool) (x n : ℕ) (hx : R x ≤ 100) :
    |R (iter c x n) - value c (2^n*((x:ℝ)/V))| ≤ 5^n/10^74 := by
  induction n with
  | zero => simpa using seed_ok c x hx
  | succ n ih =>
    rw [iter,pow_succ',mul_assoc]
    have hv := vp
    refine (step_ok c _ (iter_unit c x n) (by positivity) ih).trans ?_
    have hp : (1:ℝ) ≤ 5^n := one_le_pow₀ (by norm_num)
    rw [pow_succ (5:ℝ) n]
    norm_num [S]
    linarith

theorem approx (c : Bool) (x : ℕ) (hx : R x ≤ 100) :
    |R (iter c x 38) - value c (R x)| ≤ 1/10^47 := by
  have h := iter_ok c x 38 hx
  rw [show (2:ℝ)^38*((x:ℝ)/V) = R x by
    unfold R; rw [V_eq]; push_cast; have := sp; field_simp; ring] at h
  exact h.trans (by norm_num)

#print axioms V_eq
#print axioms sp
#print axioms vp
#print axioms R_nonneg
#print axioms unit_value
#print axioms iter_ok
#print axioms quotient
#print axioms rounding
#print axioms exp_seed
#print axioms trig_seed
#print axioms seed_ok
#print axioms step_ok
#print axioms iter_unit
#print axioms approx
end
end OrbThetaNat

-- PiSeed

namespace OrbThetaNat
open Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable def piLo : ℝ := 3141592653589793238462643383279502884197169399375/10^48
noncomputable def piHi : ℝ := 3141592653589793238462643383279502884197169399376/10^48

theorem pi_lo : piLo < π := by
  unfold piLo
  pi_lower_bound [
   141421356237309504880168872420969807856967187537694807317667973799073247846210703885038753432764157273501384624/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   184775906502257351225636637879357657364483325172728497223019546256107001500220471742967986970068919219592605157/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   196157056080646089825236447226847807394786746178667219000583217709061302709921012783012997170660152651978973257/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199036945334439377248967390621895984315094973745971412366722593156978033378917307594505816853929678057544898624/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199759091241034478542954320951820138888640722940922358868563414737121981190431480766237848853278834208232855061/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199939763739240844023153129933234439370012216251545924928824757585276333750942955008380321105532614652737105116/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199984940367828908184329298239276644870121293760443566048816734600296744277376826695870034831787367520952517135/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199996235056520228531398087545713543234783450188867018388031539016164213895318013108901245205400514433696473767/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999058761915234302316025140023979910597526724437530822147397348764660222628670478201924765626081502359608102/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999764690340381985805142034305203809653584577953007844772505891022361715693959326088070813277970339978493844/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999941172576443832045643547753135423252779869860320278359198379531429892612524869265501689920377434488603358/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999985293143570228946296141477571389640231137784553812946429114268832383527834421379439382354512030855656308/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999996323285858761669383080581942901015210248556070675062757810919765944227287734535385062534754134915625622/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999080821462578194386627921229791778860637890564806150565335715194078306255095367828309477917079072825030/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999770205365512534661558910821680107483238856424683565827666969236808549442645904742576544434393649613741/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999942551341369882794443728355217817891583657050542141941592912987672815831043095902453440373739958211895/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999985637835341955019176770098052096066621903160390608278245025200475529510071065597084547320353481264035/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999996409458835456524829556821475927837499255160170955918564875156047509041010190136221262595662861006728/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999102364708862116834599464888302920293062818236198672701566936187717133711822673533054497742581404190/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999775591177215403310350507300769844382104523005493942278184747137043457825291338845567296789673328024/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999943897794303842958943916890403601900006042775945506812795757022824538530495283413505662297879052730/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999985974448575960247945747351642108629346772970470236443808944729811158998628256192651641317232785520/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999996493612143990031249547345975063789703041922624346086804801529230250914521169510952563346172182671/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999123403035997505891331243247791066991153676006702756584056035377224089474169449636416254460774374/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999780850758999376352766836234074205158789500005299098229476058269843655174349282002096664009570635/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999945212689749844080687585647401451634731255162397000208102889751506887739032648184377411553489889/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999986303172437461019702888698655544148127842435015411746270949713737737787768985186065529387441066/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999996575793109365254896409192589209863995406323004068454235455351895207470892399810458674080520263/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999143948277341313722270236767635205176225241391252542896597845758054825159403031294419835504083/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999785987069335328430453055355679597492519637630009052549392549621526710119986481273784815831348/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999946496767333832107606107349155574135531952885954839227856470457345328857847469412611908478499/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999986624191833458026901079556678623206533086025193797864010425179369498114976908367717155994148/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999996656047958364506725241934131513906173902151628483126620962011781138817388436732311221725297/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999164011989591126681308736342994608077264945937098911335340258530962832291139491513425553418/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999791002997397781670327074886380910240178074372036658218395245032780498524691032677723886380/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999947750749349445417581761896634743698848383459211289848626852934383046411481443801494310228/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999986937687337361354395440047598655683387337418912595990611481938376025040140950917901875647/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999996734421834340338598859985239662030764036951859574541580950030205562057716416602343642923/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999183605458585084649714994643665389560834400285600930303237111989031335047517926749773986/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999795901364646271162428748556775715007072672716444332232754481912687237913776013102663900/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999948975341161567790607187132685139227822172719426337626203871170356098063924796891521039/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999987243835290391947651796782764485461708918463626287791105923702217260534229796044230347/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999996810958822597986912949195665696406349315571142178408905759462739934853161362035665437/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999202739705649496728237298914835041644959264987770006040685302272113929647825318573683/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999800684926412374182059324728609444164841714509581589248462689229927698807459134084584/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999950171231603093545514831182146153775810547268810340295757336034400681630851833858681/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999987542807900773386378707795536150489865144232291019010416913827439624839278838564829/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999996885701975193346594676948884013375335817771515781873634076817973419488722330107687/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999221425493798336648669237221001828388300174969134663472884721163512692376523696081/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999805356373449584162167309305250362381721651997920490559744024990584337485510487562/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999951339093362396040541827326312584675720826015457424183156184039937427468169051495/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999987834773340599010135456831578145798948357317362937392240307121980061245315636707/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999996958693335149752533864207894536426613223755184395682213280599994395201138556127/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999239673333787438133466051973634105208064340411327753937895388717304549119110109/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999809918333446859533366512993408526211688485203783740571009799599245160733828347/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999952479583361714883341628248352131547276646307255422773160946926056227807958644/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999988119895840428720835407062088032886466319389708198670190767795654365532561999/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999997029973960107180208851765522008221594527210732946103603975140422360669098787/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999257493490026795052212941380502055397253512889855053154511484574888247641973/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999814373372506698763053235345125513849227235110377421241972727360553191933369/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999953593343126674690763308836281378462301424833088958932577235353690243609771/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999988398335781668672690827209070344615575019711740652459524562183019557504095/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999997099583945417168172706802267586153893733896901938910279906379792201663627/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999274895986354292043176700566896538473432159785908214782399459575382433882/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999818723996588573010794175141724134618357957794003521646376293933053859594/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999954680999147143252698543785431033654589484313971284658517600298213980594/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999988670249786785813174635946357758413647370757584721430062120500487902380/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999997167562446696453293658986589439603411842669339424124105075151742876047/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999291890611674113323414746647359900852960666081308766438115352099525290/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999822972652918528330853686661839975213240166441980487572769248285119215/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999955743163229632082713421665459993803310041605598452890894837712544673/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999988935790807408020678355416364998450827510401093571410080117280715223/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999997233947701852005169588854091249612706877600254265239229804810964997/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999308486925463001292397213522812403176719400062370833976812170915387/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999827121731365750323099303380703100794179850015517991254788103239731/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999956780432841437580774825845175775198544962503874827986233592091863/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999989195108210359395193706461293943799636240625968415132341933415587/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999997298777052589848798426615323485949909060156492085541571954315936/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999324694263147462199606653830871487477265039123020245298393014112/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999831173565786865549901663457717871869316259780754990068686030724/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999957793391446716387475415864429467967329064945188743063676993756/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999989448347861679096868853966107366991832266236297185487575841319/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999997362086965419774217213491526841747958066559074296354497497385/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999999340521741354943554303372881710436989516639768574087537095413/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem pi_hi : π < piHi := by
  unfold piHi
  pi_upper_bound [
   141421356237309504880168872420969807856967187537694807317667973799073247846210703885038753432764157273501384623/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   184775906502257351225636637879357657364483325172728497223019546256107001500220471742967986970068919219592605156/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   196157056080646089825236447226847807394786746178667219000583217709061302709921012783012997170660152651978973255/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199036945334439377248967390621895984315094973745971412366722593156978033378917307594505816853929678057544898623/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199759091241034478542954320951820138888640722940922358868563414737121981190431480766237848853278834208232855060/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199939763739240844023153129933234439370012216251545924928824757585276333750942955008380321105532614652737105114/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199984940367828908184329298239276644870121293760443566048816734600296744277376826695870034831787367520952517134/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199996235056520228531398087545713543234783450188867018388031539016164213895318013108901245205400514433696473766/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999058761915234302316025140023979910597526724437530822147397348764660222628670478201924765626081502359608100/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999764690340381985805142034305203809653584577953007844772505891022361715693959326088070813277970339978493843/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999941172576443832045643547753135423252779869860320278359198379531429892612524869265501689920377434488603357/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999985293143570228946296141477571389640231137784553812946429114268832383527834421379439382354512030855656307/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999996323285858761669383080581942901015210248556070675062757810919765944227287734535385062534754134915625621/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999080821462578194386627921229791778860637890564806150565335715194078306255095367828309477917079072825028/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999770205365512534661558910821680107483238856424683565827666969236808549442645904742576544434393649613740/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999942551341369882794443728355217817891583657050542141941592912987672815831043095902453440373739958211894/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999985637835341955019176770098052096066621903160390608278245025200475529510071065597084547320353481264034/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999996409458835456524829556821475927837499255160170955918564875156047509041010190136221262595662861006726/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999102364708862116834599464888302920293062818236198672701566936187717133711822673533054497742581404189/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999775591177215403310350507300769844382104523005493942278184747137043457825291338845567296789673328023/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999943897794303842958943916890403601900006042775945506812795757022824538530495283413505662297879052729/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999985974448575960247945747351642108629346772970470236443808944729811158998628256192651641317232785519/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999996493612143990031249547345975063789703041922624346086804801529230250914521169510952563346172182670/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999123403035997505891331243247791066991153676006702756584056035377224089474169449636416254460774373/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999780850758999376352766836234074205158789500005299098229476058269843655174349282002096664009570633/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999945212689749844080687585647401451634731255162397000208102889751506887739032648184377411553489888/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999986303172437461019702888698655544148127842435015411746270949713737737787768985186065529387441065/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999996575793109365254896409192589209863995406323004068454235455351895207470892399810458674080520262/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999143948277341313722270236767635205176225241391252542896597845758054825159403031294419835504081/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999785987069335328430453055355679597492519637630009052549392549621526710119986481273784815831346/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999946496767333832107606107349155574135531952885954839227856470457345328857847469412611908478497/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999986624191833458026901079556678623206533086025193797864010425179369498114976908367717155994147/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999996656047958364506725241934131513906173902151628483126620962011781138817388436732311221725296/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999164011989591126681308736342994608077264945937098911335340258530962832291139491513425553417/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999791002997397781670327074886380910240178074372036658218395245032780498524691032677723886378/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999947750749349445417581761896634743698848383459211289848626852934383046411481443801494310227/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999986937687337361354395440047598655683387337418912595990611481938376025040140950917901875646/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999996734421834340338598859985239662030764036951859574541580950030205562057716416602343642922/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999183605458585084649714994643665389560834400285600930303237111989031335047517926749773985/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999795901364646271162428748556775715007072672716444332232754481912687237913776013102663899/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999948975341161567790607187132685139227822172719426337626203871170356098063924796891521037/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999987243835290391947651796782764485461708918463626287791105923702217260534229796044230345/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999996810958822597986912949195665696406349315571142178408905759462739934853161362035665436/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999202739705649496728237298914835041644959264987770006040685302272113929647825318573682/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999800684926412374182059324728609444164841714509581589248462689229927698807459134084583/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999950171231603093545514831182146153775810547268810340295757336034400681630851833858679/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999987542807900773386378707795536150489865144232291019010416913827439624839278838564827/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999996885701975193346594676948884013375335817771515781873634076817973419488722330107686/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999221425493798336648669237221001828388300174969134663472884721163512692376523696079/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999805356373449584162167309305250362381721651997920490559744024990584337485510487560/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999951339093362396040541827326312584675720826015457424183156184039937427468169051493/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999987834773340599010135456831578145798948357317362937392240307121980061245315636706/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999996958693335149752533864207894536426613223755184395682213280599994395201138556126/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999239673333787438133466051973634105208064340411327753937895388717304549119110107/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999809918333446859533366512993408526211688485203783740571009799599245160733828346/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999952479583361714883341628248352131547276646307255422773160946926056227807958643/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999988119895840428720835407062088032886466319389708198670190767795654365532561998/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999997029973960107180208851765522008221594527210732946103603975140422360669098786/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999257493490026795052212941380502055397253512889855053154511484574888247641972/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999814373372506698763053235345125513849227235110377421241972727360553191933367/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999953593343126674690763308836281378462301424833088958932577235353690243609770/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999988398335781668672690827209070344615575019711740652459524562183019557504094/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999997099583945417168172706802267586153893733896901938910279906379792201663626/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999274895986354292043176700566896538473432159785908214782399459575382433881/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999818723996588573010794175141724134618357957794003521646376293933053859593/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999954680999147143252698543785431033654589484313971284658517600298213980593/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999988670249786785813174635946357758413647370757584721430062120500487902379/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999997167562446696453293658986589439603411842669339424124105075151742876046/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999291890611674113323414746647359900852960666081308766438115352099525289/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999822972652918528330853686661839975213240166441980487572769248285119214/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999955743163229632082713421665459993803310041605598452890894837712544671/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999988935790807408020678355416364998450827510401093571410080117280715222/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999997233947701852005169588854091249612706877600254265239229804810964996/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999308486925463001292397213522812403176719400062370833976812170915385/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999827121731365750323099303380703100794179850015517991254788103239729/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999956780432841437580774825845175775198544962503874827986233592091862/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999989195108210359395193706461293943799636240625968415132341933415586/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999997298777052589848798426615323485949909060156492085541571954315935/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999324694263147462199606653830871487477265039123020245298393014111/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999831173565786865549901663457717871869316259780754990068686030723/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999957793391446716387475415864429467967329064945188743063676993755/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999989448347861679096868853966107366991832266236297185487575841318/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999997362086965419774217213491526841747958066559074296354497497384/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   199999999999999999999999999999999999999999999999999340521741354943554303372881710436989516639768574087537095411/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem a_bounds :
    R A0 ≤ 2*π/√23 ∧ 2*π/√23 ≤ R A0+1/10^46 := by
  have hq : 0 < √(23:ℝ) := by positivity
  have hs : (√(23:ℝ))^2 = 23 := Real.sq_sqrt (by norm_num)
  have ha : R A0 = 13101347027385727772685113367482242767531173191 / 10^46 := by
    norm_num [R,A0,S]
  rw [ha]
  constructor
  · rw [le_div_iff₀ hq]
    refine le_trans (b:=2*piLo) ?_ (by linarith [pi_lo])
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by unfold piLo; positivity)
    rw [mul_pow,hs]
    norm_num [piLo]
  · rw [div_le_iff₀ hq]
    refine le_trans (b:=2*piHi) (by linarith [pi_hi]) ?_
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,mul_pow,hs]
    norm_num [piHi]

#print axioms pi_lo
#print axioms pi_hi
#print axioms a_bounds
end OrbThetaNat

-- KernelBridge
namespace OrbThetaNat
open Real
noncomputable section
set_option maxHeartbeats 700000
def α₀ := 2*π/√23
def X (i : ℕ) := (i:ℝ)/960
def Cx (i t : ℕ) := ((t:ℝ)/10^8)*X i
def exactD (i : ℕ) := exp (-(X i/2))
def exactQ (i : ℕ) := exp (-α₀*exp (X i))

theorem damp_ok (i : ℕ) (hi : i ≤ 3840) :
    |R (damp i) - exactD i| ≤ 1/10^47 ∧ 1/8 ≤ R (damp i) ∧ R (damp i) ≤ 1 ∧
    1/8 ≤ exactD i ∧ exactD i ≤ 1 := by
  have hi' : (i:ℝ) ≤ 3840 := by exact_mod_cast hi
  have hx : R (i*(S/1920)) = X i/2 := by
    norm_num [R,S,X]
    ring
  have ht : R (i*(S/1920)) ≤ 100 := by rw [hx]; unfold X; linarith
  have hd := approx false _ ht
  rw [hx] at hd
  change |R (damp i) - exactD i| ≤ _ at hd
  have hs : exp (X i/2) ≤ 15/2 := by
    refine (Real.exp_le_exp.mpr (by unfold X; linarith : X i/2 ≤ 2)).trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hl : 2/15 ≤ exactD i := by
    rw [exactD,Real.exp_neg,← one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨hd,by linarith [(abs_le.mp hd).1],iter_unit _ _ _,by linarith,?_⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold X; positivity))

theorem angle_ok (i t : ℕ) (hi : i ≤ 3840) (ht : t ≤ 900000000) :
    |(2*R (angle i t)-1) - cos (Cx i t)| ≤ 2/10^47 ∧
    |2*R (angle i t)-1| ≤ 1 := by
  have hx : R (i*t*(S/96000000000)) = Cx i t := by norm_num [R,Cx,X,S]; ring
  have ht' : (t:ℝ) ≤ 900000000 := by exact_mod_cast ht
  have hi' : (i:ℝ) ≤ 3840 := by exact_mod_cast hi
  have hu : R (i*t*(S/96000000000)) ≤ 100 := by
    rw [hx,Cx,X]
    refine le_trans (b:=(900000000:ℝ)/10^8 * (3840/960)) ?_ (by norm_num)
    gcongr
  have hd := approx true _ hu
  rw [hx] at hd
  change |R (angle i t) - (1+cos (Cx i t))/2| ≤ _ at hd
  refine ⟨abs_le.mpr (by constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]),?_⟩
  have ha : R (angle i t) ≤ 1 := iter_unit _ _ _
  exact abs_le.mpr ⟨by linarith [R_nonneg (angle i t)],by linarith⟩

theorem reciprocal_sq {d b : ℝ} (h1 : 1/8 ≤ d) (h2 : d ≤ 1) (h3 : 1/8 ≤ b)
    (h4 : b ≤ 1) (he : |d-b| ≤ 1/10^47) :
    |1/d^2 - 1/b^2| ≤ 8192/10^47 := by
  have hd : 0 < d := by linarith
  have hb : 0 < b := by linarith
  have hm : (1/8:ℝ)^2*(1/8)^2 ≤ d^2*b^2 := by gcongr
  rw [show 1/d^2 - 1/b^2 = ((b-d)*(b+d))/(d^2*b^2) by field_simp; ring,
    abs_div,abs_mul,abs_of_pos (by positivity : 0 < d^2*b^2),abs_sub_comm b,
    div_le_iff₀ (by positivity)]
  refine le_trans (b:=(1:ℝ)/10^47*2) ?_ (by linarith)
  exact mul_le_mul he (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by norm_num)

def arg (i : ℕ) := A0*S^2 / (damp i)^2

theorem arg_ok (i : ℕ) (hi : i ≤ 3840) :
    R (arg i) ≤ 100 ∧ |R (arg i) - α₀*exp (X i)| ≤ 1/10^42 := by
  obtain ⟨hd,h1,h2,h3,h4⟩ := damp_ok i hi
  have hs := sp
  have hp : 0 < damp i := Nat.pos_of_ne_zero (fun h => by
    rw [h,R,Nat.cast_zero,zero_div] at h1; norm_num at h1)
  have hq := quotient (A0*S^2) (damp i^2) (by positivity)
  have ha : R A0 ≤ 7/5 := by norm_num [R,A0,S]
  have hb : R A0 ≤ α₀ ∧ α₀ ≤ R A0+1/10^46 := a_bounds
  have he : ((↑(A0*S^2:ℕ)):ℝ)/(↑(damp i^2:ℕ)*S:ℝ) =
      R A0*(1/(R (damp i))^2) := by
    have h' : 0 < (damp i:ℝ) := by exact_mod_cast hp
    unfold R; push_cast; field_simp
  rw [he] at hq
  have hL : 1/(R (damp i))^2 ≤ 64 := by
    have hpos : 0 < R (damp i) := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hU : 1/(exactD i)^2 ≤ 64 := by
    rw [div_le_iff₀ (by unfold exactD; positivity)]
    nlinarith
  have hpos : 0 < R (damp i) := by linarith
  have hbpos : 0 < exactD i := by linarith
  have hh : R A0*(1/(R (damp i))^2) ≤ (7:ℝ)/5*64 :=
    mul_le_mul ha hL (by positivity) (by norm_num)
  have hn := reciprocal_sq h1 h2 h3 h4 hd
  have he' : exp (X i) = 1/(exactD i)^2 := by
    unfold exactD
    rw [sq,← Real.exp_add,show -(X i/2)+-(X i/2) = -X i by ring,Real.exp_neg,one_div,inv_inv]
  change R (arg i) ≤ _ ∧ _ ≤ R (arg i) + _ at hq
  refine ⟨by linarith [hq.1],?_⟩
  rw [he']
  have hv : 1/(S:ℝ) ≤ 1/10^80 := by norm_num [S]
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp hn).1 (R_nonneg A0)
  have ht' := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 (R_nonneg A0)
  have hu := mul_le_mul_of_nonneg_right hb.1 (by positivity : 0 ≤ 1/(exactD i)^2)
  have hu' := mul_le_mul_of_nonneg_right hb.2 (by positivity : 0 ≤ 1/(exactD i)^2)
  exact abs_le.mpr (by constructor <;> linarith [hq.1,hq.2])

theorem base_ok (i : ℕ) (hi : i ≤ 3840) :
    |R (base i) - exactQ i| ≤ 3/10^42 ∧ R (base i) ≤ 1 ∧ exactQ i ≤ 1 := by
  obtain ⟨hx,hy⟩ := arg_ok i hi
  have he := approx false _ hx
  change |R (base i)-exp (-R (arg i))| ≤ _ at he
  have hw : exactQ i ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold α₀; positivity)) (exp_pos _).le
  refine ⟨(abs_sub_le _ (exp (-R (arg i))) _).trans ?_,iter_unit _ _ _,hw⟩
  have hz := Real.abs_exp_sub_one_le (x:=α₀*exp (X i)-R (arg i)) (by
    rw [abs_sub_comm]; exact hy.trans (by norm_num))
  rw [show exp (-R (arg i))-exactQ i = exactQ i*(exp (α₀*exp (X i)-R (arg i))-1) by
    unfold exactQ; rw [mul_sub,mul_one,← Real.exp_add]; congr 2; ring,abs_mul,
    abs_of_pos (show 0 < exactQ i from Real.exp_pos _)]
  have hz' := mul_le_of_le_one_left (abs_nonneg (exp (α₀*exp (X i)-R (arg i))-1)) hw
  rw [abs_sub_comm (R (arg i))] at hy
  linarith

#print axioms damp_ok
#print axioms angle_ok
#print axioms reciprocal_sq
#print axioms arg_ok
#print axioms base_ok
end
end OrbThetaNat

-- Poly
namespace OrbThetaNat
open Real
noncomputable section
set_option maxHeartbeats 900000

def tab : List (ℤ × ℤ) :=
    [(2,2),(4,-2),(4,-2),(6,0),(0,0),(8,2),(0,0),(8,2),
     (6,0),(0,0),(0,0),(12,0),(4,-2),(0,0),(0,0),(10,-2),
     (0,0),(12,0),(0,0),(0,0),(0,0),(0,0),(2,2),(16,-2)]

def code (r : Bool) (k : ℕ) : ℤ :=
  let z := tab[k]?.getD (0,0)
  if r then z.1 else z.2

theorem codeBound (r : Bool) (k : ℕ) (hk : k < 24) :
    |(code r k : ℝ)| ≤ 16 := by
  have h : ∀ b : Bool, ∀ j : Fin 24, |code b j| ≤ 16 := by decide +kernel
  exact_mod_cast h r ⟨k,hk⟩

def poly (r : Bool) (q : ℝ) := ∑ k ∈ Finset.range 24, (code r k:ℝ)*q^(k+1)

theorem poly_exact (r : Bool) (y : ℕ) :
    poly r (R y) = ((pos r y:ℝ)-neg r y)/(S:ℝ)^24 := by
  have hs := sp
  unfold poly R
  cases r <;> norm_num [Finset.sum_range_succ,code,tab,pos,neg,fpos,dpos,dneg,List.getElem?_cons_succ]
  all_goals field_simp
  ring

theorem poly_unit (r : Bool) {v : ℝ} (h0 : 0 ≤ v) (hu : v ≤ 1) : |poly r v| ≤ 384 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _k ∈ Finset.range 24, (16:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg h0 _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 hu)).trans
    (codeBound r k (Finset.mem_range.mp hk))

theorem poly_diff (r : Bool) {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1)
    (hv0 : 0 ≤ v) (hv : v ≤ 1) (he : |u-v| ≤ 3/10^42) :
    |poly r u - poly r v| ≤ 1/10^37 := by
  unfold poly
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ _k ∈ Finset.range 24, (16:ℝ)*(3/10^42*24*1)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hm : max |u| |v| ≤ 1 := max_le (by rwa [abs_of_nonneg hu0]) (by rwa [abs_of_nonneg hv0])
  have hmax : 0 ≤ max |u| |v| := (abs_nonneg _).trans (le_max_left _ _)
  have hh : ((↑(k+1:ℕ)):ℝ) ≤ 24 := by exact_mod_cast Nat.succ_le_of_lt hk'
  rw [← mul_sub,abs_mul]
  refine mul_le_mul (codeBound r k hk') ((abs_pow_sub_pow_le (a:=u) (b:=v) (n:=k+1)).trans ?_) (abs_nonneg _) (by norm_num)
  exact mul_le_mul (mul_le_mul he hh (by positivity) (by norm_num))
    (pow_le_one₀ hmax hm) (by positivity) (by norm_num)

def numerical (r : Bool) (i t : ℕ) :=
  (2*R (angle i t)-1)*poly r (R (base i))/R (damp i)
def mathematical (r : Bool) (i t : ℕ) :=
  exp (X i/2)*cos (Cx i t)*poly r (exactQ i)

theorem prod_error {a b c d x y : ℝ}
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (hy : |y| ≤ 384)
    (ha : 1/8 ≤ a) (hb : 1/8 ≤ b)
    (he : |a-b| ≤ 1/10^47) (hf : |c-d| ≤ 2/10^47) (hg : |x-y| ≤ 1/10^37) :
    |c*x/a - d*y/b| ≤ 1/10^33 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hi : 1/a ≤ 8 := by rw [div_le_iff₀ ha']; linarith
  have hj : 1/b ≤ 8 := by rw [div_le_iff₀ hb']; linarith
  have h1 : |c*(x-y)*(1/a)| ≤ 1*(1/10^37)*8 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/a)]
    gcongr
  have h2 : |(c-d)*y*(1/a)| ≤ 2/10^47*384*8 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/a)]
    gcongr
  have h3 : |d*y*(b-a)*(1/a)*(1/b)| ≤ 1*384*(1/10^47)*8*8 := by
    rw [abs_mul,abs_mul,abs_mul,abs_mul, abs_sub_comm b,abs_of_pos (by positivity : 0 < 1/a),
      abs_of_pos (by positivity : 0 < 1/b)]
    gcongr
  rw [show c*x/a-d*y/b = c*(x-y)*(1/a)+(c-d)*y*(1/a)+d*y*(b-a)*(1/a)*(1/b) by field_simp; ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans (by norm_num))

theorem numerical_ok (r : Bool) (i t : ℕ) (hi : i ≤ 3840) (ht : t ≤ 900000000) :
    |numerical r i t - mathematical r i t| ≤ 1/10^33 := by
  obtain ⟨hd,ha,_,hb,_⟩ := damp_ok i hi
  obtain ⟨hc,hc'⟩ := angle_ok i t hi ht
  obtain ⟨hq,hl,hm⟩ := base_ok i hi
  have h0 : 0 ≤ exactQ i := (Real.exp_pos _).le
  have hp := poly_diff r (R_nonneg _) hl h0 hm hq
  have he := prod_error hc' (Real.abs_cos_le_one _) (poly_unit r h0 hm) ha hb hd hc hp
  unfold numerical mathematical
  rw [exactD,Real.exp_neg,div_inv_eq_mul] at he
  convert he using 3
  ring

theorem chk_ok {den p n c v : ℕ} (hd : 0 < den) (h : chk den p n c v = true) :
    |10^21 * (((2*(c:ℝ)-S)*((p:ℝ)-n))/den) + 2*10^21 - v| ≤ 1 - 1/10^12 := by
  simp only [chk,Bool.and_eq_true,Nat.ble_eq] at h
  have hl := (Nat.cast_le (α:=ℝ)).mpr h.1
  have hu := (Nat.cast_le (α:=ℝ)).mpr h.2
  have hp : 0 < (den:ℝ) := by exact_mod_cast hd
  push_cast at hl hu
  refine abs_le.mpr ⟨?_,?_⟩
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hu]

theorem test_ok {i t v : ℕ} {r : Bool} (hi : i ≤ 3840) (ht : t ≤ 900000000)
    (h : test i t r v = true) :
    |10^21 * mathematical r i t + 2*10^21 - v| ≤ 1 := by
  have ha := (damp_ok i hi).2.1
  have hp : 0 < damp i := Nat.pos_of_ne_zero (fun h => by
    rw [h,R,Nat.cast_zero,zero_div] at ha; norm_num at ha)
  have hs := sp
  have hz : 0 < S := by exact_mod_cast sp
  unfold test at h
  have hc := chk_ok (by positivity) h
  have he : numerical r i t =
     (2*(angle i t:ℝ)-S)*((pos r (base i):ℝ)-neg r (base i))/↑(damp i*S^24:ℕ) := by
    have hp' : 0 < (damp i:ℝ) := by exact_mod_cast hp
    rw [numerical,poly_exact]
    unfold R
    push_cast
    field_simp
  rw [← he] at hc
  have hb := numerical_ok r i t hi ht
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2])

#print axioms codeBound
#print axioms poly_exact
#print axioms poly_unit
#print axioms poly_diff
#print axioms prod_error
#print axioms numerical_ok
#print axioms chk_ok
#print axioms test_ok

end
end OrbThetaNat

namespace OrbThetaNat
open Real OrbThetaComplete
noncomputable section
set_option maxHeartbeats 800000

def key (r : Bool) : ℤ := if r then 3 else 0

theorem code_eq (r : Bool) {k : ℕ} (hk : k < 24) :
    code r k = if key r = 3 then (coeffs ((k:ℤ)+1)).1 else (coeffs ((k:ℤ)+1)).2 := by
  have ht : tab = ((List.range 24).map fun i : ℕ => coeffs ((i:ℤ)+1)) :=
    coefficient_table.symm
  unfold code
  rw [ht,List.getElem?_eq_getElem (by simp [hk]),List.getElem_map,List.getElem_range]
  cases r <;> norm_num [key]

theorem math_eq (r : Bool) (i t : ℕ) :
    mathematical r i t = Quad.integrand t (key r) (X i) := by
  unfold mathematical Quad.integrand Cx poly
  push_cast
  refine congrArg (fun u => exp (X i/2)*cos ((t:ℝ)/10^8*X i)*u) ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [code_eq r (Finset.mem_range.mp hk),exactQ,← Real.exp_mul_natCast]
  push_cast
  unfold α₀ alpha
  rw [show -(2*π/√23)*exp (X i)*((k:ℝ)+1) = -(2*π/√23)*((k:ℝ)+1)*exp (X i) by ring]

theorem word_sound (r : Bool) {t : ℕ} (ht : t ≤ 900000000)
    (n i v : ℕ) (hi : i + 15*n ≤ 3855) (h : word i t r v n = true) :
    Quad.block n v (fun k => 10^21 * mathematical r (i+15*k) t) := by
  induction n generalizing i v with
  | zero => trivial
  | succ n ih =>
    rw [word,Bool.and_eq_true] at h
    rw [Quad.block]
    refine ⟨?_,?_⟩
    · simpa only [Nat.mul_zero,Nat.add_zero] using test_ok (by omega) ht h.1
    · convert ih (i+15) (v/10^23) (by omega) h.2 using 1
      funext k
      rw [show i+15*(k+1)=i+15+15*k by omega]

def sweep (i t : ℕ) (r : Bool) : List ℕ → Bool
  | [] => true
  | w::ws => word i t r w 16 && sweep (i+240) t r ws

theorem sweep_sound (r : Bool) {t : ℕ} (ht : t ≤ 900000000)
    (i : ℕ) (ws : List ℕ) (hi : i+240*ws.length ≤ 3855)
    (h : sweep i t r ws = true) :
    Quad.blocks ws (fun k => 10^21 * mathematical r (i+15*k) t) := by
  induction ws generalizing i with
  | nil => trivial
  | cons w ws ih =>
    rw [List.length_cons] at hi
    rw [sweep,Bool.and_eq_true] at h
    rw [Quad.blocks]
    refine ⟨word_sound r ht 16 i w (by omega) h.1,?_⟩
    convert ih (i+240) (by omega) h.2 using 1
    funext k
    rw [show i+15*(16+k)=i+240+15*k by omega]

def ok (j t : ℕ) (r : Bool) (ws : List ℕ) :=
  (j + 240*ws.length).ble 3855 && sweep j t r ws

def table (j t : ℕ) (r : Bool) : List (List ℕ) → Bool
  | [] => true
  | ws::ys => ok j t r ws && table (j+1) t r ys

theorem table_get (t : ℕ) (r : Bool) (xs : List (List ℕ))
    (j : ℕ) (h : table j t r xs = true) (k : ℕ) (hk : k < xs.length) :
    ok (j+k) t r xs[k] = true := by
  induction xs generalizing j k with
  | nil => simp at hk
  | cons ws xs ih =>
    rw [table,Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      rw [show j+k.succ=j+1+k by omega,List.getElem_cons_succ]
      exact ih (j+1) h.2 k (by simpa using hk)

theorem table_sound (r : Bool) {t : ℕ} (ht : t ≤ 900000000)
    (xs : List (List ℕ)) (h : table 0 t r xs = true) :
    Quad.cells xs t (key r) := by
  intro j hj
  have he := table_get t r xs 0 h j hj
  rw [Nat.zero_add,ok,Bool.and_eq_true,Nat.ble_eq] at he
  convert sweep_sound r ht j xs[j] he.1 he.2 using 1
  funext k
  rw [math_eq,X]
  push_cast
  rw [add_comm (j:ℝ)]

#print axioms code_eq
#print axioms math_eq
#print axioms word_sound
#print axioms sweep_sound
#print axioms table_get
#print axioms table_sound
end
end OrbThetaNat

namespace OrbThetaNat
open OrbThetaComplete
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cols (xs : List (List ℕ)) (len : xs.length = 16)
    (r : Bool) (t : ℕ) (ht : t ≤ 900000000)
    (h0 : ok 0 t r (xs[0]?.getD []) = true)
    (h1 : ok 1 t r (xs[1]?.getD []) = true)
    (h2 : ok 2 t r (xs[2]?.getD []) = true)
    (h3 : ok 3 t r (xs[3]?.getD []) = true)
    (h4 : ok 4 t r (xs[4]?.getD []) = true)
    (h5 : ok 5 t r (xs[5]?.getD []) = true)
    (h6 : ok 6 t r (xs[6]?.getD []) = true)
    (h7 : ok 7 t r (xs[7]?.getD []) = true)
    (h8 : ok 8 t r (xs[8]?.getD []) = true)
    (h9 : ok 9 t r (xs[9]?.getD []) = true)
    (h10 : ok 10 t r (xs[10]?.getD []) = true)
    (h11 : ok 11 t r (xs[11]?.getD []) = true)
    (h12 : ok 12 t r (xs[12]?.getD []) = true)
    (h13 : ok 13 t r (xs[13]?.getD []) = true)
    (h14 : ok 14 t r (xs[14]?.getD []) = true)
    (h15 : ok 15 t r (xs[15]?.getD []) = true)

    : Quad.cells xs t (key r) := by
  intro j hj
  have hh : ok j t r (xs[j]?.getD []) = true := by
    have hu : j < 16 := by omega
    interval_cases j <;> assumption
  rw [List.getElem?_eq_getElem hj] at hh
  change ok j t r xs[j] = true at hh
  rw [ok,Bool.and_eq_true,Nat.ble_eq] at hh
  convert sweep_sound r ht j xs[j] hh.1 hh.2 using 1
  funext k
  rw [math_eq,X]
  push_cast
  rw [add_comm (j:ℝ)]

#print axioms cols

theorem line0 :
    ok 0 287133975 true (Quad.gridFA[0]?.getD []) = true ∧
    ok 0 287133975 false (Quad.gridDA[0]?.getD []) = true ∧
    ok 0 287133995 true (Quad.gridFB[0]?.getD []) = true ∧
    ok 0 287133995 false (Quad.gridDB[0]?.getD []) = true ∧
    ok 0 574267970 true (Quad.gridFTwo[0]?.getD []) = true ∧
    ok 0 574267970 false (Quad.gridDTwo[0]?.getD []) = true ∧
    ok 0 861401955 true (Quad.gridFThree[0]?.getD []) = true ∧
    ok 0 861401955 false (Quad.gridDThree[0]?.getD []) = true := by
  have h : (ok 0 287133975 true (Quad.gridFA[0]?.getD []) &&
    (ok 0 287133975 false (Quad.gridDA[0]?.getD []) &&
    (ok 0 287133995 true (Quad.gridFB[0]?.getD []) &&
    (ok 0 287133995 false (Quad.gridDB[0]?.getD []) &&
    (ok 0 574267970 true (Quad.gridFTwo[0]?.getD []) &&
    (ok 0 574267970 false (Quad.gridDTwo[0]?.getD []) &&
    (ok 0 861401955 true (Quad.gridFThree[0]?.getD []) &&
    (ok 0 861401955 false (Quad.gridDThree[0]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line0

theorem line1 :
    ok 1 287133975 true (Quad.gridFA[1]?.getD []) = true ∧
    ok 1 287133975 false (Quad.gridDA[1]?.getD []) = true ∧
    ok 1 287133995 true (Quad.gridFB[1]?.getD []) = true ∧
    ok 1 287133995 false (Quad.gridDB[1]?.getD []) = true ∧
    ok 1 574267970 true (Quad.gridFTwo[1]?.getD []) = true ∧
    ok 1 574267970 false (Quad.gridDTwo[1]?.getD []) = true ∧
    ok 1 861401955 true (Quad.gridFThree[1]?.getD []) = true ∧
    ok 1 861401955 false (Quad.gridDThree[1]?.getD []) = true := by
  have h : (ok 1 287133975 true (Quad.gridFA[1]?.getD []) &&
    (ok 1 287133975 false (Quad.gridDA[1]?.getD []) &&
    (ok 1 287133995 true (Quad.gridFB[1]?.getD []) &&
    (ok 1 287133995 false (Quad.gridDB[1]?.getD []) &&
    (ok 1 574267970 true (Quad.gridFTwo[1]?.getD []) &&
    (ok 1 574267970 false (Quad.gridDTwo[1]?.getD []) &&
    (ok 1 861401955 true (Quad.gridFThree[1]?.getD []) &&
    (ok 1 861401955 false (Quad.gridDThree[1]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line1

theorem line2 :
    ok 2 287133975 true (Quad.gridFA[2]?.getD []) = true ∧
    ok 2 287133975 false (Quad.gridDA[2]?.getD []) = true ∧
    ok 2 287133995 true (Quad.gridFB[2]?.getD []) = true ∧
    ok 2 287133995 false (Quad.gridDB[2]?.getD []) = true ∧
    ok 2 574267970 true (Quad.gridFTwo[2]?.getD []) = true ∧
    ok 2 574267970 false (Quad.gridDTwo[2]?.getD []) = true ∧
    ok 2 861401955 true (Quad.gridFThree[2]?.getD []) = true ∧
    ok 2 861401955 false (Quad.gridDThree[2]?.getD []) = true := by
  have h : (ok 2 287133975 true (Quad.gridFA[2]?.getD []) &&
    (ok 2 287133975 false (Quad.gridDA[2]?.getD []) &&
    (ok 2 287133995 true (Quad.gridFB[2]?.getD []) &&
    (ok 2 287133995 false (Quad.gridDB[2]?.getD []) &&
    (ok 2 574267970 true (Quad.gridFTwo[2]?.getD []) &&
    (ok 2 574267970 false (Quad.gridDTwo[2]?.getD []) &&
    (ok 2 861401955 true (Quad.gridFThree[2]?.getD []) &&
    (ok 2 861401955 false (Quad.gridDThree[2]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line2

theorem line3 :
    ok 3 287133975 true (Quad.gridFA[3]?.getD []) = true ∧
    ok 3 287133975 false (Quad.gridDA[3]?.getD []) = true ∧
    ok 3 287133995 true (Quad.gridFB[3]?.getD []) = true ∧
    ok 3 287133995 false (Quad.gridDB[3]?.getD []) = true ∧
    ok 3 574267970 true (Quad.gridFTwo[3]?.getD []) = true ∧
    ok 3 574267970 false (Quad.gridDTwo[3]?.getD []) = true ∧
    ok 3 861401955 true (Quad.gridFThree[3]?.getD []) = true ∧
    ok 3 861401955 false (Quad.gridDThree[3]?.getD []) = true := by
  have h : (ok 3 287133975 true (Quad.gridFA[3]?.getD []) &&
    (ok 3 287133975 false (Quad.gridDA[3]?.getD []) &&
    (ok 3 287133995 true (Quad.gridFB[3]?.getD []) &&
    (ok 3 287133995 false (Quad.gridDB[3]?.getD []) &&
    (ok 3 574267970 true (Quad.gridFTwo[3]?.getD []) &&
    (ok 3 574267970 false (Quad.gridDTwo[3]?.getD []) &&
    (ok 3 861401955 true (Quad.gridFThree[3]?.getD []) &&
    (ok 3 861401955 false (Quad.gridDThree[3]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line3

theorem line4 :
    ok 4 287133975 true (Quad.gridFA[4]?.getD []) = true ∧
    ok 4 287133975 false (Quad.gridDA[4]?.getD []) = true ∧
    ok 4 287133995 true (Quad.gridFB[4]?.getD []) = true ∧
    ok 4 287133995 false (Quad.gridDB[4]?.getD []) = true ∧
    ok 4 574267970 true (Quad.gridFTwo[4]?.getD []) = true ∧
    ok 4 574267970 false (Quad.gridDTwo[4]?.getD []) = true ∧
    ok 4 861401955 true (Quad.gridFThree[4]?.getD []) = true ∧
    ok 4 861401955 false (Quad.gridDThree[4]?.getD []) = true := by
  have h : (ok 4 287133975 true (Quad.gridFA[4]?.getD []) &&
    (ok 4 287133975 false (Quad.gridDA[4]?.getD []) &&
    (ok 4 287133995 true (Quad.gridFB[4]?.getD []) &&
    (ok 4 287133995 false (Quad.gridDB[4]?.getD []) &&
    (ok 4 574267970 true (Quad.gridFTwo[4]?.getD []) &&
    (ok 4 574267970 false (Quad.gridDTwo[4]?.getD []) &&
    (ok 4 861401955 true (Quad.gridFThree[4]?.getD []) &&
    (ok 4 861401955 false (Quad.gridDThree[4]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line4

theorem line5 :
    ok 5 287133975 true (Quad.gridFA[5]?.getD []) = true ∧
    ok 5 287133975 false (Quad.gridDA[5]?.getD []) = true ∧
    ok 5 287133995 true (Quad.gridFB[5]?.getD []) = true ∧
    ok 5 287133995 false (Quad.gridDB[5]?.getD []) = true ∧
    ok 5 574267970 true (Quad.gridFTwo[5]?.getD []) = true ∧
    ok 5 574267970 false (Quad.gridDTwo[5]?.getD []) = true ∧
    ok 5 861401955 true (Quad.gridFThree[5]?.getD []) = true ∧
    ok 5 861401955 false (Quad.gridDThree[5]?.getD []) = true := by
  have h : (ok 5 287133975 true (Quad.gridFA[5]?.getD []) &&
    (ok 5 287133975 false (Quad.gridDA[5]?.getD []) &&
    (ok 5 287133995 true (Quad.gridFB[5]?.getD []) &&
    (ok 5 287133995 false (Quad.gridDB[5]?.getD []) &&
    (ok 5 574267970 true (Quad.gridFTwo[5]?.getD []) &&
    (ok 5 574267970 false (Quad.gridDTwo[5]?.getD []) &&
    (ok 5 861401955 true (Quad.gridFThree[5]?.getD []) &&
    (ok 5 861401955 false (Quad.gridDThree[5]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line5

theorem line6 :
    ok 6 287133975 true (Quad.gridFA[6]?.getD []) = true ∧
    ok 6 287133975 false (Quad.gridDA[6]?.getD []) = true ∧
    ok 6 287133995 true (Quad.gridFB[6]?.getD []) = true ∧
    ok 6 287133995 false (Quad.gridDB[6]?.getD []) = true ∧
    ok 6 574267970 true (Quad.gridFTwo[6]?.getD []) = true ∧
    ok 6 574267970 false (Quad.gridDTwo[6]?.getD []) = true ∧
    ok 6 861401955 true (Quad.gridFThree[6]?.getD []) = true ∧
    ok 6 861401955 false (Quad.gridDThree[6]?.getD []) = true := by
  have h : (ok 6 287133975 true (Quad.gridFA[6]?.getD []) &&
    (ok 6 287133975 false (Quad.gridDA[6]?.getD []) &&
    (ok 6 287133995 true (Quad.gridFB[6]?.getD []) &&
    (ok 6 287133995 false (Quad.gridDB[6]?.getD []) &&
    (ok 6 574267970 true (Quad.gridFTwo[6]?.getD []) &&
    (ok 6 574267970 false (Quad.gridDTwo[6]?.getD []) &&
    (ok 6 861401955 true (Quad.gridFThree[6]?.getD []) &&
    (ok 6 861401955 false (Quad.gridDThree[6]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line6

theorem line7 :
    ok 7 287133975 true (Quad.gridFA[7]?.getD []) = true ∧
    ok 7 287133975 false (Quad.gridDA[7]?.getD []) = true ∧
    ok 7 287133995 true (Quad.gridFB[7]?.getD []) = true ∧
    ok 7 287133995 false (Quad.gridDB[7]?.getD []) = true ∧
    ok 7 574267970 true (Quad.gridFTwo[7]?.getD []) = true ∧
    ok 7 574267970 false (Quad.gridDTwo[7]?.getD []) = true ∧
    ok 7 861401955 true (Quad.gridFThree[7]?.getD []) = true ∧
    ok 7 861401955 false (Quad.gridDThree[7]?.getD []) = true := by
  have h : (ok 7 287133975 true (Quad.gridFA[7]?.getD []) &&
    (ok 7 287133975 false (Quad.gridDA[7]?.getD []) &&
    (ok 7 287133995 true (Quad.gridFB[7]?.getD []) &&
    (ok 7 287133995 false (Quad.gridDB[7]?.getD []) &&
    (ok 7 574267970 true (Quad.gridFTwo[7]?.getD []) &&
    (ok 7 574267970 false (Quad.gridDTwo[7]?.getD []) &&
    (ok 7 861401955 true (Quad.gridFThree[7]?.getD []) &&
    (ok 7 861401955 false (Quad.gridDThree[7]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line7

theorem line8 :
    ok 8 287133975 true (Quad.gridFA[8]?.getD []) = true ∧
    ok 8 287133975 false (Quad.gridDA[8]?.getD []) = true ∧
    ok 8 287133995 true (Quad.gridFB[8]?.getD []) = true ∧
    ok 8 287133995 false (Quad.gridDB[8]?.getD []) = true ∧
    ok 8 574267970 true (Quad.gridFTwo[8]?.getD []) = true ∧
    ok 8 574267970 false (Quad.gridDTwo[8]?.getD []) = true ∧
    ok 8 861401955 true (Quad.gridFThree[8]?.getD []) = true ∧
    ok 8 861401955 false (Quad.gridDThree[8]?.getD []) = true := by
  have h : (ok 8 287133975 true (Quad.gridFA[8]?.getD []) &&
    (ok 8 287133975 false (Quad.gridDA[8]?.getD []) &&
    (ok 8 287133995 true (Quad.gridFB[8]?.getD []) &&
    (ok 8 287133995 false (Quad.gridDB[8]?.getD []) &&
    (ok 8 574267970 true (Quad.gridFTwo[8]?.getD []) &&
    (ok 8 574267970 false (Quad.gridDTwo[8]?.getD []) &&
    (ok 8 861401955 true (Quad.gridFThree[8]?.getD []) &&
    (ok 8 861401955 false (Quad.gridDThree[8]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line8

theorem line9 :
    ok 9 287133975 true (Quad.gridFA[9]?.getD []) = true ∧
    ok 9 287133975 false (Quad.gridDA[9]?.getD []) = true ∧
    ok 9 287133995 true (Quad.gridFB[9]?.getD []) = true ∧
    ok 9 287133995 false (Quad.gridDB[9]?.getD []) = true ∧
    ok 9 574267970 true (Quad.gridFTwo[9]?.getD []) = true ∧
    ok 9 574267970 false (Quad.gridDTwo[9]?.getD []) = true ∧
    ok 9 861401955 true (Quad.gridFThree[9]?.getD []) = true ∧
    ok 9 861401955 false (Quad.gridDThree[9]?.getD []) = true := by
  have h : (ok 9 287133975 true (Quad.gridFA[9]?.getD []) &&
    (ok 9 287133975 false (Quad.gridDA[9]?.getD []) &&
    (ok 9 287133995 true (Quad.gridFB[9]?.getD []) &&
    (ok 9 287133995 false (Quad.gridDB[9]?.getD []) &&
    (ok 9 574267970 true (Quad.gridFTwo[9]?.getD []) &&
    (ok 9 574267970 false (Quad.gridDTwo[9]?.getD []) &&
    (ok 9 861401955 true (Quad.gridFThree[9]?.getD []) &&
    (ok 9 861401955 false (Quad.gridDThree[9]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line9

theorem line10 :
    ok 10 287133975 true (Quad.gridFA[10]?.getD []) = true ∧
    ok 10 287133975 false (Quad.gridDA[10]?.getD []) = true ∧
    ok 10 287133995 true (Quad.gridFB[10]?.getD []) = true ∧
    ok 10 287133995 false (Quad.gridDB[10]?.getD []) = true ∧
    ok 10 574267970 true (Quad.gridFTwo[10]?.getD []) = true ∧
    ok 10 574267970 false (Quad.gridDTwo[10]?.getD []) = true ∧
    ok 10 861401955 true (Quad.gridFThree[10]?.getD []) = true ∧
    ok 10 861401955 false (Quad.gridDThree[10]?.getD []) = true := by
  have h : (ok 10 287133975 true (Quad.gridFA[10]?.getD []) &&
    (ok 10 287133975 false (Quad.gridDA[10]?.getD []) &&
    (ok 10 287133995 true (Quad.gridFB[10]?.getD []) &&
    (ok 10 287133995 false (Quad.gridDB[10]?.getD []) &&
    (ok 10 574267970 true (Quad.gridFTwo[10]?.getD []) &&
    (ok 10 574267970 false (Quad.gridDTwo[10]?.getD []) &&
    (ok 10 861401955 true (Quad.gridFThree[10]?.getD []) &&
    (ok 10 861401955 false (Quad.gridDThree[10]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line10

theorem line11 :
    ok 11 287133975 true (Quad.gridFA[11]?.getD []) = true ∧
    ok 11 287133975 false (Quad.gridDA[11]?.getD []) = true ∧
    ok 11 287133995 true (Quad.gridFB[11]?.getD []) = true ∧
    ok 11 287133995 false (Quad.gridDB[11]?.getD []) = true ∧
    ok 11 574267970 true (Quad.gridFTwo[11]?.getD []) = true ∧
    ok 11 574267970 false (Quad.gridDTwo[11]?.getD []) = true ∧
    ok 11 861401955 true (Quad.gridFThree[11]?.getD []) = true ∧
    ok 11 861401955 false (Quad.gridDThree[11]?.getD []) = true := by
  have h : (ok 11 287133975 true (Quad.gridFA[11]?.getD []) &&
    (ok 11 287133975 false (Quad.gridDA[11]?.getD []) &&
    (ok 11 287133995 true (Quad.gridFB[11]?.getD []) &&
    (ok 11 287133995 false (Quad.gridDB[11]?.getD []) &&
    (ok 11 574267970 true (Quad.gridFTwo[11]?.getD []) &&
    (ok 11 574267970 false (Quad.gridDTwo[11]?.getD []) &&
    (ok 11 861401955 true (Quad.gridFThree[11]?.getD []) &&
    (ok 11 861401955 false (Quad.gridDThree[11]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line11

theorem line12 :
    ok 12 287133975 true (Quad.gridFA[12]?.getD []) = true ∧
    ok 12 287133975 false (Quad.gridDA[12]?.getD []) = true ∧
    ok 12 287133995 true (Quad.gridFB[12]?.getD []) = true ∧
    ok 12 287133995 false (Quad.gridDB[12]?.getD []) = true ∧
    ok 12 574267970 true (Quad.gridFTwo[12]?.getD []) = true ∧
    ok 12 574267970 false (Quad.gridDTwo[12]?.getD []) = true ∧
    ok 12 861401955 true (Quad.gridFThree[12]?.getD []) = true ∧
    ok 12 861401955 false (Quad.gridDThree[12]?.getD []) = true := by
  have h : (ok 12 287133975 true (Quad.gridFA[12]?.getD []) &&
    (ok 12 287133975 false (Quad.gridDA[12]?.getD []) &&
    (ok 12 287133995 true (Quad.gridFB[12]?.getD []) &&
    (ok 12 287133995 false (Quad.gridDB[12]?.getD []) &&
    (ok 12 574267970 true (Quad.gridFTwo[12]?.getD []) &&
    (ok 12 574267970 false (Quad.gridDTwo[12]?.getD []) &&
    (ok 12 861401955 true (Quad.gridFThree[12]?.getD []) &&
    (ok 12 861401955 false (Quad.gridDThree[12]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line12

theorem line13 :
    ok 13 287133975 true (Quad.gridFA[13]?.getD []) = true ∧
    ok 13 287133975 false (Quad.gridDA[13]?.getD []) = true ∧
    ok 13 287133995 true (Quad.gridFB[13]?.getD []) = true ∧
    ok 13 287133995 false (Quad.gridDB[13]?.getD []) = true ∧
    ok 13 574267970 true (Quad.gridFTwo[13]?.getD []) = true ∧
    ok 13 574267970 false (Quad.gridDTwo[13]?.getD []) = true ∧
    ok 13 861401955 true (Quad.gridFThree[13]?.getD []) = true ∧
    ok 13 861401955 false (Quad.gridDThree[13]?.getD []) = true := by
  have h : (ok 13 287133975 true (Quad.gridFA[13]?.getD []) &&
    (ok 13 287133975 false (Quad.gridDA[13]?.getD []) &&
    (ok 13 287133995 true (Quad.gridFB[13]?.getD []) &&
    (ok 13 287133995 false (Quad.gridDB[13]?.getD []) &&
    (ok 13 574267970 true (Quad.gridFTwo[13]?.getD []) &&
    (ok 13 574267970 false (Quad.gridDTwo[13]?.getD []) &&
    (ok 13 861401955 true (Quad.gridFThree[13]?.getD []) &&
    (ok 13 861401955 false (Quad.gridDThree[13]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line13

theorem line14 :
    ok 14 287133975 true (Quad.gridFA[14]?.getD []) = true ∧
    ok 14 287133975 false (Quad.gridDA[14]?.getD []) = true ∧
    ok 14 287133995 true (Quad.gridFB[14]?.getD []) = true ∧
    ok 14 287133995 false (Quad.gridDB[14]?.getD []) = true ∧
    ok 14 574267970 true (Quad.gridFTwo[14]?.getD []) = true ∧
    ok 14 574267970 false (Quad.gridDTwo[14]?.getD []) = true ∧
    ok 14 861401955 true (Quad.gridFThree[14]?.getD []) = true ∧
    ok 14 861401955 false (Quad.gridDThree[14]?.getD []) = true := by
  have h : (ok 14 287133975 true (Quad.gridFA[14]?.getD []) &&
    (ok 14 287133975 false (Quad.gridDA[14]?.getD []) &&
    (ok 14 287133995 true (Quad.gridFB[14]?.getD []) &&
    (ok 14 287133995 false (Quad.gridDB[14]?.getD []) &&
    (ok 14 574267970 true (Quad.gridFTwo[14]?.getD []) &&
    (ok 14 574267970 false (Quad.gridDTwo[14]?.getD []) &&
    (ok 14 861401955 true (Quad.gridFThree[14]?.getD []) &&
    (ok 14 861401955 false (Quad.gridDThree[14]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line14

theorem line15 :
    ok 15 287133975 true (Quad.gridFA[15]?.getD []) = true ∧
    ok 15 287133975 false (Quad.gridDA[15]?.getD []) = true ∧
    ok 15 287133995 true (Quad.gridFB[15]?.getD []) = true ∧
    ok 15 287133995 false (Quad.gridDB[15]?.getD []) = true ∧
    ok 15 574267970 true (Quad.gridFTwo[15]?.getD []) = true ∧
    ok 15 574267970 false (Quad.gridDTwo[15]?.getD []) = true ∧
    ok 15 861401955 true (Quad.gridFThree[15]?.getD []) = true ∧
    ok 15 861401955 false (Quad.gridDThree[15]?.getD []) = true := by
  have h : (ok 15 287133975 true (Quad.gridFA[15]?.getD []) &&
    (ok 15 287133975 false (Quad.gridDA[15]?.getD []) &&
    (ok 15 287133995 true (Quad.gridFB[15]?.getD []) &&
    (ok 15 287133995 false (Quad.gridDB[15]?.getD []) &&
    (ok 15 574267970 true (Quad.gridFTwo[15]?.getD []) &&
    (ok 15 574267970 false (Quad.gridDTwo[15]?.getD []) &&
    (ok 15 861401955 true (Quad.gridFThree[15]?.getD []) &&
    (ok 15 861401955 false (Quad.gridDThree[15]?.getD []))))))))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact h
#print axioms line15

theorem certified : Cells where
  fa := cols Quad.gridFA rfl true 287133975 (by decide) line0.1 line1.1 line2.1 line3.1 line4.1 line5.1 line6.1 line7.1 line8.1 line9.1 line10.1 line11.1 line12.1 line13.1 line14.1 line15.1
  da := cols Quad.gridDA rfl false 287133975 (by decide) line0.2.1 line1.2.1 line2.2.1 line3.2.1 line4.2.1 line5.2.1 line6.2.1 line7.2.1 line8.2.1 line9.2.1 line10.2.1 line11.2.1 line12.2.1 line13.2.1 line14.2.1 line15.2.1
  fb := cols Quad.gridFB rfl true 287133995 (by decide) line0.2.2.1 line1.2.2.1 line2.2.2.1 line3.2.2.1 line4.2.2.1 line5.2.2.1 line6.2.2.1 line7.2.2.1 line8.2.2.1 line9.2.2.1 line10.2.2.1 line11.2.2.1 line12.2.2.1 line13.2.2.1 line14.2.2.1 line15.2.2.1
  db := cols Quad.gridDB rfl false 287133995 (by decide) line0.2.2.2.1 line1.2.2.2.1 line2.2.2.2.1 line3.2.2.2.1 line4.2.2.2.1 line5.2.2.2.1 line6.2.2.2.1 line7.2.2.2.1 line8.2.2.2.1 line9.2.2.2.1 line10.2.2.2.1 line11.2.2.2.1 line12.2.2.2.1 line13.2.2.2.1 line14.2.2.2.1 line15.2.2.2.1
  ftwo := cols Quad.gridFTwo rfl true 574267970 (by decide) line0.2.2.2.2.1 line1.2.2.2.2.1 line2.2.2.2.2.1 line3.2.2.2.2.1 line4.2.2.2.2.1 line5.2.2.2.2.1 line6.2.2.2.2.1 line7.2.2.2.2.1 line8.2.2.2.2.1 line9.2.2.2.2.1 line10.2.2.2.2.1 line11.2.2.2.2.1 line12.2.2.2.2.1 line13.2.2.2.2.1 line14.2.2.2.2.1 line15.2.2.2.2.1
  dtwo := cols Quad.gridDTwo rfl false 574267970 (by decide) line0.2.2.2.2.2.1 line1.2.2.2.2.2.1 line2.2.2.2.2.2.1 line3.2.2.2.2.2.1 line4.2.2.2.2.2.1 line5.2.2.2.2.2.1 line6.2.2.2.2.2.1 line7.2.2.2.2.2.1 line8.2.2.2.2.2.1 line9.2.2.2.2.2.1 line10.2.2.2.2.2.1 line11.2.2.2.2.2.1 line12.2.2.2.2.2.1 line13.2.2.2.2.2.1 line14.2.2.2.2.2.1 line15.2.2.2.2.2.1
  fthree := cols Quad.gridFThree rfl true 861401955 (by decide) line0.2.2.2.2.2.2.1 line1.2.2.2.2.2.2.1 line2.2.2.2.2.2.2.1 line3.2.2.2.2.2.2.1 line4.2.2.2.2.2.2.1 line5.2.2.2.2.2.2.1 line6.2.2.2.2.2.2.1 line7.2.2.2.2.2.2.1 line8.2.2.2.2.2.2.1 line9.2.2.2.2.2.2.1 line10.2.2.2.2.2.2.1 line11.2.2.2.2.2.2.1 line12.2.2.2.2.2.2.1 line13.2.2.2.2.2.2.1 line14.2.2.2.2.2.2.1 line15.2.2.2.2.2.2.1
  dthree := cols Quad.gridDThree rfl false 861401955 (by decide) line0.2.2.2.2.2.2.2 line1.2.2.2.2.2.2.2 line2.2.2.2.2.2.2.2 line3.2.2.2.2.2.2.2 line4.2.2.2.2.2.2.2 line5.2.2.2.2.2.2.2 line6.2.2.2.2.2.2.2 line7.2.2.2.2.2.2.2 line8.2.2.2.2.2.2.2 line9.2.2.2.2.2.2.2 line10.2.2.2.2.2.2.2 line11.2.2.2.2.2.2.2 line12.2.2.2.2.2.2.2 line13.2.2.2.2.2.2.2 line14.2.2.2.2.2.2.2 line15.2.2.2.2.2.2.2

theorem nodes : Nodes := certified.nodes
#print axioms certified
#print axioms nodes
end OrbThetaNat

namespace OrbThetaComplete
open Set Filter Topology
noncomputable section
theorem first_pole :
    (∃ t ∈ Ioo left right, analyticRow 3 (axis t) = 0 ∧ analyticRow 0 (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt (analyticRow 3) (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t), logDeriv (analyticRow 0) w - logDeriv (analyticRow 3) w =
          -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, analyticRow 3 (axis t) ≠ 0 ∧ analyticRow 0 (axis t) ≠ 0) :=
  analytic_pole OrbThetaNat.nodes
#print axioms first_pole

theorem series_pole {F D K : ℂ → ℂ} (h : HalfPlane F D K) :
    (∃ t ∈ Ioo left right, F (axis t) = 0 ∧ D (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt F (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t), primary F K w = -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, F (axis t) ≠ 0 ∧ D (axis t) ≠ 0) :=
  halfPlane_pole h OrbThetaNat.nodes
#print axioms series_pole

theorem germ_pole {F D K : ℂ → ℂ} (h : ArithmeticGerms F D K) :
    (∃ t ∈ Ioo left right, F (axis t) = 0 ∧ D (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt F (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t), primary F K w = -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, F (axis t) ≠ 0 ∧ D (axis t) ≠ 0) :=
  arithmetic_pole h OrbThetaNat.nodes
#print axioms germ_pole

end
end OrbThetaComplete

/- Historical arithmetic bridge. The normalization of the completed base
is reconstructed from the public continued identity and the pair Mellin
transform, as in DedekindDiscriminant23CompletedProduct. -/
namespace OrbThetaField
open Set Filter Topology MeasureTheory
open scoped NumberField nonZeroDivisors
open NumberField NumberField.InfinitePlace FieldTarget
open DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.AbelianQuotient.Theta
open DedekindZetaZeroFree.Hecke
open OrbThetaComplete
noncomputable section
set_option maxHeartbeats 900000

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
local notation "c₂" => discriminant23NormTwoClass

theorem gammaF (w : ℂ) : zetaGammaFactor F23 w = oldGamma w := by
  let : IsTotallyComplex F23 := discriminant23_quadratic_totallyComplex
  have hReal := IsTotallyComplex.nrRealPlaces_eq_zero F23
  have hComplex : nrComplexPlaces F23 = 1 := by
    have h := discriminant23_quadratic_place_count
    rwa [card_eq_nrRealPlaces_add_nrComplexPlaces,hReal,zero_add] at h
  unfold zetaGammaFactor oldGamma
  rw [hReal,hComplex,discriminant23_quadratic_discriminant]
  norm_num

theorem principal : discriminant23PrincipalForm = q₀ := by
  funext x y
  unfold discriminant23PrincipalForm q₀
  ring

theorem other : discriminant23OtherForm = q₁ := by
  funext x y
  unfold discriminant23OtherForm q₁
  ring

theorem baseFold (w : ℂ) :
    (idealClassThetaPair F23 1).Λ₀ w = oldFold q₀ w := by
  rw [discriminant23_classLambdaZero_eq_fold,oldFold]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [discriminant23ClassKernel,ite_true,principal]
  rfl

theorem classFold (w : ℂ) :
    (idealClassThetaPair F23 c₂).Λ₀ w = oldFold q₁ w := by
  rw [discriminant23_classLambdaZero_eq_fold,oldFold]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [discriminant23ClassKernel,ite_eq_right discriminant23_normTwoClass_ne_one,other]
  rfl

theorem base_right (w : ℂ) (hw : 1 < w.re) :
    oldGamma w * dedekindZeta F23 w = oldTotal w - 3 / (w*(1-w)) := by
  have h0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : w ≠ 1 := by rintro rfl; norm_num at hw
  have he : 1-w ≠ 0 := sub_ne_zero.mpr h1.symm
  let P := mixedThetaPair F23
  have hM : P.Λ w = zetaGammaFactor F23 w * dedekindZeta F23 w :=
    (P.hasMellin hw).2.symm.trans (hasMellin_mixedThetaPair F23 hw).2
  have hP : P.Λ w = P.Λ₀ w - P.f₀/(w*(1-w)) := by
    have hk : P.k = 1 := rfl
    have hε : P.ε = 1 := rfl
    have hg : P.g₀ = P.f₀ := mixedThetaPair_global_g₀_eq_f₀ F23
    rw [WeakFEPair.Λ,hk,hε,hg,Complex.ofReal_one,smul_eq_mul,smul_eq_mul]
    field_simp [h0,he]
    ring
  have hB : w*(1-w)*P.Λ₀ w - P.f₀ = w*(1-w)*oldTotal w - 3 := by
    have h := discriminant23_continued_completed_base w
    rw [discriminant23TotalFold,baseFold,classFold] at h
    exact h
  rw [← gammaF,← hM,hP]
  apply mul_left_cancel₀ (mul_ne_zero h0 he)
  rw [mul_sub (w*(1-w)),mul_sub (w*(1-w)),mul_div_cancel₀ _ (mul_ne_zero h0 he),mul_div_cancel₀ _ (mul_ne_zero h0 he)]
  exact hB

theorem char_right (w : ℂ) (hw : 1 < w.re) :
    oldGamma w * discriminant23ClassSeries 1 w = oldCharacter w := by
  rw [← gammaF,discriminant23_completed_character_eq_fold (Or.inl rfl) hw,
    discriminant23CharacterFold,baseFold,classFold,oldCharacter]

#print axioms principal
#print axioms other
#print axioms gammaF
#print axioms baseFold
#print axioms classFold
#print axioms base_right
#print axioms char_right

/-- On the half-plane of convergence the chosen analytic continuation is
equal to the original Dedekind series. -/
def continued (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  Classical.choose (zetaContinuation K)

theorem continued_spec (K : Type) [Field K] [NumberField K] :
    DifferentiableOn ℂ (continued K) ({1}ᶜ : Set ℂ) ∧
    ∀ w : ℂ, 1 < w.re → continued K w = dedekindZeta K w :=
  Classical.choose_spec (zetaContinuation K)

theorem fields : HalfPlane (continued F23) discriminant23ClassFactor (continued L23) :=
  of_series (C₁:=discriminant23ClassSeries 1) (C₂:=discriminant23ClassSeries 2)
    (continued_spec F23).1 (continued_spec L23).1 discriminant23_classFactor_entire
    (continued_spec F23).2 (continued_spec L23).2
    (fun _ hw => discriminant23_classFactor_eq_classSeries (Or.inl rfl) hw)
    (fun _ hw => discriminant23_classFactor_eq_classSeries (Or.inr rfl) hw)
    base_right char_right (fun _ hw => discriminant23_dedekindZeta_eq_classSeries hw)

#print axioms continued_spec
#print axioms fields
end
end OrbThetaField


namespace OrbThetaField
open Set Filter Topology FieldTarget OrbThetaComplete
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Proposition B.1 for the continued Dedekind functions and the nontrivial
class factor. The analytic remainder specifies the complete principal part. -/
theorem theta_pole :
    (∃ t ∈ Ioo left right, continued F23 (axis t) = 0 ∧
      discriminant23ClassFactor (axis t) ≠ 0 ∧
      ∃ n : ℕ, Odd n ∧ 0 < n ∧ analyticOrderAt (continued F23) (axis t) = (n:ℕ∞) ∧
        ∃ R : ℂ → ℂ, AnalyticAt ℂ R (axis t) ∧
          ∀ᶠ w in 𝓝[≠] (axis t),
            primary (continued F23) (continued L23) w = -(n:ℂ)/(w-axis t) + R w) ∧
    (∀ t ∈ harmonics, continued F23 (axis t) ≠ 0 ∧
      discriminant23ClassFactor (axis t) ≠ 0) :=
  series_pole fields

#print axioms theta_pole
end OrbThetaField
