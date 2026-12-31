import Chain
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter Topology
noncomputable section
namespace OrbMean30
def r : ℝ := 15/16
def d : ℝ := 1/16
def tent (x : ℝ) := max 0 (min (x-r) (1-r*x))
def up (t : ℝ) := 1/(r+t)
def lo (t : ℝ) := r/(1-t)
def target (t : ℝ) := (up t-lo t)/6

theorem bounds (x : ℝ) : tent x ∈ Icc 0 d := by
  refine ⟨le_max_left _ _,max_le (by unfold d; norm_num) ?_⟩
  unfold r d
  rcases le_total x 1 with h|h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem endpoints {t : ℝ} (ht : t ∈ Icc 0 d) :
    r ≤ lo t ∧ lo t ≤ 1 ∧ 1 ≤ up t ∧ up t ≤ 16/15 := by
  unfold lo up r
  unfold d at ht
  have a := ht.1
  have b := ht.2
  have hp : 0 < 1-t := by linarith
  have hq : 0 < 15/16+t := by linarith
  rw [le_div_iff₀ hp,div_le_iff₀ hp,le_div_iff₀ hq,div_le_iff₀ hq]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def layer (p w : ℝ) := Set.indicator {t : ℝ | t ≤ tent (1/p)} (fun _ => w)
theorem split (p w t : ℝ) (hp : 0 < p) (ht : t ∈ Ioc 0 d) (hne : t ≠ 1-r*(1/p)) :
    layer p w t = (if p ≤ up t then w else 0) - (if p ≤ lo t then w else 0) := by
  have h0 := ht.1
  have h1 := ht.2
  have h2 : 0 < 1-t := by unfold d at h1; linarith
  have h3 : 0 < r+t := by unfold r; positivity
  have hu : p ≤ up t ↔ t ≤ 1/p-r := by
    unfold up
    rw [le_div_iff₀ h3,le_sub_iff_add_le,le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  have hl : p ≤ lo t ↔ 1-r*(1/p) < t := by
    unfold lo
    rw [le_div_iff₀ h2, ← mul_div_assoc, mul_one]
    rw [show 1-r/p < t ↔ 1-t < r/p by constructor <;> intro h <;> linarith, lt_div_iff₀ hp]
    have hn : p*(1-t) ≠ r := by
      intro h
      apply hne
      rw [← mul_div_assoc,mul_one,show r/p = 1-t from (div_eq_iff hp.ne').mpr (by linarith)]
      ring
    rw [mul_comm (1-t)]
    exact ⟨fun h => lt_of_le_of_ne h hn,fun h => h.le⟩
  have hsub : lo t ≤ up t := by
    obtain ⟨_,a,b,_⟩ := endpoints (show t ∈ Icc 0 d from ⟨h0.le,h1⟩)
    exact a.trans b
  have he : t ≤ tent (1/p) ↔ p ≤ up t ∧ ¬p ≤ lo t := by
    rw [hu,hl,not_lt,tent,le_max_iff,le_min_iff]
    simp [not_le.mpr h0]
  unfold layer
  simp only [Set.indicator,Set.mem_ofPred_eq,he]
  by_cases hl' : p ≤ lo t
  · simp [hl',hl'.trans hsub]
  · simp [hl']

theorem int_target : (∫ t in (0:ℝ)..d, target t) = Real.log (16/15)/96 := by
  have h1 : IntervalIntegrable up volume 0 d := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by unfold d; norm_num)
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => by change r+t ≠ 0; have := ht.1; unfold r; positivity)
  have h2 : IntervalIntegrable lo volume 0 d := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by unfold d; norm_num)
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => by change 1-t ≠ 0; have := ht.2; unfold d at this; linarith)
  unfold target
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub h1 h2]
  have hu : (∫ t in (0:ℝ)..d, up t) = Real.log (16/15) := by
    unfold up
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) r,
      integral_one_div_of_pos (by unfold r; norm_num) (by unfold r d; norm_num)]
    norm_num [r,d]
  have hl : (∫ t in (0:ℝ)..d, lo t) = r*Real.log (16/15) := by
    unfold lo
    simp_rw [show ∀ t : ℝ, r/(1-t) = r*(1/(1-t)) from fun t => by ring]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => 1/x) 1,
      integral_one_div_of_pos (by unfold d; norm_num) (by norm_num)]
    norm_num [d]
  rw [hu,hl]
  unfold r
  ring

variable {ι : Type*}
def cdf (s : Finset ι) (p w : ι → ℝ) (v : ℝ) := ∑ i ∈ s, if p i ≤ v then w i else 0

theorem price (s : Finset ι) (p w : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i)
    (ε : ℝ) (hc : ∀ v ∈ Icc r (16/15), |cdf s p w v-v/6| ≤ ε) :
    |(∑ i ∈ s, w i * tent (1/p i)) - Real.log (16/15)/96| ≤ ε/8 := by
  have hd : 0 ≤ d := by unfold d; norm_num
  have hI (i : ι) (_ : i ∈ s) : IntervalIntegrable (layer (p i) (w i)) volume 0 d := by
    rw [intervalIntegrable_iff]
    have hconst : IntegrableOn (fun _ : ℝ => w i) (Set.uIoc 0 d) volume :=
      integrableOn_const
    exact hconst.indicator measurableSet_Iic
  let f := fun t => ∑ i ∈ s, layer (p i) (w i) t
  have hf : IntervalIntegrable f volume 0 d := by
    have eq : f = ∑ i ∈ s, layer (p i) (w i) := by ext t; simp [f,Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum s (f := fun i => layer (p i) (w i)) hI
  have hg : IntervalIntegrable target volume 0 d := by
    apply ContinuousOn.intervalIntegrable_of_Icc hd
    unfold target up lo
    apply ContinuousOn.div_const
    apply ContinuousOn.sub
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun t ht => by change r+t ≠ 0; have := ht.1; unfold r; positivity)
    · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun t ht => by change 1-t ≠ 0; have := ht.2; unfold d at this; linarith)
  have he : (∫ t in (0:ℝ)..d, f t) = ∑ i ∈ s, w i * tent (1/p i) := by
    unfold f
    rw [intervalIntegral.integral_finsetSum hI]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold layer
    rw [intervalIntegral.integral_indicator (bounds (1/p i)),intervalIntegral.integral_const]
    simp [mul_comm]
  rw [← he,← int_target,← intervalIntegral.integral_sub hf hg,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := 2*ε) _).trans
  · rw [sub_zero,abs_of_nonneg hd]; unfold d; exact le_of_eq (by ring)
  have hae : ∀ᵐ t : ℝ, ∀ i ∈ (↑s : Set ι), t ≠ 1-r*(1/p i) := by
    rw [ae_ball_iff (Finset.countable_toSet s)]
    exact fun i _ => volume.ae_ne _
  filter_upwards [hae] with t ht ht'
  rw [uIoc_of_le hd] at ht'
  have hl : f t = cdf s p w (up t) - cdf s p w (lo t) := by
    unfold f cdf
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi => split _ _ _ (hp i hi) ht' (ht i hi))
  obtain ⟨h1,h2,h3,h4⟩ := endpoints (show t ∈ Icc 0 d from ⟨ht'.1.le,ht'.2⟩)
  have a := abs_le.mp (hc _ ⟨h1,h2.trans (h3.trans h4)⟩)
  have b := abs_le.mp (hc _ ⟨h1.trans (h2.trans h3),h4⟩)
  rw [Real.norm_eq_abs,hl,target]
  apply abs_le.mpr
  constructor <;> linarith
#print axioms price
#print axioms int_target

theorem mean_of_count (θ : ℝ → ℝ) (s : ℝ → Finset ι) (p w : ι → ℝ)
    (hp : ∀ i, 0 < p i)
    (hid : ∀ X : ℝ, 0 < X → ∀ v ∈ Icc r (16/15),
      (∑ i ∈ s X, if p i ≤ X*v then w i else 0) = θ (X*v))
    (hθ : Tendsto (fun X => θ X / X) atTop (𝓝 (1/6))) :
    Tendsto (fun X => (∑ i ∈ s X, w i * tent (X / p i))/X)
      atTop (𝓝 (Real.log (16/15)/96)) := by
  rw [Metric.tendsto_atTop] at hθ ⊢
  intro ε he
  obtain ⟨N,hN⟩ := hθ ε he
  refine ⟨max 1 (2*N),?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hX)
  have hn : 2*N ≤ X := (le_max_right _ _).trans hX
  have h (v : ℝ) (hv : v ∈ Icc r (16/15)) :
      |cdf (s X) (fun i => p i / X) (fun i => w i / X) v - v/6| ≤ 2*ε := by
    have hvl := hv.1
    unfold r at hvl
    have hvp : 0 < v := by linarith
    have hi := hN (X*v) (by nlinarith)
    rw [Real.dist_eq] at hi
    have hc : cdf (s X) (fun i => p i / X) (fun i => w i / X) v = θ (X*v)/X := by
      unfold cdf
      rw [← hid _ hx _ hv,Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [div_le_iff₀ hx,mul_comm v X]
      split <;> simp
    rw [hc, show θ (X*v)/X - v/6 = v*(θ (X*v)/(X*v)-1/6) by field_simp,
      abs_mul,abs_of_pos hvp]
    exact mul_le_mul (by linarith [hv.2]) hi.le (abs_nonneg _) (by norm_num)
  have ht := price (s X) (fun i => p i/X) (fun i => w i/X)
    (fun i _ => div_pos (hp i) hx) (2*ε) h
  rw [Real.dist_eq]
  have eq : (∑ i ∈ s X, w i * tent (X/p i))/X =
      ∑ i ∈ s X, (w i/X)*tent (1/(p i/X)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [one_div, inv_div]
    ring
  rw [eq]
  exact ht.trans_lt (by linarith)
#print axioms mean_of_count

namespace Quad
open Finset

def line (v e : ℝ) (i : ℕ) := v + i*e
def trap (l : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range l, (f i + f (i+1))/2

theorem square (l : ℕ) (v e : ℝ) :
    trap l (fun i => line v e i ^ 2) =
      l*v^2 + (l:ℝ)^2*v*e + ((l:ℝ)^3/3+(l:ℝ)/6)*e^2 := by
  induction l with
  | zero => simp [trap]
  | succ l ih =>
    unfold trap at *
    rw [sum_range_succ,ih]
    unfold line
    push_cast
    ring

theorem linear (l : ℕ) (v e : ℝ) :
    trap l (line v e) = l*v + (l:ℝ)^2*e/2 := by
  induction l with
  | zero => simp [trap]
  | succ l ih =>
    unfold trap at *
    rw [sum_range_succ,ih]
    unfold line
    push_cast
    ring

theorem quadrature (l : ℕ) (hl : 0 < l) (v w : ℝ) :
    let f := fun i => line v ((w-v)/l) i ^ 2
    let g := line (v^2) ((w^2-v^2)/l)
    trap l f = l/3*(v^2+v*w+w^2)+(v-w)^2/(6*l) ∧
    trap l g = l*(v^2+w^2)/2 ∧
    trap l f ≤ trap l g ∧ trap l g ≤ 3*trap l f := by
  intro f g
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hf : trap l f = l/3*(v^2+v*w+w^2)+(v-w)^2/(6*l) := by
    unfold f
    rw [square]
    field_simp
    ring
  have hg : trap l g = l*(v^2+w^2)/2 := by unfold g; rw [linear]; field_simp; ring
  refine ⟨hf,hg,?_,?_⟩
  · rw [hf,hg]
    field_simp
    linarith only [mul_nonneg (show 0 ≤ (l:ℝ)^2-1 by nlinarith) (sq_nonneg (v-w))]
  · rw [hf,hg]
    linarith only [mul_nonneg hp.le (sq_nonneg (v+w)), div_nonneg (sq_nonneg (v-w)) (by positivity : 0 ≤ 6*(l:ℝ))]

variable {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
def energy (x : ι → ℝ) := ∑ i ∈ s, w i*x i^2

theorem triangle (hw : ∀ i ∈ s, 0 ≤ w i) :
    √(energy s w (fun i => a i+b i)) ≤ √(energy s w a)+√(energy s w b) := by
  have hn (f : ι → ℝ) : 0 ≤ energy s w f :=
    sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hcs : (∑ i ∈ s, w i*a i*b i)^2 ≤ energy s w a*energy s w b := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
    · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    · exact fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    · exact fun i _ => le_of_eq (by ring)
  have hcross := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (hn a)] at hcross
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt (hn a),Real.sq_sqrt (hn b)]
  have eq : energy s w (fun i => a i+b i) = energy s w a +
      2*(∑ i ∈ s, w i*a i*b i) + energy s w b := by
    unfold energy
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  linarith only [eq,hcross]

theorem stability (hw : ∀ i ∈ s, 0 ≤ w i) :
    |√(energy s w a) - √(energy s w b)| ≤ √(energy s w (fun i => a i-b i)) := by
  have h1 := triangle s w (fun i => a i-b i) b hw
  have h2 := triangle s w (fun i => b i-a i) a hw
  simp only [sub_add_cancel] at h1 h2
  have e : energy s w (fun i => b i-a i) = energy s w (fun i => a i-b i) :=
    sum_congr rfl (fun i _ => by rw [sub_sq_comm])
  rw [e] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms quadrature
#print axioms stability

def integrate (l : ℕ) (h f : ℕ → ℝ) := trap l (fun i => h i*f i)

theorem weighted (l : ℕ) (hl : 0 < l) (v w : ℝ) (h : ℕ → ℝ)
    {m M : ℝ} (hm : 0 < m) (hb : ∀ i ≤ l, m ≤ h i ∧ h i ≤ M) :
    let f := fun i => line v ((w-v)/l) i ^ 2
    let g := line (v^2) ((w^2-v^2)/l)
    integrate l h f ≤ integrate l h g ∧
    integrate l h g ≤ 3*(M/m)*integrate l h f := by
  intro f g
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl
  have hpM := hm.trans_le ((hb l le_rfl).1.trans (hb l le_rfl).2)
  have mono (i : ℕ) (hi : i ≤ l) : f i ≤ g i := by
    unfold f g line
    have hi' : (i:ℝ) ≤ l := by exact_mod_cast hi
    field_simp
    linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hi')) (sq_nonneg (v-w))]
  have inte (a b : ℕ → ℝ) (he : ∀ i ≤ l, a i ≤ b i) : trap l a ≤ trap l b := by
    refine sum_le_sum (fun i hi => ?_)
    have hit := mem_range.mp hi
    exact div_le_div_of_nonneg_right (add_le_add (he i hit.le) (he (i+1) hit)) (by norm_num)
  have cmp (x : ℕ → ℝ) (r : ℝ) : trap l (fun i => r*x i) = r*trap l x := by
    unfold trap
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  constructor
  · exact inte _ _ (fun i hi => mul_le_mul_of_nonneg_left (mono i hi) (hm.le.trans (hb i hi).1))
  have hlow : m*trap l f ≤ integrate l h f := by
    rw [← cmp]
    exact inte _ _ (fun i hi => mul_le_mul_of_nonneg_right (hb i hi).1 (sq_nonneg _))
  have hhigh : integrate l h g ≤ M*trap l g := by
    rw [← cmp]
    exact inte _ _ (fun i hi => mul_le_mul_of_nonneg_right (hb i hi).2
      ((sq_nonneg _).trans (mono i hi)))
  calc
    _ ≤ M*trap l g := hhigh
    _ ≤ M*(3*trap l f) := mul_le_mul_of_nonneg_left (quadrature l hl v w).2.2.2 hpM.le
    _ = 3*(M/m)*(m*trap l f) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
#print axioms weighted

end Quad


namespace Crossing
open Real
def w (δ y : ℝ) := (1-exp (-2*δ*y))/δ
def mean (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t
def X (t : ℝ) := t-1/2
def weight (z : ℝ) := if z ≤ 1 then z^2*(6-8*z+3*z^2) else 1

theorem defect {z δ : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ δ) (hl : 1-z ≤ δ) :
    |1-weight z| ≤ 4*δ^3 := by
  unfold weight
  split
  · rename_i h
    rw [show 1-z^2*(6-8*z+3*z^2) = (1+3*z)*(1-z)^3 by ring,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h) 3))]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (sub_nonneg.mpr h) hl 3)
      (pow_nonneg (sub_nonneg.mpr h) 3) (by norm_num)
  · simp only [sub_self,abs_zero]; positivity

theorem secant {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (x y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hle : x ≤ y) :
    2*exp (-2)*(y-x) ≤ w δ y - w δ x := by
  have h := Real.add_one_le_exp (-2*δ*x - -2*δ*y)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  have h2 : exp (-2) ≤ exp (-2*δ*y) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hy.2 hd.le])
  unfold w
  rw [← sub_div,le_div_iff₀ hd]
  linarith only [h,mul_le_mul_of_nonneg_right h2 (mul_nonneg hd.le (sub_nonneg.mpr hle))]

theorem wbound {δ : ℝ} (hd : 0 < δ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ w δ x ∧ w δ x ≤ 2 := by
  unfold w
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hd.le hx.1]))) hd.le
  · rw [div_le_iff₀ hd]
    nlinarith [Real.add_one_le_exp (-2*δ*x),mul_le_mul_of_nonneg_left hx.2 hd.le]

theorem mean_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    mean (fun y => f y - g y) = mean f - mean g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem mean_mul (a : ℝ) (f : ℝ → ℝ) : mean (fun y => a*f y) = a*mean f :=
  intervalIntegral.integral_const_mul _ _

theorem mean_const (a : ℝ) : mean (fun _ => a) = a := by simp [mean]
theorem mean_X : mean X = 0 := by
  unfold X
  rw [mean_sub (fun t : ℝ => t) _ continuous_id continuous_const,mean_const]
  unfold mean
  rw [integral_id]
  norm_num

theorem mean_sq : mean (fun t => X t ^ 2) = 1/12 := by
  have he : (fun t => X t ^ 2) = (fun t : ℝ => (t^2-t)-(-(1/4))) := by
    funext t; unfold X; ring
  rw [he,mean_sub _ _ (by fun_prop) continuous_const,
    mean_sub _ (fun t : ℝ => t) (by fun_prop) continuous_id,mean_const]
  unfold mean
  rw [integral_pow,integral_id]
  norm_num

theorem bound_mean {f : ℝ → ℝ} {C : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) :
    |mean f| ≤ C := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := f) (C := C) (fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      exact (Real.norm_eq_abs _).trans_le (h x ⟨hx.1.le,hx.2⟩))
  simpa [mean,Real.norm_eq_abs] using he

theorem covariance {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    exp (-2)/6 ≤ mean (fun y => w δ y*X y) := by
  have hw : Continuous (w δ) := by unfold w; fun_prop
  have hx : Continuous X := by unfold X; fun_prop
  have h : mean (fun y => 2*exp (-2)*X y^2) ≤
      mean (fun y => w δ y*X y - w δ (1/2)*X y) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous (fun y => 2*exp (-2)*X y^2) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun y => w δ y*X y - w δ (1/2)*X y) by fun_prop).intervalIntegrable _ _)
    intro y hy
    have hh : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    unfold X
    rcases le_total (1/2 : ℝ) y with h|h
    · linarith only [mul_le_mul_of_nonneg_right (secant hd hu _ _ hh hy h) (sub_nonneg.mpr h)]
    · linarith only [mul_le_mul_of_nonneg_right (secant hd hu _ _ hy hh h) (sub_nonneg.mpr h)]
  rw [mean_mul,mean_sq,mean_sub _ _ (by fun_prop) (by fun_prop),mean_mul (w δ (1/2)),mean_X] at h
  linarith only [h]

theorem reconstruction {δ E a b : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (g : ℝ → ℝ) (hg : Continuous g)
    (localFit : ∀ y ∈ Icc (0:ℝ) 1, |g y-a-b*X y| ≤ E) :
    ∀ y ∈ Icc (0:ℝ) 1, |g y| ≤ |mean g| + 2*E +
      (|mean (fun v => w δ v*g v)| + 2*|mean g| + 4*E)/(exp (-2)/6) := by
  have hw : Continuous (w δ) := by unfold w; fun_prop
  have hx : Continuous X := by unfold X; fun_prop
  have h1 := bound_mean (f := fun y => g y-a-b*X y) localFit
  rw [mean_sub _ _ (by fun_prop) (by fun_prop),mean_sub _ _ hg continuous_const,
    mean_const,mean_mul,mean_X,mul_zero,sub_zero] at h1
  have ha : |a| ≤ |mean g| + E := by
    have h := abs_sub_le a (mean g) 0
    rw [sub_zero,sub_zero,abs_sub_comm a] at h
    linarith
  have hw2 : |mean (w δ)| ≤ 2 := bound_mean (fun y hy => by
    rw [abs_of_nonneg (wbound hd hy).1]; exact (wbound hd hy).2)
  have h2 : |mean (fun y => (w δ y*g y-a*w δ y)-b*(w δ y*X y))| ≤ 2*E := by
    apply bound_mean
    intro y hy
    rw [show w δ y*g y-a*w δ y-b*(w δ y*X y) = w δ y*(g y-a-b*X y) by ring,
      abs_mul,abs_of_nonneg (wbound hd hy).1]
    exact mul_le_mul (wbound hd hy).2 (localFit y hy) (abs_nonneg _) (by norm_num)
  rw [mean_sub _ _ (by fun_prop) (by fun_prop),mean_sub _ _ (by fun_prop) (by fun_prop),
    mean_mul a,mean_mul b] at h2
  have cov := covariance hd hu
  have hpos : 0 < exp (-2)/6 := by positivity
  have hb : |b| ≤ (|mean (fun v => w δ v*g v)| + 2*|mean g| + 4*E)/(exp (-2)/6) := by
    rw [le_div_iff₀ hpos]
    apply (mul_le_mul_of_nonneg_left cov (abs_nonneg b)).trans
    rw [← abs_of_pos (hpos.trans_le cov),← abs_mul]
    have am : |a*mean (w δ)| ≤ (|mean g|+E)*2 := by
      rw [abs_mul]
      exact mul_le_mul ha hw2 (abs_nonneg _) ((abs_nonneg _).trans ha)
    have h3 := abs_le.mp h2
    have h4 := abs_le.mp am
    have h5 := abs_le.mp (le_refl |mean (fun v => w δ v*g v)|)
    exact abs_le.mpr ⟨by linarith only [h3,h4,h5],by linarith only [h3,h4,h5]⟩
  intro y hy
  have hy' : |X y| ≤ 1 := by
    unfold X
    exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hh : |b * X y| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy'
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp (hh.trans hb)
  have h3 := abs_le.mp (localFit y hy)
  exact abs_le.mpr ⟨by linarith only [ha',hb',h3],by linarith only [ha',hb',h3]⟩

theorem crossing {δ E a b : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (g z : ℝ → ℝ) (hg : Continuous g)
    (hz : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ z y ∧ 1-z y ≤ δ)
    (localFit : ∀ y ∈ Icc (0:ℝ) 1, |g y-a-b*X y| ≤ E) :
    |δ*mean (fun y => (1-weight (z y))*g y)| ≤
      4*δ^4*(|mean g| + 2*E +
      (|mean (fun v => w δ v*g v)| + 2*|mean g| + 4*E)/(exp (-2)/6)) := by
  rw [abs_mul,abs_of_pos hd, show 4*δ^4 = δ*(4*δ^3) by ring,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply bound_mean
  intro y hy
  rw [abs_mul]
  exact mul_le_mul (defect (hz y hy).1 hd.le (hz y hy).2)
    (reconstruction hd hu g hg localFit y hy) (abs_nonneg _) (by positivity)
#print axioms defect
#print axioms covariance
#print axioms reconstruction
#print axioms crossing
end Crossing


namespace Cells
open Finset OrbChain30
variable {ι : Type*} [DecidableEq ι] (w x y : ι → ℝ)
def V (s : Finset ι) := loss w x y s (fit w x y s)

theorem overlap (hw : ∀ i, 0 ≤ w i) (s t : Finset ι) (ht : 0 < H w x t)
    (K : ℝ) (hk : 0 ≤ K) (hI : H w x t ≤ K * H w x (s ∩ t)) :
    loss w x y (s ∪ t) (fit w x y s) ≤ (1+2*K)*(V w x y s + V w x y t) := by
  let a := fit w x y s
  let b := fit w x y t
  have hu : loss w x y (s ∪ t) a + loss w x y (s ∩ t) a =
      loss w x y s a + loss w x y t a := sum_union_inter
  have hi : 0 ≤ loss w x y (s ∩ t) a := sum_nonneg
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have ho := OrbChain30.overlap w x y hw s t a b 1 zero_lt_one
  have hq : loss w x y t a = loss w x y t b + H w x t*(a-b)^2 := square w x y t ht a
  have hstep := mul_le_mul_of_nonneg_left ho hk
  have hcmp := mul_le_mul_of_nonneg_right hI (sq_nonneg (a-b))
  change loss w x y (s ∪ t) a ≤ (1+2*K)*(loss w x y s a + loss w x y t b)
  linarith only [hu,hi,hstep,hcmp,hq]

theorem window (hw : ∀ i, 0 ≤ w i) (s t : Finset ι) (ht : 0 < H w x t)
    (K : ℝ) (hk : 0 ≤ K) (hI : H w x t ≤ K * H w x (s ∩ t))
    (c : ι → ℝ) (hpos : ∀ i ∈ s ∪ t, 0 < w i) (cancel : ∑ i ∈ s ∪ t, c i*x i = 0) :
    (∑ i ∈ s ∪ t, c i*y i)^2 ≤
      (∑ i ∈ s ∪ t, c i^2/w i)*((1+2*K)*(V w x y s + V w x y t)) := by
  let a := fit w x y s
  have eq : (∑ i ∈ s ∪ t, c i*y i) = ∑ i ∈ s ∪ t, c i*(y i-a*x i) := by
    simp_rw [mul_sub,show ∀ i, c i*(a*x i)=a*(c i*x i) from fun i => by ring]
    rw [sum_sub_distrib,← mul_sum,cancel,mul_zero,sub_zero]
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (overlap w x y hw s t ht K hk hI)
    (sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hw i))))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => div_nonneg (sq_nonneg _) (hw i))
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  intro i hi
  have hp := hpos i hi
  exact le_of_eq (by rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ hp.ne'])

theorem cancel (m : ℕ) (A : ℝ) (z x δ : ℕ → ℝ)
    (hz : ∀ k, z (2*k) = A*z k) (hx : ∀ k, δ k*x k = 2*(z (k+1)-z k)) :
    (∑ k ∈ Finset.Ico (2*m) (4*m), δ k*x k) -
      A*(∑ k ∈ Finset.Ico m (2*m), δ k*x k) = 0 := by
  have tel (a b : ℕ) (hab : a ≤ b) :
      (∑ k ∈ Finset.Ico a b, δ k*x k) = 2*(z b-z a) := by
    simp_rw [hx]
    rw [← Finset.mul_sum,Finset.sum_Ico_eq_sub _ hab,Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  rw [tel _ _ (by omega),tel _ _ (by omega),show 4*m = 2*(2*m) by omega,hz,hz]
  ring

#print axioms overlap
#print axioms window
#print axioms cancel
end Cells

end OrbMean30

