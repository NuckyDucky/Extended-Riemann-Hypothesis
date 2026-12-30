import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.PSeries

/- First part: Cauchy.lean. -/

noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Set Real
open scoped FourierTransform ComplexConjugate
namespace OrbPrefix

def lap (x : ℝ) : ℂ := Complex.exp (↑(-2*π*|x| : ℝ))
def weight (w : ℝ) := (π*(1+w^2))⁻¹
def mode (t y : ℝ) := Complex.exp (↑(-t*y : ℝ)*Complex.I)

theorem decay : Integrable lap := by
  rw [← integrableOn_univ,← show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi,integrableOn_union]
  constructor
  · apply (integrableOn_congr_fun (g := fun x : ℝ => Complex.exp ((2*π:ℂ)*x)) _ measurableSet_Iic).mpr
    · exact integrableOn_exp_mul_complex_Iic (by simp; positivity) 0
    intro x hx
    unfold lap
    rw [abs_of_nonpos (mem_Iic.mp hx)]
    push_cast
    ring_nf
  · apply (integrableOn_congr_fun (g := fun x : ℝ => Complex.exp ((-2*π:ℂ)*x)) _ measurableSet_Ioi).mpr
    · exact integrableOn_exp_mul_complex_Ioi (by simp; positivity) 0
    intro x hx
    unfold lap
    rw [abs_of_pos (mem_Ioi.mp hx)]
    push_cast
    rfl

theorem lapTransform (w : ℝ) : 𝓕 lap w = (weight w : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let a : ℂ := 2*π-2*π*w*Complex.I
  let b : ℂ := -2*π-2*π*w*Complex.I
  have ha : 0 < a.re := by simp [a]; positivity
  have hb : b.re < 0 := by simp [b]; positivity
  let f (x : ℝ) := Complex.exp (↑(-2*π*x*w : ℝ)*Complex.I) • lap x
  have ea : EqOn f (fun x : ℝ => Complex.exp (a*x)) (Iic 0) := by
    intro x hx
    simp only [f,lap,a,abs_of_nonpos (mem_Iic.mp hx),smul_eq_mul,← Complex.exp_add]
    push_cast
    ring_nf
  have eb : EqOn f (fun x : ℝ => Complex.exp (b*x)) (Ioi 0) := by
    intro x hx
    simp only [f,lap,b,abs_of_pos (mem_Ioi.mp hx),smul_eq_mul,← Complex.exp_add]
    push_cast
    ring_nf
  have hf : Integrable f := by
    rw [← integrableOn_univ,← show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi,integrableOn_union]
    exact ⟨(integrableOn_congr_fun ea measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic ha _),
      (integrableOn_congr_fun eb measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi hb _)⟩
  rw [← integral_add_compl measurableSet_Iic hf,compl_Iic,setIntegral_congr_fun measurableSet_Iic ea,
    setIntegral_congr_fun measurableSet_Ioi eb,integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hc : (π:ℂ)*(1+(w:ℂ)^2) ≠ 0 := by exact_mod_cast (by positivity : π*(1+w^2) ≠ 0)
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,weight,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  have hd : 1+(w:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 1+w^2 ≠ 0)
  field_simp
  unfold a b
  ring_nf
  simp [Complex.I_sq]
  ring

theorem weight_int : Integrable weight := by
  unfold weight
  simpa [mul_inv_rev,mul_comm] using! integrable_inv_one_add_sq.mul_const π⁻¹

theorem cauchy (h : ℝ) :
    (∫ t : ℝ, mode t h * (weight t : ℂ)) = (↑(Real.exp (-|h|)) : ℂ) := by
  let u := -h/(2*π)
  have hc : Continuous lap := by unfold lap; fun_prop
  have ht : Integrable (𝓕 lap) := by
    simpa only [show 𝓕 lap = (fun t => (weight t : ℂ)) from funext lapTransform]
      using! weight_int.ofReal
  have hi := decay.fourierInv_fourier_eq ht (hc.continuousAt (x := u))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hi
  simp only [lapTransform,smul_eq_mul] at hi
  have h1 (t : ℝ) : -2*π*t*(-u) = -t*h := by
    unfold u
    field_simp
  have h2 : -2*π*|u| = -|h| := by
    unfold u
    rw [abs_div,abs_neg,abs_of_pos (show 0 < 2*π by positivity)]
    field_simp
  simpa only [lap,h1,h2,mode,Complex.ofReal_exp] using hi

#print axioms lapTransform
#print axioms cauchy
end OrbPrefix

namespace OrbPrefix
open Function
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
  (a : α → ℂ) (y : α → ℝ)

def gram (k : ℝ → ℝ → ℂ) (V : ℝ → ℝ) (u v t : ℝ) :=
  k t u * conj (k t v) * (V t : ℂ)

def energy := ∫ p : α × α,
  a p.1 * conj (a p.2) * (↑(Real.exp (-|y p.1-y p.2|)) : ℂ) ∂μ.prod μ

def read (k : ℝ → ℝ → ℂ) (t : ℝ) := ∫ u, k t (y u) * a u ∂μ

set_option maxHeartbeats 750000 in
/-- The two transforms are factorizations of the same positive kernel.
The density can have either sign and need not be real. -/
theorem integrate (ha : Measurable a) (hi : Integrable a μ) (hy : Measurable y)
    (k : ℝ → ℝ → ℂ) (V : ℝ → ℝ) (hk : Measurable (uncurry k)) (hv : Measurable V)
    (hint : ∀ u v, Integrable (gram k V u v))
    (hb : ∀ u v, (∫ t, ‖gram k V u v t‖) ≤ 1)
    (he : ∀ u v, (∫ t, gram k V u v t) = (↑(Real.exp (-|u-v|)) : ℂ)) :
    (↑(∫ t : ℝ, ‖read μ a y k t‖^2 * V t) : ℂ) = energy μ a y := by
  let b (p : α × α) := a p.1 * conj (a p.2)
  let f (p : α × α) (t : ℝ) := b p * gram k V (y p.1) (y p.2) t
  have hm : Measurable (uncurry f) := by
    have h1 : Measurable (fun p : (α × α) × ℝ => k p.2 (y p.1.1)) :=
      hk.comp (measurable_snd.prodMk (hy.comp (measurable_fst.comp measurable_fst)))
    have h2 : Measurable (fun p : (α × α) × ℝ => k p.2 (y p.1.2)) :=
      hk.comp (measurable_snd.prodMk (hy.comp (measurable_snd.comp measurable_fst)))
    simp only [f,b,gram]
    fun_prop
  have hfi : Integrable (uncurry f) ((μ.prod μ).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun p => (hint (y p.1) (y p.2)).const_mul (b p),?_⟩
    apply (hi.norm.mul_prod hi.norm).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
    apply ae_of_all
    intro p
    change ‖∫ t, ‖b p * gram k V (y p.1) (y p.2) t‖‖ ≤ ‖a p.1‖*‖a p.2‖
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg _))]
    simp only [norm_mul,integral_const_mul]
    calc
      _ ≤ ‖b p‖ * 1 := mul_le_mul_of_nonneg_left (hb (y p.1) (y p.2)) (norm_nonneg _)
      _ = _ := by simp [b]
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ t : ℝ, ∫ p, f p t ∂μ.prod μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change (↑(‖read μ a y k t‖^2 * V t) : ℂ) = _
      rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj']
      unfold read
      rw [← integral_conj,← integral_prod_mul,← integral_mul_const]
      apply integral_congr_ae
      apply ae_of_all
      intro p
      simp only [f,b,gram,map_mul]
      ring
    _ = _ := by
      rw [← integral_integral_swap hfi]
      unfold energy
      apply integral_congr_ae
      apply ae_of_all
      intro p
      simp only [f,b,integral_const_mul,he]
#print axioms integrate
end OrbPrefix

namespace OrbPrefix
open Function

set_option maxHeartbeats 1200000
theorem mode_meas : Measurable (uncurry mode) := by
  unfold uncurry mode
  fun_prop

theorem modeGram (u v t : ℝ) :
    gram mode weight u v t = mode t (u-v) * (weight t : ℂ) := by
  unfold gram mode
  rw [← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring_nf

theorem modeNorm (u v t : ℝ) : ‖gram mode weight u v t‖ = weight t := by
  rw [modeGram,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ weight t by unfold weight; positivity)]
  rw [mode,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem modeInt (u v : ℝ) : Integrable (gram mode weight u v) := by
  apply (integrable_norm_iff ?_).mp
  · simpa only [modeNorm] using weight_int
  · unfold gram weight mode
    fun_prop

theorem modeTotal (u v : ℝ) : (∫ t, ‖gram mode weight u v t‖) ≤ 1 := by
  simp only [modeNorm,weight,mul_inv_rev]
  rw [integral_mul_const,integral_univ_inv_one_add_sq,mul_inv_cancel₀ Real.pi_ne_zero]

def step (t y : ℝ) : ℂ := if y ≤ t then ↑(Real.exp (y-t)) else 0
def mass (u v : ℝ) := (Ici (max u v)).indicator
  (fun t : ℝ => (2*Real.exp (u+v))*Real.exp (-2*t))

theorem step_meas : Measurable (uncurry step) := by
  unfold uncurry step
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (by fun_prop) measurable_const

theorem stepGram (u v t : ℝ) :
    gram step (fun _ => 2) u v t = (mass u v t : ℂ) := by
  unfold gram step mass
  by_cases h : max u v ≤ t
  · rw [indicator_of_mem (mem_Ici.mpr h),ite_eq_left (max_le_iff.mp h).1,
      ite_eq_left (max_le_iff.mp h).2,Complex.conj_ofReal]
    rw [mul_assoc (2:ℝ),←Real.exp_add,show u+v+-2*t=(u-t)+(v-t) by ring,Real.exp_add]
    push_cast
    ring
  rw [indicator_of_notMem (show t ∉ Ici (max u v) from h)]
  by_cases hu : u ≤ t
  · have hv : ¬v ≤ t := fun hv => h (max_le hu hv)
    simp [hv]
  simp [hu]

theorem mass_int (u v : ℝ) : Integrable (mass u v) := by
  unfold mass
  rw [integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) _).const_mul _

theorem mass_eq (u v : ℝ) : (∫ t, mass u v t) = Real.exp (-|u-v|) := by
  unfold mass
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  rw [show -|u-v|=u+v+-2*max u v by
    rcases le_total u v with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring,Real.exp_add (u+v) (-2*max u v)]
  ring

theorem stepTotal (u v : ℝ) : (∫ t, ‖gram step (fun _ => 2) u v t‖) ≤ 1 := by
  have hn (t : ℝ) : 0 ≤ mass u v t := by
    unfold mass
    apply indicator_nonneg
    intro t _
    positivity
  simp only [stepGram,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _)]
  rw [mass_eq]
  exact Real.exp_le_one_iff.mpr (by simp)

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (a : α → ℂ) (y : α → ℝ)
theorem prefix_identity (ha : Measurable a) (hi : Integrable a μ) (hy : Measurable y) :
    (↑(∫ t, ‖read μ a y mode t‖^2 * weight t) : ℂ) = energy μ a y ∧
    energy μ a y = ↑(2 * ∫ t, ‖read μ a y step t‖^2 : ℝ) := by
  constructor
  · apply integrate μ a y ha hi hy mode weight mode_meas (by unfold weight;fun_prop)
      modeInt modeTotal
    intro u v
    simp only [modeGram,cauchy]
  rw [mul_comm,←integral_mul_const]
  symm
  apply integrate μ a y ha hi hy step (fun _ => 2) step_meas measurable_const _ stepTotal
  · intro u v
    simp only [stepGram,integral_complex_ofReal,mass_eq]
  intro u v
  have h : gram step (fun _ => 2) u v = (fun t => (mass u v t : ℂ)) := funext (stepGram u v)
  rw [h]
  exact (mass_int u v).ofReal
#print axioms mass_eq
#print axioms prefix_identity
end OrbPrefix
namespace OrbPrefix
open Measure VectorMeasure

/-- Concrete dominated representation. Both real components have finite variation. -/
abbrev control (ν : ComplexMeasure ℝ) := ν.re.totalVariation + ν.im.totalVariation
abbrev density (ν : ComplexMeasure ℝ) := ν.rnDeriv (control ν)

theorem density_meas (ν : ComplexMeasure ℝ) : Measurable (density ν) := by
  have hh : density ν = fun x => (↑(ν.re.rnDeriv (control ν) x) : ℂ) +
      ↑(ν.im.rnDeriv (control ν) x) * Complex.I := by
    funext x
    exact (Complex.re_add_im (density ν x)).symm
  rw [hh]
  have he := ν.re.measurable_rnDeriv (control ν)
  have hi := ν.im.measurable_rnDeriv (control ν)
  fun_prop

theorem representation (ν : ComplexMeasure ℝ) :
    (control ν).withDensityᵥ (density ν) = ν := by
  have aux (s : SignedMeasure ℝ) (h : s.totalVariation ≪ control ν) :
      (control ν).withDensityᵥ (s.rnDeriv (control ν)) = s := by
    apply s.withDensityᵥ_rnDeriv_eq
    rwa [SignedMeasure.absolutelyContinuous_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
  have hr := aux ν.re (Measure.AbsolutelyContinuous.rfl.add_right _)
  have hi := aux ν.im (Measure.AbsolutelyContinuous.rfl.add_right' _)
  ext1 i he
  rw [withDensityᵥ_apply (ν.integrable_rnDeriv _) he]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re (ν.integrable_rnDeriv _).integrableOn,
      RCLike.re_eq_complex_re]
    change (∫ x in i, ν.re.rnDeriv (control ν) x ∂control ν) = ν.re i
    rw [← withDensityᵥ_apply (ν.re.integrable_rnDeriv _) he,hr]
  · rw [← RCLike.im_eq_complex_im, ← integral_im (ν.integrable_rnDeriv _).integrableOn,
      RCLike.im_eq_complex_im]
    change (∫ x in i, ν.im.rnDeriv (control ν) x ∂control ν) = ν.im i
    rw [← withDensityᵥ_apply (ν.im.integrable_rnDeriv _) he,hi]

def transform (ν : ComplexMeasure ℝ) (t : ℝ) :=
  ∫ y, mode t y * density ν y ∂control ν
def before (ν : ComplexMeasure ℝ) (s : ℝ) :=
  ∫ y in Iic s, (↑(Real.exp (y-s)) : ℂ) * density ν y ∂control ν

theorem complex_prefix (ν : ComplexMeasure ℝ) :
    (control ν).withDensityᵥ (density ν) = ν ∧
    Complex.ofReal (∫ t : ℝ, ‖transform ν t‖^2 / (π*(1+t^2))) =
      energy (control ν) (density ν) id ∧
    energy (control ν) (density ν) id = ↑(2 * ∫ t, ‖before ν t‖^2 : ℝ) := by
  have he : read (control ν) (density ν) id step = before ν := by
    funext t
    unfold before read
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ≤ t <;> simp [step,hx,indicator]
  have hh := prefix_identity (control ν) (density ν) id (density_meas ν)
    (ν.integrable_rnDeriv _) measurable_id
  rw [he] at hh
  refine ⟨representation ν,?_,hh.2⟩
  simpa only [div_eq_mul_inv,weight,transform,read,id_eq] using hh.1
#print axioms representation
#print axioms complex_prefix
end OrbPrefix
/- Private copies of the discrete identity from Grand RH Energy.lean and Recovery.lean to retain a Mathlib-only check. -/
section
open Finset
namespace OrbPrefixDiscrete

def before (S : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  ∑ n ∈ S, if n ≤ j then a n else 0

def contribution (a b : ℝ) (n m j : ℕ) : ℝ :=
  if max n m ≤ j then a*b else 0

lemma expand (S : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :
    before S a j ^ 2 =
    ∑ n ∈ S, ∑ m ∈ S, contribution (a n) (a m) n m j := by
  unfold before
  rw [sq,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [contribution,max_le_iff]
  split_ifs <;> simp_all

theorem tail (f : ℕ → ℝ) (n m N : ℕ) (a b : ℝ) :
    (∑ j ∈ range N, (f j - f (j+1)) * contribution a b n m j) +
      f N * contribution a b n m N =
      f (max n m) * contribution a b n m N := by
  induction N with
  | zero =>
    simp only [sum_range_zero,zero_add,contribution]
    split
    · rename_i h
      rw [Nat.eq_zero_of_le_zero h]
    · ring
  | succ N ih =>
    rw [sum_range_succ]
    unfold contribution at ih ⊢
    by_cases h : max n m ≤ N
    · rw [ite_eq_left h] at ih
      rw [ite_eq_left h, ite_eq_left (Nat.le_succ_of_le h)]
      linarith only [ih]
    · rw [ite_eq_right h] at ih
      rw [ite_eq_right h]
      by_cases g : max n m ≤ N+1
      · rw [ite_eq_left g]
        rw [show max n m=N+1 by omega] at ih ⊢
        linarith only [ih]
      · rw [ite_eq_right g]
        linarith only [ih]

theorem energy (S : Finset ℕ) (a f : ℕ → ℝ) (N : ℕ) (h : ∀ n ∈ S, n ≤ N) :
    (∑ j ∈ range N, (f j-f (j+1)) * before S a j ^ 2) + f N * before S a N ^ 2 =
    ∑ n ∈ S, ∑ m ∈ S, f (max n m)*(a n*a m) := by
  simp_rw [expand, mul_sum]
  rw [sum_comm (s := range N), ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm (s := range N), ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [tail]
  exact congrArg (f (max n m) * ·) (ite_eq_left (max_le (h n hn) (h m hm)))
open Finset

/-- Both coordinates of the finite prefix, including its endpoint. -/
def partialC (S : Finset ℕ) (a : ℕ → ℂ) (j : ℕ) :=
  ∑ n ∈ S, if n ≤ j then a n else 0

theorem partialC_sq (S : Finset ℕ) (a : ℕ → ℂ) (j : ℕ) :
    ‖partialC S a j‖^2 =
      before S (fun n => (a n).re) j ^ 2 + before S (fun n => (a n).im) j ^ 2 := by
  have he : partialC S a j =
      ⟨before S (fun n => (a n).re) j, before S (fun n => (a n).im) j⟩ := by
    induction S using Finset.induction_on with
    | empty => simp [partialC,before]; rfl
    | @insert i s hi ih =>
      unfold partialC before at *
      rw [sum_insert hi, sum_insert hi, sum_insert hi, ih]
      split <;> rfl
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem complex_terminal (S : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ)
    (J : ℕ) (h : ∀ n ∈ S, n ≤ J) :
    (∑ j ∈ range J, (f j-f (j+1))*‖partialC S a j‖^2) + f J*‖partialC S a J‖^2 =
      ∑ n ∈ S, ∑ m ∈ S, f (max n m)*(a n * star (a m)).re := by
  simp only [partialC_sq, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, mul_add, sum_add_distrib]
  rw [← energy S (fun n => (a n).re) f J h, ← energy S (fun n => (a n).im) f J h]
  ring

#print axioms complex_terminal
end OrbPrefixDiscrete
namespace OrbPrefix
open OrbPrefixDiscrete (partialC complex_terminal)

theorem finite_transform {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a : ι → ℂ) (y : ι → ℝ) :
    (∫ t : ℝ, ‖∑ i, mode t (y i) * a i‖^2 / (π*(1+t^2))) =
      ∑ i, ∑ j, (a i * conj (a j)).re * Real.exp (-|y i-y j|) := by
  have h := (prefix_identity Measure.count a y (measurable_of_countable a)
    Integrable.of_finite (measurable_of_countable y)).1
  unfold energy read at h
  rw [integral_prod _ Integrable.of_finite] at h
  simp only [integral_count] at h
  have r := congrArg Complex.re h
  simpa only [Complex.ofReal_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
    weight,div_eq_mul_inv] using r

theorem finite_atoms (S : Finset ℕ) (a : ℕ → ℂ) (y : ℕ → ℝ) :
    (∫ t : ℝ, ‖∑ i ∈ S, mode t (y i) * a i‖^2 / (π*(1+t^2))) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re * Real.exp (-|y i-y j|) := by
  have e := finite_transform (fun i : S => a i) (fun i : S => y i)
  simpa only [← Finset.sum_attach S,Finset.attach_eq_univ] using e

theorem exponent (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    Real.exp (-|Real.log x - Real.log y|) = x*y / (max x y)^2 := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h)),
      neg_neg,Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
    field_simp
  rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h)),neg_sub,
     Real.exp_sub,Real.exp_log hy,Real.exp_log hx]
  field_simp

def invSq (j : ℕ) := 1 / (j:ℝ)^2

theorem terminal (S : Finset ℕ) (a : ℕ → ℂ) (J : ℕ)
    (h : ∀ n ∈ S, 0 < n ∧ n ≤ J) :
    (∫ t : ℝ, ‖∑ i ∈ S, mode t (Real.log i) * (a i / (i:ℂ))‖^2 / (π*(1+t^2))) =
      (∑ j ∈ Finset.range J, (invSq j-invSq (j+1))*‖partialC S a j‖^2) +
        invSq J*‖partialC S a J‖^2 := by
  rw [complex_terminal _ _ _ _ (fun i hi => (h i hi).2),
      finite_atoms S (fun i => a i / (i:ℂ)) (fun i => Real.log i)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h₁ : (0:ℝ) < i := by exact_mod_cast (h i hi).1
  have h₂ : (0:ℝ) < j := by exact_mod_cast (h j hj).1
  rw [exponent _ _ h₁ h₂,map_div₀,map_natCast,div_mul_div_comm]
  have he : (i:ℂ)*j = (↑((i:ℝ)*j) : ℂ) := by push_cast; rfl
  rw [he,Complex.div_ofReal_re,Complex.star_def]
  unfold invSq
  rw [Nat.cast_max]
  field_simp
#print axioms terminal
end OrbPrefix
namespace OrbPrefix
open OrbPrefixDiscrete (partialC)
def atom (c : ℕ → ℂ) (w : ℝ → ℝ) (n : ℕ) := (↑(Real.sqrt n) : ℂ) * c n * ↑(w (Real.log n))

theorem corrected_terminal (c : ℕ → ℂ) (w : ℝ → ℝ) (L : ℝ)
    (hw : ∀ x, L < x → w x = 0) (J : ℕ) (hJ : Real.exp L ≤ J) :
    let S := Finset.Icc 2 J
    let A := partialC S (atom c w)
    (∀ n : ℕ, J < n → atom c w n = 0) ∧
    (∫ t : ℝ, ‖∑ i ∈ S, mode t (Real.log i) *
        (c i / (↑(Real.sqrt i) : ℂ) * ↑(w (Real.log i)))‖^2 / (π*(1+t^2))) =
      (∑ j ∈ Finset.range J, (invSq j-invSq (j+1))*‖A j‖^2) + invSq J*‖A J‖^2 := by
  intro S A
  constructor
  · intro n hn
    have h : Real.exp L < n := hJ.trans_lt (by exact_mod_cast hn)
    have hn' := (Real.exp_pos _).trans h
    simp [atom,hw _ ((Real.lt_log_iff_exp_lt hn').mpr h)]
  have hs (n : ℕ) (hn : n ∈ S) : 0 < n ∧ n ≤ J := by
    have := Finset.mem_Icc.mp hn
    omega
  rw [← terminal S (atom c w) J hs]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  have hh : ∀ i ∈ S, atom c w i / (i:ℂ) =
      c i / (↑(Real.sqrt i) : ℂ) * ↑(w (Real.log i)) := by
    intro i hi
    have hp : (0:ℝ) < i := by exact_mod_cast (hs i hi).1
    have he : (↑(Real.sqrt i) : ℂ)^2 = i := by
      rw [←Complex.ofReal_pow,Real.sq_sqrt hp.le,Complex.ofReal_natCast]
    have hn : (↑(Real.sqrt i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
    unfold atom
    rw [← he]
    field_simp
  exact congrArg (fun u : ℂ => ‖u‖^2 / (π*(1+t^2)))
    (Finset.sum_congr rfl fun i hi => congrArg (mode t (Real.log i) * ·) (hh i hi).symm)
#print axioms corrected_terminal
end OrbPrefix
end
noncomputable section
namespace OrbTilt
open Real MeasureTheory

/-- A global rational envelope bypasses the small/medium/large frequency split. -/
theorem sine (x : ℝ) : Real.sin x ^ 2 * (1+x^2/4) ≤ x^2 := by
  have h : Real.sin x ^ 2 = 4*Real.sin (x/2)^2*Real.cos (x/2)^2 := by
    have h' := Real.sin_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at h'
    rw [h'];ring
  have hu : 4*Real.sin (x/2)^2 ≤ x^2 := by
    have h2 : Real.sin (x/2)^2 ≤ (x/2)^2 := Real.sin_sq_le_sq
    linarith
  have hv : Real.sin x ^ 2 ≤ 4*Real.sin (x/2)^2 := by
    rw [h,Real.cos_sq']
    nlinarith [sq_nonneg (Real.sin (x/2)^2)]
  have hw := mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.cos (x/2)))
  rw [←h,Real.cos_sq'] at hw
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg x)]

theorem hyperbolic (x : ℝ) (hx : 0 ≤ x) :
    x^2*(1+x^2/4) ≤ Real.sinh x ^ 2 := by
  have h := Real.sinh_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at h
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ x/2)
    (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ x/2)) 2
  rw [h,mul_pow,mul_pow,Real.cosh_sq']
  apply mul_le_mul _ _ (by positivity) (by positivity) <;> linarith

def U (b : ℝ) := if b = 0 then 1 else (b/2)^2 / (Real.sinh (b/2))^2

theorem ratio (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) : U b ≤ 1 - b^2/32 := by
  unfold U
  split
  · subst b;norm_num
  rename_i h
  have hp : 0 < b/2 := by positivity
  have hs : 0 < Real.sinh (b/2) := hp.trans_le (Real.self_le_sinh_iff.mpr hp.le)
  apply (div_le_iff₀ (by positivity)).mpr
  have he := hyperbolic (b/2) hp.le
  have h1 : b^2 ≤ 1 := by nlinarith
  have h2 : 0 ≤ 1-b^2/32 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he h2)
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ b^4 by positivity)]

theorem tilted (b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) :
    (b^2 + U b * (4 * Real.sin (t/2)^2)) * (1+t^2/32) ≤ b^2+t^2 := by
  have ht : 4 * Real.sin (t/2)^2 * (1+t^2/32) ≤ t^2 := by
    nlinarith [sine (t/2),mul_nonneg (sq_nonneg t) (sq_nonneg (Real.sin (t/2)))]
  have h1 : 0 ≤ 1-b^2/32 := by nlinarith
  rw [add_mul,mul_assoc]
  have he := mul_le_mul (ratio b hb hu) ht (by positivity) h1
  linarith
#print axioms sine
#print axioms hyperbolic
#print axioms tilted
end OrbTilt

namespace OrbTilt
open Real MeasureTheory
def z (b t : ℝ) := (b:ℂ)+(t:ℂ)*Complex.I
def H (w : ℂ) := if w=0 then 1 else Complex.exp w * (2*Complex.sinh (w/2))/w

theorem norm_z (b t : ℝ) : ‖z b t‖^2 = b^2+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];simp [z,sq]

theorem norm_sinh (b t : ℝ) : ‖Complex.sinh (z b t / 2)‖^2 =
    Real.sinh (b/2)^2 + Real.sin (t/2)^2 := by
  rw [show z b t / 2 = ↑(b/2:ℝ) + ↑(t/2:ℝ)*Complex.I by unfold z; push_cast;ring,
    Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh,← Complex.ofReal_sin,← Complex.ofReal_cos]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linear_combination (Real.sinh (b/2))^2 * (Real.sin_sq_add_cos_sq (t/2)) + Real.sin (t/2)^2 * (Real.cosh_sq_sub_sinh_sq (b/2))


theorem square (b t : ℝ) (hne : z b t ≠ 0) :
    ‖H (z b t)‖^2 = Real.exp b ^2 * (4*(Real.sinh (b/2)^2 + Real.sin (t/2)^2))/(b^2+t^2) := by
  rw [H,ite_eq_right hne,norm_div,norm_mul,norm_mul,div_pow,mul_pow,mul_pow,
    norm_z,norm_sinh,Complex.norm_exp]
  norm_num [z]

theorem stretch (b : ℝ) (hb : 0 ≤ b) :
    Real.exp b ^2 / ‖H b‖^2 = U b := by
  rcases hb.eq_or_lt with h|h
  · subst b; norm_num [U,H]
  have hn : z b 0 ≠ 0 := by simp [z,h.ne']
  have e := square b 0 hn
  simp [z] at e
  rw [e,U,ite_eq_right h.ne']
  have hp : 0 < b/2 := by positivity
  have hs : 0 < Real.sinh (b/2) := hp.trans_le (Real.self_le_sinh_iff.mpr hp.le)
  field_simp
  ring

theorem uniform (b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) :
    ‖H (z b t) / H b‖^2 * (1+t^2/32) ≤ 1 := by
  by_cases h : z b t=0
  · have e := norm_z b t
    rw [h,norm_zero] at e
    have hb' : b=0 := by nlinarith [sq_nonneg t]
    have ht : t=0 := by nlinarith [sq_nonneg b]
    simp [hb',ht,H,z]
  have hd : 0 < b^2+t^2 := by rw [← norm_z];exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)
  have hv : U b * (4*Real.sinh (b/2)^2) = b^2 := by
    rcases hb.eq_or_lt with q|q
    · subst b; simp
    have hp : 0 < b/2 := by positivity
    have hs : 0 < Real.sinh (b/2) := hp.trans_le (Real.self_le_sinh_iff.mpr hp.le)
    rw [U,ite_eq_right q.ne']
    field_simp
    ring
  rw [norm_div,div_pow,square b t h,div_right_comm,mul_div_right_comm,stretch b hb,
    mul_add (4:ℝ) (Real.sinh (b/2)^2) (Real.sin (t/2)^2),mul_add (U b) (4*Real.sinh (b/2)^2) (4*Real.sin (t/2)^2),hv,div_mul_eq_mul_div,div_le_iff₀ hd,one_mul]
  exact tilted b t hb hu
#print axioms uniform
end OrbTilt
namespace OrbTilt
open Real MeasureTheory
def envelope (N : ℕ) (t : ℝ) := (1+(Real.sqrt ((N:ℝ)/96)*t)^2)⁻¹

theorem powers (b t : ℝ) (N : ℕ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hn : 2 ≤ N) :
    ‖H (z b t) / H b‖^N ≤ envelope N t := by
  let x := ‖H (z b t) / H b‖
  let u := t^2/32
  have hx : 0 ≤ x := norm_nonneg _
  have hu' : 0 ≤ u := by unfold u; positivity
  have hc : x^2*(1+u) ≤ 1 := uniform b t hb hu
  have hx1 : x ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg x) hu']
  have bern (k : ℕ) : 1+k*u ≤ (1+u)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+u),
        show 0 ≤ (k:ℝ)*u^2 by positivity]
  have he : 1+(Real.sqrt ((N:ℝ)/96)*t)^2 ≤ (1+u)^(N/2) := by
    refine le_trans ?_ (bern _)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hq : (N:ℝ) ≤ 3*↑(N/2:ℕ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg t)]
  have hm : x^N ≤ (x^2)^(N/2) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hx hx1 (by omega)
  unfold envelope
  rw [← one_div,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul hm he (by positivity) (by positivity)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) hc

theorem integral_bound (b : ℝ) (N : ℕ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hn : 2 ≤ N) :
    Integrable (fun t => ‖H (z b t) / H b‖^N) ∧
    (∫ t : ℝ, ‖H (z b t) / H b‖^N) ≤ π * Real.sqrt 96 / Real.sqrt N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have he : Integrable (envelope N) := integrable_inv_one_add_mul_sq (by positivity)
  have hf : Measurable (fun t => H (z b t)) := by
    unfold H z
    apply Measurable.ite
    · exact measurableSet_eq_fun (by fun_prop) measurable_const
    · exact measurable_const
    fun_prop
  have hi : Integrable (fun t => ‖H (z b t) / H b‖^N) := by
    apply he.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    exact ae_of_all _ fun t => by simpa using powers b t N hb hu hn
  refine ⟨hi,(integral_mono hi he (fun t => powers b t N hb hu hn)).trans ?_⟩
  unfold envelope
  rw [integral_univ_inv_one_add_mul_sq,abs_of_nonneg (by positivity),
    Real.sqrt_div (by positivity),div_div_eq_mul_div]
#print axioms powers
#print axioms integral_bound
end OrbTilt
namespace OrbTilt
open Real MeasureTheory Filter Set
open scoped FourierTransform Convolution Topology

def cell := Ioc (1/2:ℝ) (3/2)
def h (b : ℝ) := ∫ x in cell, Real.exp (b*x)
def box (b : ℝ) := cell.indicator (fun x : ℝ => Real.exp (b*x) / h b)
def up (f : ℝ → ℝ) := fun x => (f x : ℂ)
def g (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => box b
  | n+1 => g b n ⋆ box b

theorem H_integral (w : ℂ) : (∫ x in cell, Complex.exp (w*x)) = H w := by
  unfold cell H
  rw [← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 3/2)]
  split
  · subst w; norm_num
  rename_i hn
  rw [integral_exp_mul_complex hn,Complex.two_sinh,mul_sub,← Complex.exp_add,
    ← Complex.exp_add]
  push_cast
  ring_nf

theorem h_eq (b : ℝ) : (h b : ℂ) = H b := by
  rw [← H_integral,h,←integral_complex_ofReal]
  simp only [Complex.ofReal_exp,Complex.ofReal_mul]

theorem box_int (b : ℝ) : Integrable (box b) := by
  unfold box cell
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun x => Real.exp (b*x)/h b) by fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem h_one (b : ℝ) (hb : 0 ≤ b) : 1 ≤ h b := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (b*x)) cell :=
    (show Continuous (fun x => Real.exp (b*x)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  calc
    _ = ∫ _ in cell, (1:ℝ) := by
      rw [setIntegral_const]
      norm_num [cell,Real.volume_real_Ioc]
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const (by simp [cell])) hi measurableSet_Ioc
      intro x hx
      exact Real.one_le_exp (mul_nonneg hb (by linarith [(mem_Ioc.mp hx).1]))

theorem box_le (b x : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) :
    ‖box b x‖ ≤ Real.exp 1 := by
  by_cases hx : x ∈ cell
  · rw [box,indicator_of_mem hx,Real.norm_eq_abs]
    have hp := h_one b hb
    have hpos : 0 < h b := by linarith
    rw [abs_of_pos (by positivity)]
    apply le_trans (div_le_self (Real.exp_pos _).le hp)
    exact Real.exp_le_exp.mpr (by nlinarith [(mem_Ioc.mp hx).2])
  rw [box,indicator_of_notMem hx,norm_zero]
  positivity

theorem box_prob (b : ℝ) (hb : 0 ≤ b) : (∫ x, box b x) = 1 := by
  rw [box,cell,integral_indicator measurableSet_Ioc,integral_div]
  change h b / h b = 1
  exact div_self (by linarith [h_one b hb])

theorem box_transform (b ξ : ℝ) :
    𝓕 (up (box b)) ξ = H (z b (-2*π*ξ)) / H b := by
  rw [Real.fourier_real_eq_integral_exp_smul,← h_eq,← H_integral,
    ← integral_div,← integral_indicator (show MeasurableSet cell from measurableSet_Ioc)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ cell
  · simp only [up,box,indicator_of_mem hx,Complex.ofReal_div,Complex.ofReal_exp,
      Complex.ofReal_mul,smul_eq_mul,←mul_div_assoc,←Complex.exp_add,z]
    push_cast
    ring_nf
  simp [up,box,indicator_of_notMem hx]

theorem g_int (b : ℝ) (n : ℕ) : Integrable (g b n) := by
  induction n with
  | zero => exact box_int _
  | succ n ih => exact ih.integrable_convolution _ (box_int _)

theorem probability (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : (∫ x, g b n x) = 1 := by
  induction n with
  | zero => exact box_prob b hb
  | succ n ih =>
    rw [g,integral_convolution _ (g_int _ _) (box_int _),ih,box_prob b hb]
    simp

theorem up_conv (f k : ℝ → ℝ) : up (f ⋆ k) =
    up f ⋆[ContinuousLinearMap.mul ℂ ℂ] up k := by
  funext x
  change (↑(∫ t, f t * k (x-t)) : ℂ) = ∫ t, (f t : ℂ) * ↑(k (x-t))
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

theorem transform_g (b ξ : ℝ) (n : ℕ) :
    𝓕 (up (g b n)) ξ = (H (z b (-2*π*ξ)) / H b)^(n+1) := by
  induction n with
  | zero => simpa [g] using box_transform b ξ
  | succ n ih =>
    rw [g,up_conv,Real.fourier_mul_convolution_eq (show Integrable (up (g b n)) from
        (g_int _ _).ofReal) (show Integrable (up (box b)) from (box_int _).ofReal),ih,
      box_transform,pow_succ _ (n+1)]
#print axioms H_integral
#print axioms probability
#print axioms transform_g
end OrbTilt
namespace OrbTilt
open Real MeasureTheory Filter Set
open scoped FourierTransform Convolution Topology

theorem g_nonneg (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (x : ℝ) : 0 ≤ g b n x := by
  have he (u : ℝ) : 0 ≤ box b u := by
    unfold box
    apply indicator_nonneg
    intro y _
    exact div_nonneg (Real.exp_pos _).le (zero_le_one.trans (h_one b hb))
  induction n generalizing x with
  | zero => exact he _
  | succ n ih =>
    change 0 ≤ ∫ t, g b n t * box b (x-t)
    exact integral_nonneg fun t => mul_nonneg (ih _) (he _)

theorem box_meas (b : ℝ) : Measurable (box b) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

theorem g_cont (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ) :
    Continuous (g b (n+1)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change ContinuousAt (fun x => ∫ t, g b n t * box b (x-t)) x
  refine continuousAt_of_dominated ?_ ?_ ((g_int b n).norm.mul_const (Real.exp 1)) ?_
  · apply Eventually.of_forall
    intro v
    exact (g_int b n).aestronglyMeasurable.mul
      ((box_meas b).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun v => ae_of_all _ fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (box_le b _ hb hu) (norm_nonneg _)
  filter_upwards [volume.ae_ne (x-1/2),volume.ae_ne (x-3/2)] with t h1 h2
  apply continuousAt_const.mul
  have hf : x-t ∉ frontier cell := by
    rw [cell,frontier_Ioc (by norm_num : (1/2:ℝ)<3/2)]
    simp only [mem_insert_iff,mem_singleton_iff]
    grind
  have ha : ContinuousAt (box b) (x-t) :=
    (show Continuous (fun y => Real.exp (b*y)/h b) by fun_prop).continuousOn.continuousAt_indicator hf
  have hc : ContinuousAt (fun y : ℝ => y-t) x := by fun_prop
  exact ha.comp' (f := fun y : ℝ => y-t) (x := x) hc

theorem uniform_box (b x : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ) :
    g b (n+1) x ≤ Real.sqrt 96 / (2*Real.sqrt (↑(n+2:ℕ):ℝ)) := by
  let f (t : ℝ) := ‖H (z b t)/H b‖^(n+2)
  obtain ⟨hi,he⟩ := integral_bound b (n+2) hb hu (by omega)
  have ht : (fun t => ‖𝓕 (up (g b (n+1))) t‖) = fun t => f (-2*π*t) := by
    funext t
    rw [transform_g,norm_pow]

  have hu' : Integrable (𝓕 (up (g b (n+1)))) := by
    apply (integrable_norm_iff ?_).mp
    · rw [ht]
      exact hi.comp_mul_left' (by positivity : -2*π ≠ 0)
    · have hm : Measurable (fun t => H (z b (-2*π*t))) := by
        unfold H z
        apply Measurable.ite
        · exact measurableSet_eq_fun (by fun_prop) measurable_const
        · exact measurable_const
        fun_prop
      have ea : 𝓕 (up (g b (n+1))) = fun ξ => (H (z b (-2*π*ξ))/H b)^(n+2) :=
        funext fun ξ => transform_g b ξ (n+1)
      rw [ea]
      exact ((hm.div_const _).pow_const (n+2)).aestronglyMeasurable



  have hf : Continuous (up (g b (n+1))) := Complex.continuous_ofReal.comp (g_cont b hb hu n)
  have eq := (show Integrable (up (g b (n+1))) from (g_int b (n+1)).ofReal).fourierInv_fourier_eq
    hu' (hf.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg] at eq
  have hh := Real.norm_fourier_le_integral_norm (𝓕 (up (g b (n+1)))) (-x)
  rw [eq,ht,Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos] at hh
  have ho : ‖up (g b (n+1)) x‖ = g b (n+1) x := by
    rw [up,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g_nonneg b hb _ x)]
  rw [ho] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  apply le_of_eq
  field_simp

theorem tilt_eq (b : ℝ) (n : ℕ) (x : ℝ) :
    g b n x = Real.exp (b*x)/h b^(n+1) * g 0 n x := by
  have h0 : h 0 = 1 := by simp [h,cell,Real.volume_real_Ioc]; norm_num
  have base (u : ℝ) : box b u = Real.exp (b*u)/h b * box 0 u := by
    by_cases h : u ∈ cell <;> simp [box,h,h0]
  induction n generalizing x with
  | zero => simpa [g] using base x
  | succ n ih =>
    change (∫ t, g b n t * box b (x-t)) =
      Real.exp (b*x)/h b^(n+2) * ∫ t, g 0 n t * box 0 (x-t)
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    dsimp only
    rw [ih,base,pow_succ _ (n+1),show b*x=b*t+b*(x-t) by ring,Real.exp_add]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
#print axioms g_cont
#print axioms uniform_box
#print axioms tilt_eq
end OrbTilt

namespace OrbSmooth
open Real MeasureTheory Filter Set Function

/-- Asymmetric Cauchy inequality. The denominator is a positive
upper bound for the first mass. -/
theorem quadratic (F : ℝ → ℂ) (A B : ℝ → ℝ) (M : ℝ)
    (hM : 0 < M) (ha : Integrable A) (hb : Integrable B) (hA : (∫ u, A u) ≤ M)
    (h : ∀ u c, 0 ≤ c → 2*c*‖F u‖ ≤ c^2*A u+B u) :
    ‖∫ u, F u‖^2 ≤ M * ∫ u, B u := by
  let X := ‖∫ u, F u‖
  let c := X/M
  have hx : 0 ≤ X := norm_nonneg _
  have hc : 0 ≤ c := by unfold c;positivity
  have hsum := (ha.const_mul (c^2)).add hb
  simp only [Pi.add_def] at hsum
  have h1 : 2*c*X ≤ c^2*M+∫ u, B u := by
    calc
      _ ≤ 2*c*∫ u, ‖F u‖ := mul_le_mul_of_nonneg_left
        (norm_integral_le_integral_norm F) (by positivity)
      _ = ∫ u, 2*c*‖F u‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ u, c^2*A u+B u := integral_mono_of_nonneg (f:=fun u => 2*c*‖F u‖) (g:=fun u => c^2*A u+B u)
        (ae_of_all _ fun u => by change 0 ≤ 2*c*‖F u‖; positivity)
        hsum (ae_of_all _ fun u => h u c hc)
      _ ≤ _ := by
        rw [integral_add (ha.const_mul (c^2)) hb,integral_const_mul]
        gcongr
  change X^2 ≤ _
  unfold c at h1
  field_simp at h1
  nlinarith

/-- Fubini with an integrable dominating function in the column variable.
No finiteness assumption on the unweighted product domain is needed. -/
theorem integrate_bound (F : ℝ → ℝ → ℂ) (A B : ℝ → ℝ → ℝ) (M : ℝ) (D : ℝ → ℝ)
    (hM : 0 < M) (hD : Integrable D)
    (ha : ∀ t, Integrable (A t)) (hA : ∀ t, (∫ u, A t u) ≤ M)
    (hb : Measurable (uncurry B)) (hb0 : ∀ t u, 0 ≤ B t u)
    (hcol : ∀ u, Integrable (fun t => B t u))
    (hD' : ∀ u, (∫ t, B t u) ≤ D u)
    (h : ∀ t u c, 0 ≤ c → 2*c*‖F t u‖ ≤ c^2*A t u+B t u) :
    (∫ t, ‖∫ u, F t u‖^2) ≤ M * ∫ u, D u := by
  have hi : Integrable (uncurry B) (volume.prod volume) := by
    apply (integrable_prod_iff' hb.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hcol,?_⟩
    simp only [uncurry_apply_pair,Real.norm_of_nonneg (hb0 _ _)]
    apply hD.mono'
    · exact hb.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro u
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => hb0 t u))]
    exact hD' u
  refine le_trans (b := ∫ t, M * ∫ u, B t u) ?_ ?_
  · apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.integral_prod_left.const_mul _)
    filter_upwards [hi.prod_right_ae] with t ht
    exact quadratic (F t) (A t) (B t) M hM (ha t) ht (hA t) (h t)
  rw [integral_const_mul,integral_integral_swap hi]
  exact mul_le_mul_of_nonneg_left (integral_mono hi.integral_prod_right hD hD') hM.le
#print axioms integrate_bound
end OrbSmooth
namespace OrbSmooth
open Real MeasureTheory Filter Set Function
def K (x : ℝ) := (Ici (0:ℝ)).indicator (fun t => Real.exp (-t)) x
theorem K_int : Integrable K := by
  unfold K
  rw [integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_neg_Ioi 0
theorem K_one : (∫ t, K t) = 1 := by
  unfold K
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi_zero]
theorem K_nonneg (x : ℝ) : 0 ≤ K x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
theorem K_le (x : ℝ) : K x ≤ 1 := by
  by_cases h : 0 ≤ x
  · rw [K,indicator_of_mem (mem_Ici.mpr h)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  simp [K,h]
theorem K_meas : Measurable K :=
  Measurable.indicator (by fun_prop) measurableSet_Ici

def L (u : ℝ) := u+1/2
def R (u : ℝ) := u+3/2
def W (Y : ℝ → ℂ) (u : ℝ) := ‖Y (L u)‖^2 + ‖Y (R u)‖^2
def row (G : ℝ → ℝ) (t u : ℝ) := G u * K (t-L u)
def side (Y : ℝ → ℂ) (t u : ℝ) :=
   K (t-L u) * W Y u + (Ioc (L u) (R u)).indicator (fun s => ‖Y s‖^2) t

theorem row_bound (G : ℝ → ℝ) (M : ℝ) (hG : Measurable G) (hn : ∀ u, 0 ≤ G u)
    (hu : ∀ u, G u ≤ M) (t : ℝ) :
    Integrable (row G t) ∧ (∫ u, row G t u) ≤ M := by
  let f (u : ℝ) := M*K (t-1/2-u)
  have hf : Integrable f := (K_int.comp_sub_left _).const_mul _
  have he : ∀ u, row G t u ≤ f u := by
    intro u
    unfold row f L
    rw [show t-(u+1/2)=t-1/2-u by ring]
    exact mul_le_mul_of_nonneg_right (hu u) (K_nonneg _)
  have ha : Integrable (row G t) := by
    refine hf.mono' ?_ (ae_of_all _ fun u => ?_)
    · unfold row L
      exact (hG.mul (K_meas.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (show 0 ≤ row G t u from mul_nonneg (hn u) (K_nonneg _))]
      exact he u
  refine ⟨ha,(integral_mono ha hf he).trans_eq ?_⟩
  unfold f
  rw [integral_const_mul,integral_sub_left_eq_self,K_one,mul_one]

theorem side_bound (Y : ℝ → ℂ) (C : ℝ)
    (hY : ∀ x, IntegrableOn (fun t => ‖Y t‖^2) (Ioc x (x+1)) ∧
        (∫ t in Ioc x (x+1), ‖Y t‖^2) ≤ C) (u : ℝ) :
    Integrable (fun t => side Y t u) ∧ (∫ t, side Y t u) ≤ W Y u + C := by
  have h := hY (L u)
  rw [show L u+1=R u by unfold L R;ring] at h
  have ha := (K_int.comp_sub_right (L u)).mul_const (W Y u)
  have hb := h.1.integrable_indicator measurableSet_Ioc
  refine ⟨ha.add hb,?_⟩
  unfold side
  rw [integral_add ha hb,integral_mul_const,integral_sub_right_eq_self,K_one,one_mul,
    integral_indicator measurableSet_Ioc]
  exact add_le_add le_rfl h.2

theorem side_nonneg (Y : ℝ → ℂ) (t u : ℝ) : 0 ≤ side Y t u :=
  add_nonneg (mul_nonneg (K_nonneg _) (by unfold W; positivity))
    (indicator_nonneg (fun s _ => sq_nonneg _) _)

theorem side_meas (Y : ℝ → ℂ) (hY : Measurable Y) : Measurable (uncurry (side Y)) := by
  have hm : MeasurableSet {p : ℝ × ℝ | L p.2 < p.1 ∧ p.1 ≤ R p.2} := by
    unfold L R
    exact (measurableSet_lt (measurable_snd.add measurable_const) measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.add measurable_const))
  unfold uncurry side W Set.indicator
  simp only [Set.mem_Ioc]
  apply Measurable.add
  · have hh : Measurable (fun p : ℝ × ℝ => K (p.1-L p.2)) :=
      K_meas.comp (by unfold L; fun_prop)
    unfold L R at *
    exact hh.mul (((hY.comp (measurable_snd.add measurable_const)).norm.pow_const (2:ℕ)).add ((hY.comp (measurable_snd.add measurable_const)).norm.pow_const (2:ℕ)))
  · exact Measurable.ite hm (by fun_prop) measurable_const
end OrbSmooth
namespace OrbSmooth
open Real MeasureTheory Filter Set Function
open OrbTilt
/-- Arbitrary translates of a positive function tested against the penultimate window.
The hypothesis is local L¹ on all real translates. -/
theorem average (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2)
    (n : ℕ) (X : ℝ → ℝ) (hm : Measurable X) (hn : ∀ t, 0 ≤ X t) (C : ℝ)
    (hl : ∀ x, IntegrableOn X (Ioc x (x+1)) ∧ (∫ t in Ioc x (x+1), X t) ≤ C) :
    Integrable (fun u => g b (n+1) u * X u) ∧
    (∫ u, g b (n+1) u * X u) ≤ Real.exp 1*C := by
  let F (v u : ℝ) := g b n v * box b (u-v) * X u
  have hmG : Measurable (g b n) := by
    cases n with
    | zero => exact box_meas b
    | succ n => exact (g_cont b hb hu _).measurable
  have hmeas : Measurable (uncurry F) := by
    have hmB := box_meas b
    change Measurable (fun p : ℝ × ℝ => g b n p.1 * box b (p.2-p.1) * X p.2)
    fun_prop
  have hf (v u : ℝ) : 0 ≤ F v u :=
    mul_nonneg (mul_nonneg (g_nonneg b hb _ _) (g_nonneg b hb 0 _)) (hn u)
  let D (v : ℝ) := g b n v * Real.exp 1 * C
  have hiD : Integrable D := ((g_int b n).mul_const _).mul_const _
  have hcol (v : ℝ) : Integrable (F v) ∧ (∫ u, F v u) ≤ D v := by
    let I := Ioc (L v) (L v+1)
    let B (u : ℝ) := g b n v * Real.exp 1 * I.indicator X u
    have hi : Integrable B := ((hl _).1.integrable_indicator measurableSet_Ioc).const_mul _
    have hd (u : ℝ) : F v u ≤ B u := by
      by_cases h : u ∈ I
      · unfold B F
        rw [indicator_of_mem h]
        apply mul_le_mul_of_nonneg_right _ (hn _)
        apply mul_le_mul_of_nonneg_left _ (g_nonneg b hb _ _)
        exact (le_abs_self _).trans (box_le b _ hb hu)
      have e : u-v ∉ cell := by
        simp only [I,L,cell,mem_Ioc] at h ⊢
        grind
      unfold B F
      rw [indicator_of_notMem h,box,indicator_of_notMem e,mul_zero,zero_mul,mul_zero]
    have hh : Integrable (F v) := by
      apply hi.mono' (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact ae_of_all _ fun u => by change ‖F v u‖ ≤ B u; rw [Real.norm_of_nonneg (hf v u)]; exact hd _
    refine ⟨hh,(integral_mono hh hi hd).trans ?_⟩
    unfold B D I
    rw [integral_const_mul,integral_indicator measurableSet_Ioc]
    exact mul_le_mul_of_nonneg_left (hl _).2
      (mul_nonneg (g_nonneg b hb _ _) (Real.exp_pos _).le)
  have hfi : Integrable (uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun v => (hcol v).1),?_⟩
    apply hiD.mono' hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro v
    change ‖∫ u, ‖F v u‖‖ ≤ D v
    simp only [Real.norm_of_nonneg (hf v _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hf _))]
    exact (hcol v).2
  have he : (fun u => g b (n+1) u * X u) = fun u => ∫ v, F v u := by
    funext u
    unfold F
    rw [integral_mul_const]
    rfl
  rw [he]
  refine ⟨hfi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hfi]
  refine (integral_mono hfi.integral_prod_left hiD (fun v => (hcol v).2)).trans_eq ?_
  unfold D
  rw [integral_mul_const,integral_mul_const,probability _ hb,one_mul]
#print axioms average
end OrbSmooth
namespace OrbSmooth
open Real MeasureTheory Filter Set Function OrbTilt OrbPrefix
def Local (Y : ℝ → ℂ) (C : ℝ) :=
  ∀ x, IntegrableOn (fun t => ‖Y t‖^2) (Ioc x (x+1)) ∧
        (∫ t in Ioc x (x+1), ‖Y t‖^2) ≤ C
theorem shift {Y : ℝ → ℂ} {C : ℝ} (hl : Local Y C) (d : ℝ) :
    Local (fun t => Y (t+d)) C := by
  intro x
  obtain ⟨hi,hh⟩ := hl (x+d)
  rw [show x+d+1=x+1+d by ring] at hi hh
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hi
  have h := hi'.comp_add_right d
  rw [add_sub_cancel_right,add_sub_cancel_right] at h
  refine ⟨h.1,?_⟩
  have e := intervalIntegral.integral_comp_add_right (a:=x) (b:=x+1) (fun t => ‖Y t‖^2) d
  rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith)] at e
  exact e.trans_le hh

theorem averageW (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ)
    (Y : ℝ → ℂ) (hm : Measurable Y) (C : ℝ) (hl : Local Y C) :
    Integrable (fun u => g b (n+1) u * (W Y u+C)) ∧
    (∫ u, g b (n+1) u * (W Y u+C)) ≤ (2*Real.exp 1+1)*C := by
  have hl' (x : ℝ) : IntegrableOn (W Y) (Ioc x (x+1)) ∧
      (∫ t in Ioc x (x+1), W Y t) ≤ 2*C := by
    obtain ⟨ha,ha'⟩ := shift hl (1/2) x
    obtain ⟨he,he'⟩ := shift hl (3/2) x
    refine ⟨ha.add he,?_⟩
    unfold W L R
    rw [integral_add ha he,two_mul]
    exact add_le_add ha' he'
  obtain ⟨hi,ha⟩ := average b hb hu n (W Y) (by unfold W L R;fun_prop)
    (fun u => by unfold W; positivity) _ hl'
  simp_rw [mul_add (g b (n+1) _) (W Y _) C]
  have hj := (g_int b (n+1)).mul_const C
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_mul_const,probability _ hb]
  linarith

def fmax (n : ℕ) := Real.sqrt 96 / (2*Real.sqrt (↑(n+2:ℕ):ℝ))
theorem smooth (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ)
    (Y : ℝ → ℂ) (hm : Measurable Y) (C : ℝ) (hl : Local Y C)
    (F : ℝ → ℝ → ℂ)
    (h : ∀ t u c, 0 ≤ c → 2*c*‖F t u‖ ≤ c^2*row (g b (n+1)) t u+
        2*Real.exp 2^2*(g b (n+1) u * side Y t u)) :
    (∫ t, ‖∫ u, F t u‖^2) ≤ fmax n * (2*Real.exp 2^2*((2*Real.exp 1+1)*C)) := by
  let G := g b (n+1)
  have hg : Measurable G := (g_cont b hb hu n).measurable
  have hp : ∀ u, 0 ≤ G u := g_nonneg b hb _
  have hM : 0 < fmax n := by unfold fmax;positivity
  have hr := row_bound G (fmax n) hg hp (fun x => uniform_box b x hb hu n)
  obtain ⟨hi,ha⟩ := averageW b hb hu n Y hm C hl
  let q := 2*Real.exp 2^2
  have hq : 0 ≤ q := by unfold q; positivity
  have hs := side_bound Y C hl
  refine (integrate_bound F (row G) (fun t u => q*(G u*side Y t u)) (fmax n)
    (fun u => q*(G u*(W Y u+C))) hM (hi.const_mul _) (fun t => (hr t).1)
    (fun t => (hr t).2) ?_ ?_ ?_ ?_ h).trans ?_
  · exact measurable_const.mul ((hg.comp measurable_snd).mul (side_meas Y hm))
  · exact fun t u => mul_nonneg hq (mul_nonneg (hp _) (side_nonneg _ _ _))
  · exact fun u => ((hs u).1.const_mul _).const_mul _
  · intro u
    rw [integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs u).2 (hp _)) hq
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hq) hM.le
#print axioms smooth
end OrbSmooth
namespace OrbSmooth
open Real MeasureTheory Filter Set Function OrbTilt OrbPrefix
variable (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ)
def Y (b t : ℝ) := (↑(Real.exp (-b*t)):ℂ) * read μ a id step t
def segment (t u : ℝ) := ∫ y in Ioc (L u) (R u), step t y * a y ∂μ
theorem step_le (t y : ℝ) : ‖step t y‖ ≤ 1 := by
  by_cases h : y ≤ t
  · rw [step,ite_eq_left h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)
  simp [step,h]
omit [SFinite μ] in
theorem step_int (ha : Measurable a) (hi : Integrable a μ) (t : ℝ) :
    Integrable (fun y => step t y * a y) μ := by
  refine hi.norm.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((step_meas.comp (measurable_const.prodMk measurable_id)).mul ha).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (step_le _ _)
theorem Y_meas (ha : Measurable a) (b : ℝ) : Measurable (Y μ a b) := by
  have h : Measurable (fun p : ℝ × ℝ => step p.1 p.2 * a p.2) :=
    step_meas.mul (ha.comp measurable_snd)
  exact (Measurable.mul (by fun_prop : Measurable (fun t : ℝ => (↑(Real.exp (-b*t)):ℂ)))
    (h.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable)
omit [SFinite μ] in
theorem segment_zero (t u : ℝ) (ht : t ≤ L u) : segment μ a t u = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  simp [step,not_le.mpr (ht.trans_lt hy.1)]
omit [SFinite μ] in
theorem localized (ha : Measurable a) (hi : ∀ t, IntegrableOn a (Iic t) μ)
    (t : ℝ) : Integrable (fun y => step t y*a y) μ := by
  have hh := step_int μ _ (ha.indicator measurableSet_Iic)
    ((hi t).integrable_indicator measurableSet_Iic) t
  refine hh.congr (ae_of_all _ fun y => ?_)
  by_cases h : y ≤ t <;> simp [step,h]
omit [SFinite μ] in
theorem segment_eq (ha : Measurable a) (hi : ∀ t, IntegrableOn a (Iic t) μ)
    (t u : ℝ) (ht : L u < t) :
    segment μ a t u =
      ↑(Real.exp (min t (R u)-t)) * read μ a id step (min t (R u)) -
      ↑(Real.exp (L u-t)) * read μ a id step (L u) := by
  set v := min t (R u)
  have hv : L u ≤ v := le_min ht.le (by unfold L R;linarith)
  unfold segment OrbPrefix.read
  simp only [id_eq]
  rw [←integral_indicator measurableSet_Ioc,←integral_const_mul,←integral_const_mul,
    ←integral_sub ((localized μ a ha hi v).const_mul _) ((localized μ a ha hi (L u)).const_mul _)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  have e (x : ℝ) (hy : y ≤ x) :
      ↑(Real.exp (x-t)) * (step x y * a y) = (↑(Real.exp (y-t)):ℂ) * a y := by
    rw [step,ite_eq_left hy,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,
      show x-t+(y-x)=y-t by ring]
  by_cases h : y ≤ L u
  · rw [indicator_of_notMem (show y ∉ Ioc (L u) (R u) from fun z => not_lt.mpr h z.1)]
    simp only [e _ (h.trans hv),e _ h,sub_self]
  have hn := lt_of_not_ge h
  by_cases h' : y ≤ v
  · rw [indicator_of_mem (show y ∈ Ioc (L u) (R u) from ⟨hn,(le_min_iff.mp h').2⟩)]
    rw [e _ h']
    simp only [step,ite_eq_left (le_min_iff.mp h').1,ite_eq_right h,zero_mul,mul_zero,sub_zero]
  simp only [step,ite_eq_right h,ite_eq_right h',zero_mul,mul_zero,sub_zero]
  by_cases hr : y ≤ R u
  · have hn' : ¬ y ≤ t := fun hy => h' (le_min hy hr)
    simp [hn']
  rw [indicator_of_notMem (show y ∉ Ioc (L u) (R u) from fun z => hr z.2)]
#print axioms segment_eq
end OrbSmooth
namespace OrbSmooth
open Real MeasureTheory Filter Set Function OrbTilt OrbPrefix
variable (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ)
def factor (b : ℝ) (n : ℕ) (u : ℝ) := g 0 (n+1) u / h b^(n+3)
def slice (b : ℝ) (n : ℕ) (t u : ℝ) := (factor b n u:ℂ)*segment μ a t u
theorem factor_nn (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (u : ℝ) : 0 ≤ factor b n u :=
  div_nonneg (g_nonneg 0 le_rfl _ _) (pow_nonneg (le_trans zero_le_one (h_one b hb)) _)
omit [SFinite μ] in
theorem gain (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ)
    (t u x : ℝ) (ht : L u ≤ t) (hx : x ≤ R u) :
    factor b n u * ‖(↑(Real.exp (x-t)):ℂ) * read μ a id step x‖ ≤
    Real.exp 2 * row (g b (n+1)) t u * ‖Y μ a b x‖ := by
  have hk : K (t-L u) = Real.exp (-(t-L u)) := indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr ht)) _
  have hp : 0 < h b := lt_of_lt_of_le zero_lt_one (h_one b hb)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Y,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [row,hk,tilt_eq b,factor]
  have hh : Real.exp (x-t) ≤ Real.exp 2*Real.exp (b*u)*Real.exp (-(t-L u))*Real.exp (-b*x) := by
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    unfold R at hx
    unfold L
    nlinarith [mul_le_mul_of_nonneg_left hx hb]
  rw [show n+3=n+1+1+1 by omega,pow_succ (h b) (n+1+1)]
  field_simp
  have hg := g_nonneg 0 le_rfl (n+1) u
  rw [show -b*x= -(x*b) by ring] at hh
  nlinarith [mul_le_mul_of_nonneg_right (hh.trans
    (le_mul_of_one_le_right (by positivity) (h_one b hb))) hg]

theorem side_sq (Z : ℝ → ℂ) (t u : ℝ) (ht : L u < t) :
    K (t-L u) * (‖Z (min t (R u))‖+‖Z (L u)‖)^2 ≤ 2*side Z t u := by
  have hk := K_nonneg (t-L u)
  have hp := K_le (t-L u)
  have hm (v : ℝ) := mul_le_mul_of_nonneg_left
    (show (‖Z v‖+‖Z (L u)‖)^2 ≤ 2*(‖Z v‖^2+‖Z (L u)‖^2) by
      nlinarith [sq_nonneg (‖Z v‖-‖Z (L u)‖)]) hk
  unfold side W
  rcases le_or_gt t (R u) with h|h
  · rw [min_eq_left h,indicator_of_mem (show t ∈ Ioc (L u) (R u) from ⟨ht,h⟩)]
    linarith [hm t,mul_le_mul_of_nonneg_right hp (sq_nonneg ‖Z t‖),
      mul_nonneg hk (sq_nonneg ‖Z (R u)‖)]
  rw [min_eq_right h.le,indicator_of_notMem (show t ∉ Ioc (L u) (R u) from fun z => not_le.mpr h z.2)]
  linarith [hm (R u)]

omit [SFinite μ] in
theorem point (ha : Measurable a) (hi : ∀ t, IntegrableOn a (Iic t) μ)
    (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ) (t u c : ℝ) (hc : 0 ≤ c) :
    2*c*‖slice μ a b n t u‖ ≤ c^2*row (g b (n+1)) t u+
        2*Real.exp 2^2*(g b (n+1) u * side (Y μ a b) t u) := by
  let Z := Y μ a b
  let G := g b (n+1)
  let X := ‖Z (min t (R u))‖+‖Z (L u)‖
  have hg : 0 ≤ G u := g_nonneg b hb _ _
  have hr : 0 ≤ row G t u := mul_nonneg hg (K_nonneg _)
  rcases le_or_gt t (L u) with ht|ht
  · rw [slice,segment_zero μ a t u ht,mul_zero,norm_zero,mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hr)
      (mul_nonneg (by positivity) (mul_nonneg hg (side_nonneg _ _ _)))
  have hs : ‖slice μ a b n t u‖ ≤ Real.exp 2 * row G t u * X := by
    rw [slice,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (factor_nn b hb _ _),
      segment_eq μ a ha hi t u ht]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (factor_nn b hb _ _)).trans ?_
    unfold X
    rw [mul_add,mul_add]
    exact add_le_add (gain μ a b hb hu n t u _ ht.le (min_le_right _ _))
      (gain μ a b hb hu n t u _ ht.le (by unfold L R;linarith))
  have hq := mul_nonneg hr (sq_nonneg (c-Real.exp 2*X))
  have hk : row G t u * X^2 ≤ 2*(G u*side Z t u) := by
    unfold row
    rw [mul_assoc,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (side_sq Z t u ht) hg
  change _ ≤ c^2*row G t u+2*Real.exp 2^2*(G u*side Z t u)
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*c by positivity),
    mul_le_mul_of_nonneg_left hk (sq_nonneg (Real.exp 2))]
#print axioms point
end OrbSmooth
namespace OrbSmooth
open Real MeasureTheory Filter Set Function OrbTilt OrbPrefix
variable (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ)
def normed (b : ℝ) (n : ℕ) (y : ℝ) := (↑(g 0 (n+2) y / h b^(n+3)):ℂ)*a y
theorem box_zero (u y : ℝ) :
    box 0 (y-u) = (Ioc (L u) (R u)).indicator (fun _ => (1:ℝ)) y := by
  have hz : h 0 = 1 := by simp [h,cell,Real.volume_real_Ioc];norm_num
  have he : y-u ∈ cell ↔ y ∈ Ioc (L u) (R u) := by
    simp only [cell,mem_Ioc,L,R]
    constructor <;> intro h <;> constructor <;> linarith
  simp only [box,indicator,he,zero_mul,Real.exp_zero,hz,div_one]

theorem decompose (ha : Measurable a) (hi : ∀ t, IntegrableOn a (Iic t) μ)
    (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (t : ℝ) :
    read μ (normed a b n) id step t = ∫ u, slice μ a b n t u := by
  let f (u y : ℝ) := (↑(factor b n u * box 0 (y-u)):ℂ) * (step t y * a y)
  have hf : Measurable (uncurry f) := by
    have hg := (g_cont 0 le_rfl (by norm_num) n).measurable
    have hm := box_meas 0
    have hs : Measurable (step t) := step_meas.comp (measurable_const.prodMk measurable_id)
    unfold uncurry f factor
    fun_prop
  have hfi : Integrable (uncurry f) (volume.prod μ) := by
    have hk : Integrable (factor b n) := (g_int 0 _).div_const _
    refine (hk.mul_prod (localized μ a ha hi t).norm).mono' hf.aestronglyMeasurable ?_
    apply ae_of_all
    rintro ⟨u,y⟩
    change ‖f u y‖ ≤ factor b n u * ‖step t y*a y‖
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,box_zero]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases h : y ∈ Ioc (L u) (R u)
    · rw [indicator_of_mem h,mul_one,abs_of_nonneg (factor_nn b hb n u)]
    rw [indicator_of_notMem h,mul_zero,abs_zero]
    exact factor_nn b hb n u
  have h1 (u : ℝ) : (∫ y, f u y ∂μ) = slice μ a b n t u := by
    unfold slice segment
    rw [←integral_indicator measurableSet_Ioc,←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    by_cases he : y ∈ Ioc (L u) (R u) <;> simp [f,box_zero,he]
  have h2 (y : ℝ) : (∫ u, f u y) = step t y * normed a b n y := by
    unfold f normed
    rw [integral_mul_const,integral_complex_ofReal]
    have he : (∫ u, factor b n u * box 0 (y-u)) = g 0 (n+2) y / h b^(n+3) := by
      unfold factor
      simp_rw [div_mul_eq_mul_div]
      rw [integral_div]
      rfl
    rw [he];ring
  simp_rw [← h1]
  rw [integral_integral_swap hfi]
  exact integral_congr_ae (ae_of_all _ fun y => (h2 y).symm)
#print axioms decompose


open Real MeasureTheory Filter Set Function OrbTilt OrbPrefix
def UnitLocal (Z : ℝ → ℂ) (C : ℝ) := ∀ m : ℕ,
  IntegrableOn (fun t => ‖Z t‖^2) (Ioc (m:ℝ) (m+1)) ∧
        (∫ t in Ioc (m:ℝ) (m+1), ‖Z t‖^2) ≤ C

theorem local_of_unit {Z : ℝ → ℂ} {C : ℝ} (hn : 0 ≤ C)
    (hz : ∀ x, x < 0 → Z x = 0) (hl : UnitLocal Z C) : Local Z (2*C) := by
  intro x
  let f (y : ℝ) := ‖Z y‖^2
  by_cases hx : 0 ≤ x
  · let n := ⌊x⌋₊
    have h1 : (n:ℝ) ≤ x := Nat.floor_le hx
    have h2 : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
    let A := Ioc (n:ℝ) (n+1)
    let B := Ioc ((n:ℝ)+1) (n+1+1)
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun y hy hy' => hy'.1.not_ge hy.2
    have hsub : Ioc x (x+1) ⊆ A ∪ B := by
      intro y hy
      rcases le_or_gt y ((n:ℝ)+1) with h|h
      · exact Or.inl ⟨h1.trans_lt hy.1,h⟩
      exact Or.inr ⟨h,hy.2.trans (by linarith)⟩
    obtain ⟨ha,hA⟩ := hl n
    have h := hl (n+1)
    rw [Nat.cast_add,Nat.cast_one] at h
    have hi : IntegrableOn f (A ∪ B) := ha.union h.1
    refine ⟨hi.mono_set hsub,?_⟩
    refine (setIntegral_mono_set hi (ae_of_all _ fun t => sq_nonneg _) (Eventually.of_forall (fun _ h => hsub h))).trans ?_
    rw [setIntegral_union hAB measurableSet_Ioc ha h.1,two_mul]
    exact add_le_add hA h.2
  let A := Ioc x 0
  let B := Ioc (0:ℝ) 1
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun y hy hy' => hy'.1.not_ge hy.2
  have hsub : Ioc x (x+1) ⊆ A ∪ B := by
    intro y hy
    rcases le_or_gt y 0 with h|h
    · exact Or.inl ⟨hy.1,h⟩
    exact Or.inr ⟨h,hy.2.trans (by linarith)⟩
  have he : f =ᵐ[volume.restrict A] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_Ioc),
      Measure.ae_ne _ (0:ℝ)] with y hy hy'
    simp [f,hz y (lt_of_le_of_ne hy.2 hy')]
  have ha : IntegrableOn f A := (integrable_zero _ _ _).congr he.symm
  have h := hl 0
  rw [Nat.cast_zero,zero_add] at h
  have hi : IntegrableOn f (A ∪ B) := ha.union h.1
  refine ⟨hi.mono_set hsub,?_⟩
  refine (setIntegral_mono_set hi (ae_of_all _ fun t => sq_nonneg _) (Eventually.of_forall (fun _ h => hsub h))).trans ?_
  rw [setIntegral_union hAB measurableSet_Ioc ha h.1,integral_congr_ae he,integral_zero,zero_add]
  exact h.2.trans (by linarith)
#print axioms local_of_unit

theorem support (n : ℕ) (x : ℝ) (hx : ((n:ℝ)+1)*(3/2) < x) : g 0 n x = 0 := by
  induction n generalizing x with
  | zero =>
    have he : x ∉ cell := by intro h;have := h.2;norm_num at hx;linarith
    rw [g,box,indicator_of_notMem he]
  | succ n ih =>
    push_cast at hx
    change (∫ u, g 0 n u * box 0 (x-u)) = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
    change g 0 n u * box 0 (x-u) = 0
    by_cases h : ((n:ℝ)+1)*(3/2) < u
    · rw [ih u h,zero_mul]
    have he : x-u ∉ cell := by intro ht; have := ht.2;linarith
    rw [box,indicator_of_notMem he,mul_zero]
#print axioms support



theorem smoothing (ha : Measurable a) (hi : ∀ t, IntegrableOn a (Iic t) μ)
    (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ) (C : ℝ)
    (hl : Local (Y μ a b) C) :
    (∫ t, ‖read μ (normed a b n) id mode t‖^2 * weight t) ≤
    2 * (fmax n * (2*Real.exp 2^2*((2*Real.exp 1+1)*C))) := by
  have hg := (g_cont 0 le_rfl (by norm_num) (n+1)).measurable
  have hme : Measurable (normed a b n) := by unfold normed;fun_prop
  have hint : Integrable (normed a b n) μ := by
    have hp : 0 < h b := lt_of_lt_of_le zero_lt_one (h_one b hb)
    let T := ((↑(n+2:ℕ):ℝ)+1)*(3/2)
    have hi' := ((hi T).integrable_indicator measurableSet_Iic)
    apply (hi'.norm.const_mul (fmax (n+1)/h b^(n+3))).mono' hme.aestronglyMeasurable
    apply ae_of_all
    intro y
    by_cases hy : y ≤ T
    case neg =>
      have he := support (n+2) y (lt_of_not_ge hy)
      simp [normed,he,hy]
    rw [indicator_of_mem (Set.mem_Iic.mpr hy)]
    unfold normed
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg (g_nonneg 0 le_rfl _ _) (by positivity))]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (uniform_box 0 y le_rfl (by norm_num) (n+1)) (by positivity))
      (norm_nonneg _)
  have h := prefix_identity μ (normed a b n) id hme hint measurable_id
  rw [Complex.ofReal_injective (h.1.trans h.2)]
  simp_rw [decompose μ a ha hi b hb n]
  exact mul_le_mul_of_nonneg_left (smooth b hb hu n _ (Y_meas μ a ha b) C hl _
    (point μ a ha hi b hb hu n)) (by norm_num)
#print axioms smoothing
theorem smoothing_unit (ha : Measurable a) (hi : ∀ t, IntegrableOn a (Iic t) μ)
    (hz : ∀ x, x < 0 → a x = 0) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2)
    (n : ℕ) (C : ℝ) (hc : 0 ≤ C) (hl : UnitLocal (Y μ a b) C) :
    (∫ t, ‖read μ (normed a b n) id mode t‖^2 * weight t) ≤
    2 * (fmax n * (2*Real.exp 2^2*((2*Real.exp 1+1)*(2*C)))) := by
  apply smoothing μ a ha hi b hb hu n
  refine local_of_unit hc ?_ hl
  intro x hx
  have he : read μ a id step x = 0 := by
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro y
    by_cases hxy : y ≤ x
    · simp [hz y (hxy.trans_lt hx)]
    simp [step,hxy]
  rw [Y,he,mul_zero]
#print axioms smoothing_unit

end OrbSmooth

namespace OrbPrefix
open MeasureTheory OrbPrefixDiscrete
open scoped Convolution
def rawBox (a : ℝ) := (Set.Ioc (1-a) (1+a)).indicator (fun _ => 1/(2*a))
def window (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => rawBox a
  | n+1 => window a n ⋆ rawBox a

theorem window_support (a : ℝ) (n : ℕ) (x : ℝ) (hx : (1+a)*((n:ℝ)+1) < x) :
    window a n x = 0 := by
  induction n generalizing x with
  | zero =>
    have he : x ∉ Set.Ioc (1-a) (1+a) := by intro h;have := h.2;norm_num at hx;linarith
    rw [window,rawBox,Set.indicator_of_notMem he]
  | succ n ih =>
    push_cast at hx
    change (∫ u, window a n u * rawBox a (x-u)) = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
    change window a n u * rawBox a (x-u) = 0
    by_cases h : (1+a)*((n:ℝ)+1) < u
    · rw [ih u h,zero_mul]
    have he : x-u ∉ Set.Ioc (1-a) (1+a) := by intro ht; have := ht.2;linarith
    rw [rawBox,Set.indicator_of_notMem he,mul_zero]

theorem box_terminal (a : ℝ) (n : ℕ) (c : ℕ → ℂ) (J : ℕ)
    (hJ : Real.exp ((1+a)*((n:ℝ)+1)) ≤ J) :
    let w := window a n
    let S := Finset.Icc 2 J
    let A := partialC S (atom c w)
    (∀ i : ℕ, J < i → atom c w i = 0) ∧
    (∫ t : ℝ, ‖∑ i ∈ S, mode t (Real.log i) *
        (c i / (↑(Real.sqrt i) : ℂ) * ↑(w (Real.log i)))‖^2 / (π*(1+t^2))) =
      (∑ j ∈ Finset.Ico 1 J, (invSq j-invSq (j+1))*‖A j‖^2) + invSq J*‖A J‖^2 := by
  intro w S A
  obtain ⟨ht,he⟩ := corrected_terminal c w _ (window_support a n) J hJ
  refine ⟨ht,he.trans ?_⟩
  congr 1
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  intro i hi h
  have hi' := Finset.mem_range.mp hi
  have hz : i = 0 := by simp only [Finset.mem_Ico] at h; omega
  have hz' : A i = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact ite_eq_right (by omega : ¬j ≤ i)
  simp [hz']
#print axioms box_terminal
end OrbPrefix


namespace OrbSmooth
open MeasureTheory Set Real
theorem local_prefix {Z : ℝ → ℂ} {C : ℝ} (hl : UnitLocal Z C) (n : ℕ) :
    IntegrableOn (fun t => ‖Z t‖^2) (Ioc 0 (n:ℝ)) ∧
      (∫ t in Ioc 0 (n:ℝ), ‖Z t‖^2) ≤ n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← Set.Ioc_union_Ioc_eq_Ioc (by positivity : 0 ≤ (n:ℝ))
      (by linarith : (n:ℝ) ≤ n+1)]
    have hd : Disjoint (Ioc 0 (n:ℝ)) (Ioc (n:ℝ) (n+1)) :=
      disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
    refine ⟨ih.1.union (hl n).1,?_⟩
    rw [setIntegral_union hd measurableSet_Ioc ih.1 (hl n).1,add_mul,one_mul]
    exact add_le_add ih.2 (hl n).2

def stopped (Z : ℝ → ℂ) (k : ℕ) :=
  (2 * ∫ t in Ioc 0 (Real.log ((2:ℝ)^(2^k:ℕ))), ‖Z t‖^2) / 4^k

theorem stopped_summable {Z : ℝ → ℂ} {C : ℝ} (hl : UnitLocal Z C) :
    Summable (stopped Z) := by
  have hs : Summable (fun k : ℕ => 2*C*(1/2:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  apply Summable.of_nonneg_of_le _ _ hs
  · intro k
    unfold stopped
    exact div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) (by positivity)
  intro k
  have he : Real.log ((2:ℝ)^(2^k:ℕ)) ≤ (↑(2^k:ℕ):ℝ) := by
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hsub : Ioc 0 (Real.log ((2:ℝ)^(2^k:ℕ))) ⊆ Ioc 0 (↑(2^k:ℕ):ℝ) := fun _ h => ⟨h.1,h.2.trans he⟩
  obtain ⟨hi,hh⟩ := local_prefix hl (2^k)
  have hk := setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (fun _ h => hsub h))
  unfold stopped
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hk.trans hh)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ 4^k)).trans_eq ?_
  push_cast
  rw [show (1/2:ℝ)=2/4 by norm_num,div_pow]
  ring
#print axioms stopped_summable
end OrbSmooth

namespace OrbTilt
theorem reflect_H (w : ℂ) : H (-w) = Complex.exp (-(2*w))*H w := by
  by_cases h : w = 0
  · simp [h]
  rw [H,ite_eq_right (neg_ne_zero.mpr h),H,ite_eq_right h,neg_div,Complex.sinh_neg,
    ← mul_div_assoc,← mul_assoc (Complex.exp (-(2*w))),← Complex.exp_add,show -(2*w)+w= -w by ring]
  ring

theorem profile_reflect (b t : ℝ) :
    ‖H (z (-b) (-t)) / H (↑(-b):ℂ)‖ = ‖H (z b t) / H b‖ := by
  rw [show z (-b) (-t)= -z b t by unfold z;push_cast;ring,
    Complex.ofReal_neg,reflect_H,reflect_H,norm_div,norm_div,norm_mul,norm_mul,
    Complex.norm_exp,Complex.norm_exp]
  have he : (-(2*z b t)).re = (-(2*(b:ℂ))).re := by simp [z]
  rw [he,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem uniform_strip (b t : ℝ) (hb : |b| ≤ 1/2) :
    ‖H (z b t) / H b‖^2 * (1+t^2/32) ≤ 1 := by
  rcases le_total 0 b with h|h
  · exact uniform b t h ((le_abs_self b).trans hb)
  have he := uniform (-b) (-t) (by linarith) ((neg_le_abs b).trans hb)
  rw [profile_reflect,neg_sq] at he
  exact he

theorem strip_integral (b : ℝ) (N : ℕ) (hb : |b| ≤ 1/2) (hn : 2 ≤ N) :
    MeasureTheory.Integrable (fun t => ‖H (z b t) / H b‖^N) ∧
    (∫ t : ℝ, ‖H (z b t) / H b‖^N) ≤ Real.pi * Real.sqrt 96 / Real.sqrt N := by
  rcases le_total 0 b with h|h
  · exact integral_bound b N h ((le_abs_self b).trans hb) hn
  obtain ⟨hi,hh⟩ := integral_bound (-b) N (by linarith) ((neg_le_abs b).trans hb) hn
  have he : (fun t => ‖H (z b t)/H b‖^N) = fun t => ‖H (z (-b) (-t))/H (↑(-b):ℂ)‖^N :=
    funext fun t => by rw [profile_reflect]
  rw [he]
  constructor
  · simpa using hi.comp_sub_left 0
  simpa using (integral_sub_left_eq_self (fun t => ‖H (z (-b) t)/H (↑(-b):ℂ)‖^N) volume 0).trans_le hh
#print axioms uniform_strip
#print axioms strip_integral
end OrbTilt

namespace OrbSaving
open Real
theorem distance (X β : ℝ) (hx : 0 < X) (hb : β ≤ 1)
    (h : 1/(1/(12*X)+1-β) ≤ 5/(6*(1/(12*X)))+X) :
    1/(132*X) ≤ 1-β := by
  have hd : 0 < 1/(12*X)+1-β := by
    have hp : 0 < 1/(12*X) := by positivity
    linarith
  rw [show 5/(6*(1/(12*X)))+X = 11*X by field_simp;ring] at h
  rw [div_le_iff₀ hd] at h
  rw [div_le_iff₀ (by positivity)]
  field_simp at h
  linarith

theorem region (n h β : ℝ) (hn : 0 < n) (hh : 0 < h) (hb : β ≤ 1)
    (hψ : let X := 13*n*h
          let η := 1/(12*X)
          1/(η+1-β) ≤ 5/(6*η)+X) :
    1/(1872*n*h) ≤ 1-β := by
  refine le_trans ?_ (distance (13*n*h) β (by positivity) hb hψ)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_pos hn hh]

theorem amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  have h := mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ 4*(x+y)+z by positivity)
  have k := mul_nonneg hz (sq_nonneg (x-y))
  linarith

theorem saving (n h N : ℝ) (hn : 0 < n) (hh : 0 < h) (hN : 0 < N) :
    1/4 * N ^ (1/3:ℝ) < 15*n*Real.log 2/16 + 15*h/16 + N/(936*n*h) := by
  have h2 : (69:ℝ)/100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : 0 < Real.log 2 := by linarith
  have he : (N ^ (1/3:ℝ))^3 = N := by
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have hl := amgm (15*n*Real.log 2/16) (15*h/16) (N/(936*n*h))
    (by positivity) (by positivity) (by positivity)
  by_contra! hk
  have hbad := hl.trans (pow_le_pow_left₀ (by positivity) hk 3)
  rw [mul_pow _ _ 3,he] at hbad
  field_simp at hbad
  linarith
#print axioms region
#print axioms saving
end OrbSaving


end
end

/- Second part: Mixing.lean. -/
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace FixedMix
set_option maxHeartbeats 750000

def U : Measure ℝ := volume.restrict (Set.Icc (1:ℝ) 2)
instance : IsProbabilityMeasure U := by
  constructor
  simp [U,Real.volume_Icc]
  norm_num

def law : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => U)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- After fixing all other summands, one nearly cancelling coefficient
confines every other such choice to a real interval of length 4δ. -/
theorem small (z v : E) (δ : ℝ) (hd : 0 ≤ δ) :
    U {x : ℝ | ‖z+x • v‖ < δ*‖v‖} ≤ ENNReal.ofReal (4*δ) := by
  let S := {x : ℝ | ‖z+x • v‖ < δ*‖v‖}
  change U S ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  change ‖z+y • v‖ < δ*‖v‖ at hy
  have hv : 0 < ‖v‖ := by
    by_contra! h
    exact (mul_nonpos_of_nonneg_of_nonpos hd h).not_gt ((norm_nonneg _).trans_lt hy)
  have hs : S ⊆ Set.Icc (y-2*δ) (y+2*δ) := by
    intro x hx
    change ‖z+x • v‖ < δ*‖v‖ at hx
    have hh := norm_sub_le (z+x • v) (z+y • v)
    rw [add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs] at hh
    have hl : |x-y| < 2*δ := by
      apply lt_of_mul_lt_mul_right _ hv.le
      linarith
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
    exact ⟨by linarith,by linarith⟩
  refine (measure_mono hs).trans ?_
  unfold U
  refine (Measure.restrict_le_self _).trans ?_
  rw [Real.volume_Icc,show y+2*δ-(y-2*δ)=4*δ by ring]
#print axioms small

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
def mix (s : Finset ℕ) (V : ℕ → E) (u : ℕ → ℝ) := ∑ j ∈ s, u j • V j

/-- Condition on the complementary finite sum. Only one coordinate has
to be independent of that sum. -/
theorem pivot (s : Finset ℕ) (V : ℕ → E) (i : ℕ) (hi : i ∈ s) (δ : ℝ) (hd : 0 ≤ δ) :
    law {u | ‖mix s V u‖ < δ*‖V i‖} ≤ ENNReal.ofReal (4*δ) := by
  let X (j : ℕ) (u : ℕ → ℝ) := u j • V j
  let R := ∑ j ∈ s.erase i, X j
  let B := {p : E × E | ‖p.1+p.2‖ < δ*‖V i‖}
  have hm : ∀ j, Measurable (X j) := by intro j;unfold X;fun_prop
  have hr : Measurable R := by unfold R;fun_prop
  have hb : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hind : iIndepFun X law := by
    exact iIndepFun_infinitePi (P:=fun _ : ℕ => U) (X:=fun j (x : ℝ) => x • V j)
      (by intro j;fun_prop)
  have he : {u | ‖mix s V u‖ < δ*‖V i‖} = (fun u => (R u,X i u)) ⁻¹' B := by
    ext u
    change ‖mix s V u‖ < _ ↔ ‖R u+X i u‖ < _
    unfold mix R X
    rw [Finset.sum_apply,Finset.sum_erase_add _ _ hi]
  have hmX : law.map (X i) = U.map (fun x : ℝ => x • V i) := by
    change law.map ((fun x : ℝ => x • V i) ∘ (fun u : ℕ → ℝ => u i)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    unfold law
    rw [Measure.infinitePi_map_eval]
  have hri : IndepFun R (X i) law :=
    hind.indepFun_finsetSum_of_notMem hm (Finset.notMem_erase i s)
  rw [he,← Measure.map_apply (hr.prodMk (hm i)) hb,
    hri.map_prod_eq_prod_map_map hr.aemeasurable (hm i).aemeasurable,hmX,Measure.prod_apply hb]
  have : IsProbabilityMeasure (law.map R) := ⟨by rw [Measure.map_apply hr MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine le_trans (b := ∫⁻ _ : E, ENNReal.ofReal (4*δ) ∂law.map R) ?_ (by simp)
  apply lintegral_mono
  intro z
  dsimp only
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hb)]
  exact small z _ δ hd
#print axioms pivot
end FixedMix
namespace FixedMix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option maxHeartbeats 750000

/-- A maximal pivot and the first Borel–Cantelli lemma give one sequence.
The exceptional events for distinct stages may be dependent. -/
theorem exists_common (F : ℕ → Finset ℕ) (V : ℕ → ℕ → E) :
    ∃ u : ℕ → ℝ, (∀ i, u i ∈ Icc (1:ℝ) 2) ∧
      ∀ᶠ n in atTop, ∀ j ∈ F n, (1/(n:ℝ)^2)*‖V n j‖ ≤ ‖mix (F n) (V n) u‖ := by
  let δ (n : ℕ) := 1/(n:ℝ)^2
  let bad (n : ℕ) := {u | ∃ j ∈ F n, ‖mix (F n) (V n) u‖ < δ n*‖V n j‖}
  have hd (n : ℕ) : 0 ≤ δ n := by unfold δ;positivity
  have hp (n : ℕ) : law (bad n) ≤ ENNReal.ofReal (4*δ n) := by
    rcases (F n).eq_empty_or_nonempty with he|he
    · simp [bad,he]
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (F n) (fun j => ‖V n j‖) he
    refine (measure_mono ?_).trans (pivot (F n) (V n) i hi (δ n) (hd n))
    rintro u ⟨j,hj,hlt⟩
    exact hlt.trans_le (mul_le_mul_of_nonneg_left (hmax j hj) (hd n))
  have hs : Summable (fun n => 4*δ n) := by
    have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [δ] using h.mul_left (4:ℝ)
  have hfinite : (∑' n, law (bad n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hp)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num) (hd n)) hs]
    exact ENNReal.ofReal_ne_top
  have hu : ∀ᵐ u ∂law, ∀ i, u i ∈ Icc (1:ℝ) 2 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => U) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  obtain ⟨u,hu',hn⟩ := (hu.and (ae_eventually_notMem hfinite)).exists
  refine ⟨u,hu',?_⟩
  filter_upwards [hn] with n hn
  intro j hj
  exact not_lt.mp fun h => hn ⟨j,hj,h⟩
#print axioms exists_common
end FixedMix

namespace FixedMix
open Real
set_option maxHeartbeats 750000
def rate (X : ℕ → ℝ) (n : ℕ) := Real.log (1+X n)/(n:ℝ)
theorem lower_bound {X Y : ℕ → ℝ} {C : ℝ} (hx : ∀ n, 0 ≤ X n) (hy : ∀ n, 0 ≤ Y n)
    (hc : 1 ≤ C) (hl : ∀ᶠ n : ℕ in atTop, X n ≤ C*(n:ℝ)^2*Y n) :
    ∀ᶠ n : ℕ in atTop, rate X n - (Real.log C/n + 2*(Real.log n/n)) ≤ rate Y n := by
  filter_upwards [hl,eventually_ge_atTop 1] with n h hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < C := by linarith
  have hq : 0 < (n:ℝ) := by linarith
  have h1 : 1 ≤ C*(n:ℝ)^2 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hn')
  have h2 := Real.log_le_log (show 0 < 1+X n by linarith [hx n])
    (show 1+X n ≤ C*(n:ℝ)^2*(1+Y n) by linarith)
  rw [Real.log_mul (by positivity) (by linarith [hy n] : 1+Y n ≠ 0),
    Real.log_mul hp.ne' (by positivity),Real.log_pow] at h2
  norm_num at h2
  unfold rate
  field_simp
  linarith

theorem upper_bound {X : ℕ → ℝ} {A H : ℝ} (hx : ∀ n, 0 ≤ X n)
    (ha : 0 ≤ A) (hh : 1 ≤ H) (hu : ∀ᶠ n in atTop, X n ≤ A*H^n) :
    ∀ᶠ n : ℕ in atTop, rate X n ≤ Real.log (1+A)/n+Real.log H := by
  filter_upwards [hu,eventually_gt_atTop 0] with n h hn
  have hp : 0 < H := by linarith
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 := Real.log_le_log (show 0 < 1+X n by linarith [hx n])
    (show 1+X n ≤ (1+A)*H^n by linarith [one_le_pow₀ hh (n:=n)])
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h2
  unfold rate
  field_simp
  linarith

theorem sandwich {Z : ℕ → ℕ → ℝ} {X : ℕ → ℝ} {L : ℕ → ℝ} {A H : ℝ}
    (hs : IsLUB (Set.range L) (Real.log H)) (ha : 0 ≤ A) (hh : 1 ≤ H)
    (hz : ∀ j n, 0 ≤ Z j n) (hr : ∀ j, Tendsto (rate (Z j)) atTop (𝓝 (L j)))
    (hx : ∀ n, 0 ≤ X n) (hu : ∀ᶠ n in atTop, X n ≤ A*H^n)
    (hl : ∀ j, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, Z j n ≤ C*(n:ℝ)^2*X n) :
    Tendsto (rate X) atTop (𝓝 (Real.log H)) := by
  apply tendsto_order.mpr
  constructor
  · intro a h
    obtain ⟨_,⟨j,rfl⟩,hj,_⟩ := hs.exists_between h
    obtain ⟨C,hc,hj'⟩ := hl j
    have hlog : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n => rate (Z j) n - (Real.log C/n+2*(Real.log n/n))) atTop
        (𝓝 (L j)) := by
      simpa using (hr j).sub (((tendsto_const_nhds (x:=Real.log C)).div_atTop
        tendsto_natCast_atTop_atTop).add (hlog.const_mul 2))
    filter_upwards [lower_bound (hz j) hx hc hj',hlim.eventually (lt_mem_nhds hj)] with n hn hn'
    exact hn'.trans_le hn
  · intro a h
    have hlim : Tendsto (fun n : ℕ => Real.log (1+A)/n+Real.log H) atTop (𝓝 (Real.log H)) := by
      simpa using ((tendsto_const_nhds (x:=Real.log (1+A))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ))).add_const (Real.log H)
    filter_upwards [upper_bound hx ha hh hu,hlim.eventually (gt_mem_nhds h)] with n hn hn'
    exact hn.trans_lt hn'
#print axioms sandwich
end FixedMix
namespace FixedMix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 750000
def wt (j : ℕ) := (1/2:ℝ)^j
def S (s : Finset ℕ) (Z : ℕ → E) := if hs : s.Nonempty then s.sup' hs (fun j => ‖Z j‖) else 0
def V (s : Finset ℕ) (Z : ℕ → E) := Real.sqrt (∑ j ∈ s, wt j ^2 * ‖Z j‖^2)
def R (s : Finset ℕ) (Z : ℕ → E) (u : ℕ → ℝ) := ‖mix s (fun j => wt j • Z j) u‖

theorem wt_bound (s : Finset ℕ) : ∑ j ∈ s, wt j ≤ 2 := by
  have h : Summable wt := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h.sum_le_tsum s (fun i _ => by unfold wt;positivity)).trans ?_
  unfold wt
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

omit [NormedSpace ℝ E] in
theorem S_le (s : Finset ℕ) (Z : ℕ → E) {D : ℝ} (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D) :
    S s Z ≤ D := by
  unfold S
  split
  · exact Finset.sup'_le _ _ h
  exact hd

omit [NormedSpace ℝ E] in
theorem le_S (s : Finset ℕ) (Z : ℕ → E) (j : ℕ) (hj : j ∈ s) : ‖Z j‖ ≤ S s Z := by
  rw [S,dite_eq_left (show s.Nonempty from ⟨j,hj⟩)]
  exact Finset.le_sup' (fun i => ‖Z i‖) hj

omit [NormedSpace ℝ E] in
theorem S_nn (s : Finset ℕ) (Z : ℕ → E) : 0 ≤ S s Z := by
  rcases s.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [S,h]
  exact (norm_nonneg _).trans (le_S s Z j hj)

omit [NormedSpace ℝ E] in
theorem le_V (s : Finset ℕ) (Z : ℕ → E) (j : ℕ) (hj : j ∈ s) : wt j * ‖Z j‖ ≤ V s Z := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  exact Finset.single_le_sum (f := fun i => wt i ^2 * ‖Z i‖^2) (fun i _ => by positivity) hj

omit [NormedSpace ℝ E] in
theorem V_le (s : Finset ℕ) (Z : ℕ → E) {D : ℝ} (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D) :
    V s Z ≤ 2*D := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ j ∈ s, wt j * D^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hw : wt i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hw' : 0 ≤ wt i := by unfold wt;positivity
      exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (norm_nonneg _) (h i hi) _)
        (sq_nonneg _) hw'
    _ ≤ (2:ℝ)*D^2 := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (wt_bound _) (sq_nonneg _)
    _ ≤ _ := by nlinarith [sq_nonneg D]

theorem R_le (s : Finset ℕ) (Z : ℕ → E) {D : ℝ} (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D)
    {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Icc (1:ℝ) 2) : R s Z u ≤ 4*D := by
  unfold R mix
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ s, wt j * (2*D) := by
      apply Finset.sum_le_sum
      intro i hi
      have hw : 0 ≤ wt i := by unfold wt;positivity
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw,
        abs_of_nonneg (le_trans zero_le_one (hu i).1),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hu i).2 (h i hi) (norm_nonneg _) (by norm_num)) hw
    _ ≤ 2*(2*D) := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (wt_bound _) (by positivity)
    _ = _ := by ring
#print axioms R_le
#print axioms V_le

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Finite and countable families. Unused indices may be padded by
identically zero signals. There is no nesting assumption on F. -/
theorem family (F : ℕ → Finset ℕ) (Z : ℕ → ℕ → E) (L : ℕ → ℝ) (H A : ℝ)
    (hF : ∀ j, (∀ᶠ n in atTop, j ∈ F n) ∨ ∀ n, Z n j = 0)
    (hs : IsLUB (Set.range L) (Real.log H)) (ha : 0 ≤ A) (hh : 1 ≤ H)
    (hr : ∀ j, Tendsto (rate (fun n => ‖Z n j‖)) atTop (𝓝 (L j)))
    (hu : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ A*H^n) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc (1:ℝ) 2) ∧
    Tendsto (rate (fun n => S (F n) (Z n))) atTop (𝓝 (Real.log H)) ∧
    Tendsto (rate (fun n => V (F n) (Z n))) atTop (𝓝 (Real.log H)) ∧
    Tendsto (rate (fun n => R (F n) (Z n) u)) atTop (𝓝 (Real.log H)) := by
  have hp : 0 < H := by linarith
  obtain ⟨u,hui,hlo⟩ := exists_common F (fun n j => wt j • Z n j)
  have hz : ∀ j n, 0 ≤ ‖Z n j‖ := fun _ _ => norm_nonneg _
  refine ⟨u,hui,?_,?_,?_⟩
  · apply sandwich (Z:=fun j n => ‖Z n j‖) hs ha hh hz hr (fun n => S_nn _ _)
    · filter_upwards [hu] with n hn
      exact S_le _ _ (by positivity) hn
    intro j
    refine ⟨1,le_rfl,?_⟩
    rcases hF j with hf|hzj
    case inr =>
      exact Eventually.of_forall fun n => by rw [hzj n,norm_zero]; exact mul_nonneg (by positivity) (S_nn _ _)
    filter_upwards [hf,eventually_ge_atTop 1] with n hn hn'
    rw [one_mul]
    exact (le_S _ _ _ hn).trans (le_mul_of_one_le_left (S_nn _ _)
      (one_le_pow₀ (by exact_mod_cast hn' : (1:ℝ) ≤ n)))
  · apply sandwich (Z:=fun j n => ‖Z n j‖) hs (show 0 ≤ 2*A by positivity) hh hz hr
      (fun n => Real.sqrt_nonneg _)
    · filter_upwards [hu] with n hn
      rw [mul_assoc]
      exact V_le _ _ (by positivity) hn
    intro j
    have hw : 0 < wt j := by unfold wt;positivity
    refine ⟨(wt j)⁻¹,(one_le_inv₀ hw).mpr (pow_le_one₀ (by norm_num) (by norm_num)),?_⟩
    rcases hF j with hf|hzj
    case inr =>
      exact Eventually.of_forall fun n => by rw [hzj n,norm_zero]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    filter_upwards [hf,eventually_ge_atTop 1] with n hn hn'
    rw [mul_assoc,←div_eq_inv_mul,le_div_iff₀ hw,mul_comm ‖Z n j‖]
    exact (le_V _ _ _ hn).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (one_le_pow₀ (by exact_mod_cast hn' : (1:ℝ) ≤ n)))
  · apply sandwich (Z:=fun j n => ‖Z n j‖) hs (show 0 ≤ 4*A by positivity) hh hz hr
      (fun n => norm_nonneg _)
    · filter_upwards [hu] with n hn
      rw [mul_assoc]
      exact R_le _ _ (by positivity) hn hui
    intro j
    have hw : 0 < wt j := by unfold wt;positivity
    refine ⟨(wt j)⁻¹,(one_le_inv₀ hw).mpr (pow_le_one₀ (by norm_num) (by norm_num)),?_⟩
    rcases hF j with hf|hzj
    case inr =>
      exact Eventually.of_forall fun n => by rw [hzj n,norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
    filter_upwards [hf,hlo,eventually_gt_atTop 0] with n hn hn' hn0
    have h := hn' j hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw,one_div,←div_eq_inv_mul,
      div_le_iff₀ (by positivity)] at h
    rw [mul_assoc,←div_eq_inv_mul,le_div_iff₀ hw,mul_comm ‖Z n j‖,mul_comm ((n:ℝ)^2)]
    exact h
#print axioms family
end FixedMix


namespace FixedMix
open Real
theorem family_sup (b H : ℕ → ℝ) (f : ℝ → ℝ) (B : ℝ) (hB : IsLUB (Set.range b) B)
    (hm : ∀ j, H j = f (b j)) (hmon : ∀ j, H j ≤ f B) (hp : ∀ j, 0 < H j)
    (hc : ContinuousAt f B) : IsLUB (Set.range (fun j => Real.log (H j))) (Real.log (f B)) := by
  constructor
  · rintro _ ⟨j,rfl⟩
    exact Real.log_le_log (hp j) (hmon j)
  intro y hy
  by_contra! h
  have ht : Tendsto (fun t => Real.log (f t)) (𝓝 B) (𝓝 (Real.log (f B))) :=
    hc.tendsto.log ((hp 0).trans_le (hmon 0)).ne'
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := ((hB.frequently_nhds_mem (Set.range_nonempty b)).and_eventually
      (ht.eventually (lt_mem_nhds h))).exists
  exact hj.not_ge (by rw [←hm]; exact hy (Set.mem_range_self j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem line (s : Finset ℕ) (Z : ℕ → E) (u : ℕ → ℝ) (hu : ∀ j, u j ∈ Icc (1:ℝ) 2)
    (D N : ℝ) (hd : 0 ≤ D) (h : ∀ j ∈ s, ‖Z j‖ ≤ D / N^(1/4:ℝ)) (hn : 0 < N) :
    S s Z ≤ D / N^(1/4:ℝ) ∧ V s Z ≤ 2*D / N^(1/4:ℝ) ∧ R s Z u ≤ 4*D / N^(1/4:ℝ) := by
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨S_le s Z (by positivity) h,V_le s Z (by positivity) h,R_le s Z (by positivity) h hu⟩
#print axioms family_sup
#print axioms line
end FixedMix
namespace FixedMix
open Real
theorem criterion (E : ℕ → ℝ) (H b C : ℝ) (hc : 0 < C)
    (hoff : b ≠ 0 → 1 < H)
    (growth : Tendsto (rate (fun n => Real.sqrt (E n))) atTop (𝓝 (Real.log H)))
    (mult : b = 0 → ∃ M : ℝ, Tendsto (fun n : ℕ => Real.sqrt n * E n) atTop (𝓝 M)) :
    b = 0 ↔ ∃ᶠ n : ℕ in atTop, E n ≤ C := by
  constructor
  · intro h
    obtain ⟨M,hM⟩ := mult h
    have ht := hM.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    apply Eventually.frequently
    filter_upwards [ht.eventually (gt_mem_nhds hc),eventually_gt_atTop (0:ℕ)] with n hn hp
    change Real.sqrt n * E n / Real.sqrt n < C at hn
    rw [mul_div_cancel_left₀ _ (by positivity)] at hn
    exact hn.le
  intro hf
  by_contra h
  have hp := Real.log_pos (hoff h)
  have hu : Tendsto (fun n : ℕ => Real.log (1+Real.sqrt C)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := growth.eventually (lt_mem_nhds (show Real.log H / 2 < Real.log H by linarith))
  have hb := hu.eventually (gt_mem_nhds (show 0 < Real.log H / 2 by positivity))
  obtain ⟨n,hn,h₁,h₂⟩ := (hf.and_eventually (ha.and hb)).exists
  exact (h₂.trans h₁).not_ge (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_right (Real.sqrt_le_sqrt hn) _)) (by positivity))
#print axioms criterion
end FixedMix
namespace FixedMix
open Real
abbrev cauchy := (volume : Measure ℝ).withDensity
  (fun t : ℝ => ENNReal.ofReal ((Real.pi*(1+t^2))⁻¹))
abbrev Signal := Lp ℂ 2 cauchy

set_option maxHeartbeats 1200000 in
theorem cauchy_family (F : ℕ → Finset ℕ) (Z : ℕ → ℕ → Signal)
    (b : ℕ → ℝ) (H : ℝ → ℝ) (B D : ℝ)
    (hF : ∀ j, (∀ᶠ n in atTop, j ∈ F n) ∨ ∀ n, Z n j = 0)
    (hs : IsLUB (Set.range b) B) (hd : 0 ≤ D) (hh : 1 ≤ H B)
    (hc : ContinuousAt H B) (hp : ∀ j, 0 < H (b j)) (hm : ∀ j, H (b j) ≤ H B)
    (hr : ∀ j, Tendsto (rate (fun n => ‖Z n j‖)) atTop (𝓝 (Real.log (H (b j)))))
    (hu : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ D / (n:ℝ)^(1/4:ℝ) * H (b j)^n) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc (1:ℝ) 2) ∧
    Tendsto (rate (fun n => S (F n) (Z n))) atTop (𝓝 (Real.log (H B))) ∧
    Tendsto (rate (fun n => V (F n) (Z n))) atTop (𝓝 (Real.log (H B))) ∧
    Tendsto (rate (fun n => R (F n) (Z n) u)) atTop (𝓝 (Real.log (H B))) ∧
    (H B = 1 → ∀ᶠ n in atTop,
      S (F n) (Z n) ≤ D / (n:ℝ)^(1/4:ℝ) ∧
      V (F n) (Z n) ≤ 2*D / (n:ℝ)^(1/4:ℝ) ∧
      R (F n) (Z n) u ≤ 4*D / (n:ℝ)^(1/4:ℝ)) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by finiteness⟩
  have : SFinite cauchy := by unfold cauchy; infer_instance
  have : SecondCountableTopology Signal := Lp.SecondCountableTopology
  let _ : MeasurableSpace Signal := borel Signal
  have : BorelSpace Signal := ⟨rfl⟩
  have ha : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ D*H B^n := by
    filter_upwards [hu,eventually_ge_atTop 1] with n hn hn'
    intro j hj
    have h1 : 1 ≤ (n:ℝ)^(1/4:ℝ) := Real.one_le_rpow (by exact_mod_cast hn') (by norm_num)
    exact (hn j hj).trans (mul_le_mul (div_le_self hd h1)
      (pow_le_pow_left₀ (hp j).le (hm j) n) (pow_nonneg (hp j).le n) hd)
  have hL := family_sup b (fun j => H (b j)) H B hs (fun _ => rfl) hm hp hc
  obtain ⟨u,hui,hS,hV,hR⟩ := family F Z _ (H B) D hF hL hd hh hr ha
  refine ⟨u,hui,hS,hV,hR,?_⟩
  intro he
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hn'
  refine line _ _ _ hui D n hd ?_ (by positivity)
  intro j hj
  exact (hn j hj).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (hp j).le ((hm j).trans_eq he)))
#print axioms cauchy_family
end FixedMix

namespace FixedMix
open Real
def boxH (x : ℝ) := ∫ y in Ioc (1/2:ℝ) (3/2), Real.exp (x*y)

theorem continuous_boxH : Continuous boxH := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun x y : ℝ => Real.exp (x*y)) (by unfold Function.uncurry;fun_prop)
    (1/2) (3/2)
  simpa only [boxH,intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 3/2)] using! h

theorem mono_boxH : Monotone boxH := by
  have hi (x : ℝ) : IntegrableOn (fun y : ℝ => Real.exp (x*y)) (Ioc (1/2:ℝ) (3/2)) :=
    (show Continuous (fun y => Real.exp (x*y)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  intro x x' h
  apply setIntegral_mono_on (hi x) (hi x') measurableSet_Ioc
  intro y hy
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by linarith [hy.1]))

theorem boxH_zero : boxH 0 = 1 := by
  simp [boxH,Real.volume_real_Ioc];norm_num

set_option maxHeartbeats 1200000 in
theorem box_family (F : ℕ → Finset ℕ) (Z : ℕ → ℕ → Signal) (b : ℕ → ℝ) (B D : ℝ)
    (hF : ∀ j, (∀ᶠ n in atTop, j ∈ F n) ∨ ∀ n, Z n j = 0)
    (hs : IsLUB (Set.range b) B) (hd : 0 ≤ D) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ j, Tendsto (rate (fun n => ‖Z n j‖)) atTop (𝓝 (Real.log (boxH (b j)))))
    (hu : ∀ᶠ n in atTop, ∀ j ∈ F n, ‖Z n j‖ ≤ D / (n:ℝ)^(1/4:ℝ) * boxH (b j)^n) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc (1:ℝ) 2) ∧
    Tendsto (rate (fun n => S (F n) (Z n))) atTop (𝓝 (Real.log (boxH B))) ∧
    Tendsto (rate (fun n => V (F n) (Z n))) atTop (𝓝 (Real.log (boxH B))) ∧
    Tendsto (rate (fun n => R (F n) (Z n) u)) atTop (𝓝 (Real.log (boxH B))) ∧
    (B = 0 → ∀ᶠ n in atTop,
      S (F n) (Z n) ≤ D / (n:ℝ)^(1/4:ℝ) ∧
      V (F n) (Z n) ≤ 2*D / (n:ℝ)^(1/4:ℝ) ∧
      R (F n) (Z n) u ≤ 4*D / (n:ℝ)^(1/4:ℝ)) := by
  have h1 (x : ℝ) (hx : 0 ≤ x) : 1 ≤ boxH x := boxH_zero.symm.trans_le (mono_boxH hx)
  have hB : ∀ j, b j ≤ B := fun j => hs.1 (Set.mem_range_self j)
  obtain ⟨u,hu',hS,hV,hR,hline⟩ := cauchy_family F Z b boxH B D hF hs hd
    (h1 B ((hb 0).trans (hB 0))) continuous_boxH.continuousAt
    (fun j => zero_lt_one.trans_le (h1 _ (hb j))) (fun j => mono_boxH (hB j)) hr hu
  exact ⟨u,hu',hS,hV,hR,fun e => hline (e.symm ▸ boxH_zero)⟩
#print axioms box_family
end FixedMix

namespace FixedMix
open Real
/-- Normalization used when the preceding estimate has already divided
the transform by H^N. The penultimate window has N-1 factors. -/
theorem from_square {X H C : ℝ} {N : ℕ} (hn : 3 ≤ N) (hh : 0 < H)
    (hc : 0 ≤ C) (hx : (X/H^N)^2 ≤ C / Real.sqrt ((N:ℝ)-1)) :
    X ≤ Real.sqrt (2*C) / (N:ℝ)^(1/4:ℝ) * H^N := by
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have hp' : 0 < (N:ℝ)-1 := by linarith
  have hs : Real.sqrt N ≤ 2*Real.sqrt ((N:ℝ)-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hp'.le]
    linarith
  rw [← div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  refine hx.trans ?_
  rw [div_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hp.le,
    show (1/4:ℝ)*(↑(2:ℕ):ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs hc]
#print axioms from_square
end FixedMix

end
end

noncomputable section
namespace OrbFamily
open Real MeasureTheory Filter Set OrbPrefix OrbTilt OrbSmooth FixedMix
open scoped Topology
set_option maxHeartbeats 950000

def windowed (a : ℝ → ℂ) (n : ℕ) (y : ℝ) := (↑(g 0 (n+2) y):ℂ)*a y
def cap (C : ℝ) := Real.sqrt 96 * (2*Real.exp 2^2*((2*Real.exp 1+1)*(2*C)))
def scale (C : ℝ) := Real.sqrt (2*cap C)

theorem cauchy_norm (F : ℝ → ℂ) (s : Signal) (he : s =ᵐ[cauchy] F) :
    ‖s‖^2 = ∫ t, ‖F t‖^2 * weight t := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have h : (∫ t, ‖s t‖^2 ∂cauchy) = ∫ t, ‖F t‖^2 ∂cauchy := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht]
  rw [h]
  unfold cauchy
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (ENNReal.ofReal ((Real.pi*(1+t^2))⁻¹)).toReal • ‖F t‖^2 = _
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm,weight]

theorem divide_read (μ : Measure ℝ) (a : ℝ → ℂ) (b : ℝ) (n : ℕ) (t : ℝ) :
    OrbPrefix.read μ (normed a b n) id mode t =
      OrbPrefix.read μ (windowed a n) id mode t / ↑(h b^(n+3)) := by
  unfold OrbPrefix.read
  rw [←integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only [normed,windowed]
  push_cast
  ring

theorem uniform_norm (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ)
    (ha : Measurable a) (hi : ∀ t, IntegrableOn a (Iic t) μ) (hz : ∀ x, x < 0 → a x = 0)
    (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (n : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hl : UnitLocal (Y μ a b) C)
    (s : Signal) (he : s =ᵐ[cauchy] OrbPrefix.read μ (windowed a n) id mode) :
    ‖s‖ ≤ scale C / (↑(n+3:ℕ):ℝ)^(1/4:ℝ) * boxH b^(n+3) := by
  have hp : 0 < h b := zero_lt_one.trans_le (h_one b hb)
  have hw := smoothing_unit μ a ha hi hz b hb hu n C hc hl
  have he' : boxH b = h b := rfl
  rw [he']
  apply from_square (N:=n+3) (C:=cap C) (by omega) hp (by unfold cap;positivity)
  rw [div_pow,cauchy_norm _ _ he,← integral_div]
  simp_rw [divide_read,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pow_pos hp (n+3)),div_pow,div_mul_eq_mul_div] at hw
  refine hw.trans_eq ?_
  unfold fmax cap
  rw [show (↑(n+3:ℕ):ℝ)-1=↑(n+2:ℕ) by push_cast;ring]
  ring
#print axioms uniform_norm

/-- One coefficient sequence for all stages of the normalized windowed
family. The density a j includes the factor 1/M_j. Empty slots in a
finite family may be padded by zero signals at displacement zero. -/
theorem simultaneous (F : ℕ → Finset ℕ) (Z : ℕ → ℕ → Signal)
    (μ : ℕ → Measure ℝ) [∀ j, SFinite (μ j)] (a : ℕ → ℝ → ℂ)
    (b : ℕ → ℝ) (B C : ℝ)
    (hF : ∀ j, (∀ᶠ n in atTop, j ∈ F n) ∨ ∀ n, Z n j = 0)
    (hs : IsLUB (Set.range b) B) (hc : 0 ≤ C) (hb : ∀ j, 0 ≤ b j) (hu : ∀ j, b j ≤ 1/2)
    (ha : ∀ j, Measurable (a j)) (hi : ∀ j t, IntegrableOn (a j) (Iic t) (μ j))
    (hz : ∀ j x, x < 0 → a j x = 0)
    (he : ∀ n j, Z (n+3) j =ᵐ[cauchy] OrbPrefix.read (μ j) (windowed (a j) n) id mode)
    (hl : ∀ j, UnitLocal (Y (μ j) (a j) (b j)) C)
    (hr : ∀ j, Tendsto (rate (fun n => ‖Z n j‖)) atTop (𝓝 (Real.log (boxH (b j))))) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc (1:ℝ) 2) ∧
    Tendsto (rate (fun n => S (F n) (Z n))) atTop (𝓝 (Real.log (boxH B))) ∧
    Tendsto (rate (fun n => V (F n) (Z n))) atTop (𝓝 (Real.log (boxH B))) ∧
    Tendsto (rate (fun n => FixedMix.R (F n) (Z n) u)) atTop (𝓝 (Real.log (boxH B))) ∧
    (B = 0 → ∀ᶠ n in atTop,
      S (F n) (Z n) ≤ scale C / (n:ℝ)^(1/4:ℝ) ∧
      V (F n) (Z n) ≤ 2*scale C / (n:ℝ)^(1/4:ℝ) ∧
      FixedMix.R (F n) (Z n) u ≤ 4*scale C / (n:ℝ)^(1/4:ℝ)) := by
  refine box_family F Z b B (scale C) hF hs (Real.sqrt_nonneg _) hb hr ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  intro j _
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  exact uniform_norm _ _ (ha j) (hi j) (hz j) _ (hb j) (hu j) k C hc (hl j) _ (he k j)
#print axioms simultaneous
end OrbFamily
