import TurnExact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# A fixed interval on the logarithmic core

I integrate a translate of the core indicator over the interval, then take its
derivative by writing the difference of two translates as an integrable density.
The estimates depend on the length of the core, independently of its components.
-/

noncomputable section
namespace PrimeOrb.Overlap25
open Real MeasureTheory Filter Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnRaw PrimeOrb.TurnRays
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable (B : Band) (l r : ℝ)

def g := (logs B).indicator (fun _ => (1:ℝ))

def phi (y : ℝ) := ∫ x in Set.Ioc l r, g B (y+x)

def edge (y : ℝ) := g B (y+r) - g B (y+l)

lemma g_int : Integrable (g B) :=
  (integrable_indicator_iff (logs_measurable B)).2 (integrableOn_const (finite_logs B))

lemma shift_int (a : ℝ) : Integrable (fun y => g B (y+a)) :=
  (measurePreserving_add_right volume a).integrable_comp_of_integrable (g_int B)

lemma g_mass : (∫ v, g B v) = B.logLength := by
  unfold g
  rw [integral_indicator (logs_measurable B),setIntegral_const,real_logs,smul_eq_mul,mul_one]

lemma g_nonneg (v : ℝ) : 0 ≤ g B v := Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma prod_int : Integrable (Function.uncurry (fun y x => g B (y+x)))
    (volume.prod (volume.restrict (Set.Ioc l r))) := by
  have gm : Measurable (g B) := measurable_const.indicator (logs_measurable B)
  refine (integrable_prod_iff' (gm.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable).2
    ⟨ae_of_all _ fun x => shift_int B x, ?_⟩
  change IntegrableOn (fun x => ∫ y, ‖g B (y+x)‖) (Set.Ioc l r)
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (g_nonneg B _),integral_add_right_eq_self]
  exact integrableOn_const (by simp)

lemma phi_int : Integrable (phi B l r) := (prod_int B l r).integral_prod_left

variable {l r}

theorem mass (lr : l ≤ r) : (∫ y, phi B l r y) = (r-l)*B.logLength := by
  unfold phi
  rw [integral_integral_swap (prod_int B l r)]
  simp_rw [integral_add_right_eq_self, g_mass]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le lr]

theorem overlap (l r y : ℝ) :
    phi B l r y = volume.real (Set.Ioc l r ∩ translate (logs B) y) := by
  have h : (fun x => g B (y+x)) =
      (translate (logs B) y).indicator (fun _ => (1:ℝ)) := by
    funext x
    rw [add_comm y]
    rfl
  rw [phi,h,setIntegral_indicator (meas (logs_measurable B) y),setIntegral_const,smul_eq_mul,mul_one]

lemma nonneg (l r y : ℝ) : 0 ≤ phi B l r y :=
  integral_nonneg (fun _ => g_nonneg B _)

lemma upper (lr : l ≤ r) (y : ℝ) : phi B l r y ≤ r-l := by
  rw [overlap,← Real.volume_real_Ioc_of_le lr]
  exact measureReal_mono Set.inter_subset_left (by simp)

lemma interval (lr : l ≤ r) (y : ℝ) : phi B l r y = ∫ v in y+l..y+r, g B v := by
  rw [phi,← intervalIntegral.integral_of_le lr,intervalIntegral.integral_comp_add_left]

lemma edge_int (l r : ℝ) : Integrable (edge B l r) := (shift_int B r).sub (shift_int B l)

lemma primitive (lr : l ≤ r) (a : ℝ) :
    phi B l r = fun y => phi B l r a + ∫ t in a..y, edge B l r t := by
  funext y
  have H (u v : ℝ) := (g_int B).intervalIntegrable (a := u) (b := v)
  rw [interval B lr,interval B lr]
  unfold edge
  rw [
    intervalIntegral.integral_sub ((shift_int B r).intervalIntegrable)
      ((shift_int B l).intervalIntegrable),intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_right]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (H (a+l) (a+r)) (H (a+r) (y+r)),
    intervalIntegral.integral_add_adjacent_intervals (H (a+l) (y+l)) (H (y+l) (y+r))]

theorem ac (lr : l ≤ r) (a b : ℝ) : AbsolutelyContinuousOnInterval (phi B l r) a b := by
  have h : AbsolutelyContinuousOnInterval (fun _ => phi B l r a) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  rw [primitive B lr a]
  exact h.add ((edge_int B l r).intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (by simp))

theorem deriv_ae (lr : l ≤ r) : deriv (phi B l r) =ᵐ[volume] edge B l r := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (edge_int B l r).locallyIntegrable] with y hy
  rw [primitive B lr 0]
  exact ((hy 0).const_add (phi B l r 0)).deriv

def kernel (B : Band) (l r y : ℝ) := deriv (phi B l r) y - phi B l r y

lemma deriv_int (lr : l ≤ r) : Integrable (deriv (phi B l r)) :=
  (edge_int B l r).congr (deriv_ae B lr).symm

lemma kernel_int (lr : l ≤ r) : Integrable (kernel B l r) :=
  (deriv_int B lr).sub (phi_int B l r)

lemma kernel_mass (lr : l ≤ r) : (∫ y, kernel B l r y) = -((r-l)*B.logLength) := by
  unfold kernel
  rw [integral_sub (deriv_int B lr) (phi_int B l r),integral_congr_ae (deriv_ae B lr)]
  unfold edge
  rw [integral_sub (shift_int B r) (shift_int B l), integral_add_right_eq_self,
    integral_add_right_eq_self,mass B lr,sub_self,zero_sub]

theorem variation (lr : l ≤ r) :
    (∫ y, |deriv (phi B l r) y - phi B l r y|) ≤ (2+(r-l))*B.logLength := by
  have h : (∫ y, |kernel B l r y|) ≤ ∫ y, g B (y+r) + g B (y+l) + phi B l r y := by
    apply integral_mono_ae (kernel_int B lr).abs
      (((shift_int B r).add (shift_int B l)).add (phi_int B l r))
    filter_upwards [deriv_ae B lr] with y hy
    change |deriv (phi B l r) y - phi B l r y| ≤ g B (y+r) + g B (y+l) + phi B l r y
    rw [hy,edge,abs_le]
    constructor <;> linarith only [g_nonneg B (y+r),g_nonneg B (y+l),nonneg B l r y]
  have j : Integrable (fun y => g B (y+r) + g B (y+l)) := (shift_int B r).add (shift_int B l)
  rw [integral_add j (phi_int B l r),
    integral_add (shift_int B r) (shift_int B l),integral_add_right_eq_self,
    integral_add_right_eq_self,g_mass,mass B lr] at h
  exact h.trans_eq (by ring)

#print axioms overlap
#print axioms mass
#print axioms ac
#print axioms deriv_ae
#print axioms kernel_mass
#print axioms variation

open OrbArithmetic.Sharp
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def limit (s : Scale q P) (l : ℝ) := log s.b - (l - log s.X)

lemma window (l r : ℝ) (p : Nat.Primes) :
    (∫ v in logs s.core,
      (translate (Set.Ioc (l-log s.X) (r-log s.X)) (-loc p)).indicator
      (fun _ => turn p) v) = turn p * phi s.core l r (log (p.val/s.X)) := by
  have a : translate (Set.Ioc (l-log s.X) (r-log s.X)) (-loc p) =
      translate (Set.Ioc l r) (-log (p.val/s.X)) := by
    ext v
    simp only [OrbArithmetic.Peak.translate,Set.mem_preimage,Set.mem_Ioc,loc,log_div (ppos p).ne' s.X_pos.ne']
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]
  rw [a,swap_one _ _ (logs_measurable _) measurableSet_Ioc,neg_neg,
    setIntegral_indicator (meas (logs_measurable s.core) _),setIntegral_const,smul_eq_mul,
    overlap,mul_comm]

/-- The prime overlap identity, with no assumption that the interval lies in the
dilation set. The upper cutoff includes all the possibly nonzero summands. -/
theorem prime_mass (l r : ℝ) :
    discrepancy s l r =
      ∑ p ∈ upTo (limit s l), turn p * phi s.core l r (log (p.val/s.X)) -
      (r-l)*s.core.logLength := by
  let U := upTo (limit s l)
  let I := Set.Ioc (l-log s.X) (r-log s.X)
  let F := readMass U turn (fun p => -loc p) I
  have hi : IntegrableOn F (logs s.core) :=
    read_int _ _ _ (finite_logs s.core) measurableSet_Ioc
  have a : Set.EqOn F (Peak.slice turn (l-log s.X) (r-log s.X)) (logs s.core) :=
    fun _ hv => read_back (s.regL.core_subset.trans s.regL.subset) turn hv
  have h := hi.congr_fun a (logs_measurable _)
  rw [discrepancy,integral_sub h (integrableOn_const (finite_logs s.core)),setIntegral_const,
    smul_eq_mul,real_logs,mul_comm s.core.logLength,← setIntegral_congr_fun (logs_measurable _) a]
  unfold F readMass
  rw [integral_finsetSum U (fun p _ =>
    (integrableOn_const (finite_logs s.core)).indicator (meas measurableSet_Ioc _))]
  exact congrArg (fun x => x - (r-l)*s.core.logLength) (sum_congr rfl fun p _ => window s l r p)

def left (s : Scale q P) (r : ℝ) := -log s.b-r
def right (s : Scale q P) (l : ℝ) := log s.b-l

lemma support (l r : ℝ) {y : ℝ} (hy : y ∉ Set.Icc (left s r) (right s l)) :
    phi s.core l r y = 0 := by
  rw [overlap]
  have e : Set.Ioc l r ∩ translate (logs s.core) y = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    have b := core_subset s (show z+y ∈ logs s.core from hz.2)
    exact hy ⟨by unfold left; linarith only [hz.1.2,b.1],
      by unfold right; linarith only [hz.1.1,b.2]⟩
  rw [e,measureReal_empty]

lemma edge_support (l r : ℝ) (lr : l ≤ r) {y : ℝ}
    (hy : y ∉ Set.Icc (left s r) (right s l)) :
    edge s.core l r y = 0 := by
  have a (z : ℝ) (hz : z ∈ Set.Icc l r) : y+z ∉ logs s.core := by
    intro hv
    have b := core_subset s hv
    exact hy ⟨by unfold left; linarith only [hz.2,b.1],
      by unfold right; linarith only [hz.1,b.2]⟩
  unfold edge g
  rw [Set.indicator_of_notMem (a r ⟨lr,le_rfl⟩),
    Set.indicator_of_notMem (a l ⟨le_rfl,lr⟩),sub_zero]

#print axioms prime_mass
#print axioms support
#print axioms edge_support

/-- Fix the upper limit strictly beyond the support to avoid endpoint cases. -/
def cap (s : Scale q P) (l : ℝ) := right s l + 1
def endN (s : Scale q P) (l : ℝ) := ⌊s.X * exp (cap s l)⌋₊

def tailTest (s : Scale q P) (l r t : ℝ) :=
  (Set.Icc t (cap s l)).indicator (fun y => exp (-y) * kernel s.core l r y)

lemma test_int (lr : l ≤ r) (t : ℝ) : Integrable (tailTest s l r t) := by
  exact (integrable_indicator_iff measurableSet_Icc).2
    (IntegrableOn.continuousOn_mul (continuous_exp.comp continuous_neg).continuousOn
      (kernel_int s.core lr).integrableOn isCompact_Icc)

theorem test_mass (lr : l ≤ r) (t : ℝ) :
    (∫ y, tailTest s l r t y) = -(exp (-t)*phi s.core l r t) := by
  unfold tailTest
  rw [integral_indicator measurableSet_Icc]
  have high : right s l < cap s l := lt_add_of_pos_right _ zero_lt_one
  by_cases ht : t ≤ cap s l
  · have ha : AbsolutelyContinuousOnInterval (fun y => exp (-y)) t (cap s l) := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      fun_prop
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
    have e : (fun y => exp (-y)*kernel s.core l r y) =
        (fun y => deriv (fun z => exp (-z)) y * phi s.core l r y +
          exp (-y)*deriv (phi s.core l r) y) := by
      funext y
      have dy : HasDerivAt (fun z : ℝ => exp (-z)) (exp (-y)* -1) y :=
        (hasDerivAt_id' y).neg.exp
      rw [dy.deriv,kernel]
      ring
    rw [e,ha.integral_deriv_mul_eq_sub (ac s.core lr t (cap s l)),
      support s l r (fun h => high.not_ge h.2),mul_zero,zero_sub]
  · have tt : cap s l < t := lt_of_not_ge ht
    rw [Set.Icc_eq_empty_of_lt tt,setIntegral_empty,
      support s l r (fun h => (high.trans tt).not_ge h.2),mul_zero,neg_zero]

def remainder (d : ℕ → ℝ) (x : ℝ) := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, d n) - x

def pair (s : Scale q P) (l r : ℝ) (d : ℕ → ℝ) (y : ℝ) :=
  remainder d (s.X*exp y) / (s.X*exp y) * kernel s.core l r y

def summand (s : Scale q P) (l r : ℝ) (d : ℕ → ℝ) (n : ℕ) (y : ℝ) :=
  (d n/s.X) * tailTest s l r (log (n/s.X)) y

lemma expand_ae (lr : l ≤ r) (d : ℕ → ℝ) :
    pair s l r d =ᵐ[volume] fun y =>
      (∑ n ∈ Finset.Icc 1 (endN s l), summand s l r d n y) - kernel s.core l r y := by
  filter_upwards [deriv_ae s.core lr] with y hy
  change pair s l r d y = (∑ n ∈ Finset.Icc 1 (endN s l), summand s l r d n y) - kernel s.core l r y
  have xp := s.X_pos
  have yp := exp_pos y
  by_cases h : y ≤ cap s l
  · have he : (Finset.Icc 1 (endN s l)).filter (fun n : ℕ => log (n/s.X) ≤ y) =
        Finset.Icc 1 ⌊s.X * exp y⌋₊ := by
      ext n
      by_cases hn : 1 ≤ n
      · have np : 0 < (n:ℝ) := by exact_mod_cast hn
        have le : ⌊s.X*exp y⌋₊ ≤ endN s l :=
          Nat.floor_mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) xp.le)
        rw [mem_filter,mem_Icc,mem_Icc,log_le_iff_le_exp (div_pos np xp),
          div_le_iff₀ xp,mul_comm (exp y),← Nat.le_floor_iff (by positivity)]
        exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,a.2.trans le⟩,a.2⟩⟩
      · simp [hn]
    have term (n : ℕ) : summand s l r d n y =
        if log (n/s.X) ≤ y then d n * (kernel s.core l r y / (s.X * exp y)) else 0 := by
      unfold summand tailTest
      by_cases j : log (n/s.X) ≤ y
      · rw [Set.indicator_of_mem (show y ∈ Set.Icc (log (n/s.X)) (cap s l) from ⟨j,h⟩),
          ite_eq_left j,exp_neg]
        field_simp
      · rw [Set.indicator_of_notMem (show y ∉ Set.Icc (log (n/s.X)) (cap s l) from fun a => j a.1),
          ite_eq_right j,mul_zero]
    simp_rw [term]
    rw [← Finset.sum_filter,he,← Finset.sum_mul,pair,remainder]
    field_simp
    <;> ring
  · have ne : y ∉ Set.Icc (left s r) (right s l) :=
      fun a => h (a.2.trans (le_add_of_nonneg_right zero_le_one))
    have hk : kernel s.core l r y = 0 := by
      rw [kernel,hy,edge_support s l r lr ne,support s l r ne,sub_zero]
    have e (n : ℕ) : summand s l r d n y = 0 := by
      unfold summand tailTest
      rw [Set.indicator_of_notMem (show y ∉ Set.Icc (log (n/s.X)) (cap s l) from fun a => h a.2),mul_zero]
    simp only [pair,hk,mul_zero,e,sum_const_zero,sub_zero]

lemma summand_int (lr : l ≤ r) (d : ℕ → ℝ) (n : ℕ) : Integrable (summand s l r d n) :=
  (test_int s lr _).const_mul _

theorem pair_int (lr : l ≤ r) (d : ℕ → ℝ) : Integrable (pair s l r d) :=
  ((integrable_finsetSum _ fun n _ => summand_int s lr d n).sub
    (kernel_int s.core lr)).congr (expand_ae s lr d).symm

def sumTest (s : Scale q P) (l r : ℝ) (d : ℕ → ℝ) :=
  ∑ n ∈ Finset.Icc 1 (endN s l), d n / n * phi s.core l r (log (n/s.X))

theorem partial_sum (lr : l ≤ r) (d : ℕ → ℝ) :
    -(∫ y, pair s l r d y) = sumTest s l r d - (r-l)*s.core.logLength := by
  have e : (∑ n ∈ Finset.Icc 1 (endN s l), ∫ y, summand s l r d n y) =
      -(sumTest s l r d) := by
    rw [sumTest,← Finset.sum_neg_distrib]
    refine sum_congr rfl ?_
    intro n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have xp := s.X_pos
    unfold summand
    rw [integral_const_mul,test_mass s lr,exp_neg,exp_log (div_pos np xp)]
    field_simp
  rw [integral_congr_ae (expand_ae s lr d),
    integral_sub (integrable_finsetSum _ fun n _ => summand_int s lr d n)
      (kernel_int s.core lr),kernel_mass s.core lr,
    integral_finsetSum _ (fun n _ => summand_int s lr d n),e]
  ring

#print axioms test_mass
#print axioms pair_int
#print axioms partial_sum

end PrimeOrb.Overlap25
end

