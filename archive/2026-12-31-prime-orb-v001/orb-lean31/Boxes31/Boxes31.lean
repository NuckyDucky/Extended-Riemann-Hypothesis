import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace PrimeOrb.Landau
def laplace (V : ℝ → ℝ) (z : ℂ) :=
  ∫ t in Ici (0:ℝ), (V t : ℂ) * Complex.exp (-(z * t))
end PrimeOrb.Landau
namespace PrimeOrb.Box26
open PrimeOrb.Landau
def E (w : Nat.Primes → ℝ) (c t : ℝ) :=
  (∑' p : Nat.Primes, if t ≤ Real.log (p.val:ℝ) ∧ Real.log (p.val:ℝ) < t+c then w p else 0) - c
def G (w : Nat.Primes → ℝ) (c Q t : ℝ) :=
  ∫ v in (0:ℝ)..Q, E w c (t+v)
def L (p : Nat.Primes) := Real.log (p.val:ℝ)
def mass (p : Nat.Primes) := Real.exp (-2*L p)
def step (w : Nat.Primes → ℝ) (p : Nat.Primes) (t : ℝ) :=
  if L p < t then w p else 0
def S (w : Nat.Primes → ℝ) (t : ℝ) := ∑' p, step w p t
def move (a : ℝ) (V : ℝ → ℝ) (t : ℝ) := V (t+a)
def prim (V : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, V u
structure Reg (d : ℝ) (V : ℝ → ℝ) : Prop where
  hd : 0 ≤ d
  meas : Measurable V
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖V t‖ ≤ K * Real.exp (d*|t|)
variable {d : ℝ} {V W : ℝ → ℝ} {w : Nat.Primes → ℝ} {c Q : ℝ}
lemma Reg.loc (h : Reg d V) : LocallyIntegrable V volume := by
  obtain ⟨K,hk,b⟩ := h.bound
  have hc : Continuous (fun t : ℝ => K*Real.exp (d*|t|)) := by fun_prop
  exact hc.locallyIntegrable.mono h.meas.aestronglyMeasurable
    (Eventually.of_forall fun t => (b t).trans (le_abs_self _))
lemma Reg.int (h : Reg d V) (a b : ℝ) : IntervalIntegrable V volume a b :=
  intervalIntegrable_iff.mpr ((h.loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
lemma Reg.growth (h : Reg d V) (hr : d ≤ 3) :
    V =O[atTop] (fun t => Real.exp (3*t)) := by
  obtain ⟨K,hk,b⟩ := h.bound
  refine isBigO_iff.mpr ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine (b t).trans ?_
  rw [abs_of_nonneg ht, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr ht)) hk
lemma Reg.sub (h : Reg d V) (g : Reg d W) : Reg d (V-W) := by
  obtain ⟨K,hk,b⟩ := h.bound
  obtain ⟨M,hm,f⟩ := g.bound
  refine ⟨h.hd,h.meas.sub g.meas,K+M,by positivity,fun t => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b t) (f t))
lemma Reg.shift (h : Reg d V) (a : ℝ) : Reg d (move a V) := by
  obtain ⟨K,hk,b⟩ := h.bound
  refine ⟨h.hd,h.meas.comp (measurable_id.add measurable_const),
    K*Real.exp (d*|a|),by positivity,fun t => ?_⟩
  refine (b (t+a)).trans ?_
  rw [mul_assoc,← Real.exp_add,add_comm (d*|a|),← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_add_le t a) h.hd)) hk
lemma Reg.primitive (h : Reg d V) : Reg (d+1) (prim V) := by
  obtain ⟨K,hk,b⟩ := h.bound
  refine ⟨add_nonneg h.hd zero_le_one,(intervalIntegral.continuous_primitive h.int 0).measurable,
    K,hk,fun t => ?_⟩
  have ht : ∀ u ∈ uIoc 0 t, ‖V u‖ ≤ K * Real.exp (d*|t|) := by
    intro u hu
    have hu' : |u| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)
    exact (b u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu' h.hd)) hk)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ht).trans ?_
  rw [sub_zero,add_mul,one_mul,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (show |t| ≤ Real.exp |t| by linarith [Real.add_one_le_exp |t|]) (by positivity)
lemma mass_sum : Summable mass := by
  refine (Nat.Primes.summable_rpow.mpr (by norm_num : (-2:ℝ)< -1)).congr fun p => ?_
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [Real.rpow_def_of_pos hp,mul_comm]
  rfl
def Weights (w : Nat.Primes → ℝ) :=
  ∀ p, 0 ≤ w p ∧ w p ≤ 6*Real.log (p.val:ℝ)/(p.val:ℝ)
lemma Weights.unit (hw : Weights w) (p : Nat.Primes) : ‖w p‖ ≤ 6 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hw p).1]
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  exact (hw p).2.trans ((div_le_iff₀ hp).mpr (by linarith [Real.log_le_self hp.le]))
lemma step_bound (hw : Weights w) (t : ℝ) (p : Nat.Primes) :
    ‖step w p t‖ ≤ mass p * (6*Real.exp (2*|t|)) := by
  unfold step mass
  split_ifs with h
  · refine (hw.unit p).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by linarith [le_abs_self t]))
  · rw [norm_zero]; positivity
lemma step_sum (hw : Weights w) (t : ℝ) : Summable fun p => step w p t :=
  (mass_sum.mul_right _).of_norm_bounded (step_bound hw t)
lemma step_meas (w : Nat.Primes → ℝ) (p : Nat.Primes) : Measurable (step w p) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const
lemma regS (hw : Weights w) : Reg 2 (S w) := by
  refine ⟨by norm_num,?_,(∑' p, mass p)*6,mul_nonneg (tsum_nonneg (fun p => (Real.exp_pos _).le)) (by norm_num),fun t => ?_⟩
  · exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset Nat.Primes))
      (f := fun s t => ∑ p ∈ s, step w p t)
      (fun s => Finset.measurable_sum _ (fun p _ => step_meas w p))
      (tendsto_pi_nhds.mpr fun t => (step_sum hw t).hasSum)
  · rw [mul_assoc,← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (step_sum hw t).norm).trans
      ((step_sum hw t).norm.tsum_le_tsum (step_bound hw t) (mass_sum.mul_right _))
lemma window (hw : Weights w) (hc : 0<c) :
    E w c = (move c (S w) - S w) - fun _ => c := by
  funext t
  simp only [E,Pi.sub_apply,move,S,← (step_sum hw (t+c)).tsum_sub (step_sum hw t)]
  congr 1
  apply tsum_congr
  intro p
  unfold step L
  split_ifs <;> grind
lemma regC (c : ℝ) : Reg 2 (fun _ => c) := by
  exact ⟨by norm_num,measurable_const,‖c‖,norm_nonneg _,fun t =>
    le_mul_of_one_le_right (norm_nonneg c) (Real.one_le_exp_iff.mpr (by positivity))⟩
lemma regE (hw : Weights w) (hc : 0<c) : Reg 2 (E w c) := by
  rw [window hw hc]
  exact (((regS hw).shift c).sub (regS hw)).sub (regC c)
lemma window_G (hw : Weights w) (hc : 0<c) (Q : ℝ) :
    G w c Q = move Q (prim (E w c)) - prim (E w c) := by
  funext t
  simp only [G,Pi.sub_apply,move,prim,intervalIntegral.integral_comp_add_left,add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((regE hw hc).int 0 t) ((regE hw hc).int t (t+Q)),add_sub_cancel_left]
lemma regG (hw : Weights w) (hc : 0<c) (Q : ℝ) : Reg 3 (G w c Q) := by
  rw [window_G hw hc]
  have h := (regE hw hc).primitive
  norm_num at h
  exact (h.shift Q).sub h

variable {z : ℂ}
def K (V : ℝ → ℝ) (z : ℂ) (t : ℝ) := (V t:ℂ)*Complex.exp (-(z*t))
lemma lap (V : ℝ → ℝ) (z : ℂ) : laplace V z = ∫ t in Ioi 0, K V z t :=
  integral_Ici_eq_integral_Ioi
lemma kn (V : ℝ → ℝ) (z : ℂ) (t : ℝ) :
    ‖K V z t‖ = ‖V t‖*Real.exp (-z.re*t) := by
  simp [K,norm_mul,Complex.norm_exp]
lemma Reg.ki (h : Reg d V) (hz : d < z.re) : IntegrableOn (K V z) (Ioi 0) := by
  obtain ⟨M,hm,b⟩ := h.bound
  have m := h.meas
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0).const_mul M).mono'
    (show Measurable (K V z) by unfold K; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have e := b t
  rw [abs_of_pos (show 0<t from ht)] at e
  rw [kn,sub_eq_add_neg,add_mul,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
lemma lapsub (hv : Reg d V) (hw : Reg d W) (hz : d < z.re) :
    laplace (V-W) z=laplace V z-laplace W z := by
  rw [lap,lap,lap,← integral_sub (hv.ki hz) (hw.ki hz)]
  simp [K,sub_mul]
lemma tail (a : ℝ) (hz : 0 < z.re) :
    (∫ t in Ioi a, Complex.exp (-(z*t))) = Complex.exp (-(z*a))/z := by
  simpa using integral_exp_mul_complex_Ioi (a := -z) (by simpa) a
lemma lp (p : Nat.Primes) : 0 ≤ L p :=
  Real.log_nonneg (by exact_mod_cast p.property.one_le)
lemma ks (w : Nat.Primes → ℝ) (z : ℂ) (p : Nat.Primes) :
    K (step w p) z = (Ioi (L p)).indicator (fun t => (w p:ℂ)*Complex.exp (-(z*t))) := by
  funext t
  by_cases ht : L p < t <;> simp [K,step,Set.indicator,ht]
lemma ls (hw : Weights w) (hz : 2 < z.re) :
    laplace (S w) z=(∑' p, (w p:ℂ)*Complex.exp (-(z*L p)))/z := by
  have hp : 0<z.re := by linarith
  have hi (p : Nat.Primes) : IntegrableOn (K (step w p) z) (Ioi 0) := by
    rw [ks]
    apply Integrable.indicator _ measurableSet_Ioi
    simpa using (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).const_mul (w p:ℂ)
  have hsum : Summable fun p => ∫ t in Ioi 0, ‖K (step w p) z t‖ := by
    apply (mass_sum.mul_right (6/z.re)).of_nonneg_of_le
    · exact fun p => integral_nonneg fun t => norm_nonneg _
    intro p
    have eq : (fun t => ‖K (step w p) z t‖) =
        (Ioi (L p)).indicator (fun t => ‖w p‖*Real.exp (-z.re*t)) := by
      funext t
      rw [kn]
      by_cases h : L p < t <;> simp [step,indicator,h]
    rw [eq,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (lp p)),
      integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hp),neg_div_neg_eq,← mul_div_assoc,
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [mul_comm (mass p)]
    exact mul_le_mul (hw.unit p) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hz.le) (lp p))) (Real.exp_pos _).le (by norm_num)
  rw [lap,show K (S w) z = fun t => ∑' p, K (step w p) z t by
    funext t; simp only [K,S,Complex.ofReal_tsum,tsum_mul_right],
    ← integral_tsum_of_summable_integral_norm hi hsum,← tsum_div_const]
  apply tsum_congr
  intro p
  rw [ks,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (lp p)),
    integral_const_mul,tail _ hp,mul_div_assoc]
def cut (a : ℝ) (V : ℝ → ℝ) (z : ℂ) := ∫ t in Ioc 0 a, K V z t
lemma moved (hv : Reg d V) (ha : 0 ≤ c) (hz : d < z.re) :
    laplace (move c V) z = Complex.exp (c*z)*(laplace V z-cut c V z) := by
  have hs : Ioi c ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi ha
  have eq : Ioi (0:ℝ) = Ioc 0 c ∪ Ioi c := by ext x; simp; grind
  rw [lap,lap,eq,setIntegral_union (by rw [Set.disjoint_left]; intro x h k; exact (not_lt.mpr h.2) k)
    measurableSet_Ioi ((hv.ki hz).mono_set Ioc_subset_Ioi_self) ((hv.ki hz).mono_set hs)]
  unfold cut
  rw [add_sub_cancel_left,← eq,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi c).indicator (K V z)) c,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · simp [indicator,ht,K,move,← mul_assoc]
    rw [mul_assoc (Complex.exp _),mul_left_comm,← Complex.exp_add]
    ring_nf
  · simp [indicator,ht]

lemma entire_cut (hv : Reg d V) (a : ℝ) : Differentiable ℂ (cut a V) := by
  intro x
  let J := fun z : ℂ => fun t : ℝ => Complex.exp (-(z*t))*(-(t:ℂ))
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=a))).exists_bound_of_continuousOn
    (f := fun p : ℂ × ℝ => J p.1 p.2) (by unfold J; fun_prop)
  have iv : IntegrableOn V (Ioc 0 a) := (hv.loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have m := hv.meas
  have ik : IntegrableOn (K V x) (Ioc 0 a) := by
    have h : Continuous (fun t : ℝ => Complex.exp (-(x*t))) := by fun_prop
    exact ((hv.loc.integrableOn_isCompact isCompact_Icc).ofReal.mul_continuousOn h.continuousOn
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=K V) (F':=fun z t => (V t:ℂ)*J z t) (bound:=fun t => ‖V t‖*M)
    (Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)) ?_ ik ?_ ?_ (iv.norm.mul_const M) ?_).2.differentiableAt
  · exact Eventually.of_forall fun z => (show Measurable (K V z) by unfold K; fun_prop).aestronglyMeasurable
  · exact (show Measurable (fun t => (V t:ℂ)*J x t) by unfold J; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hM (z,t) ⟨hz,Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  · filter_upwards with t z hz
    simpa [K,J] using (((hasDerivAt_id' z).mul_const (t:ℂ)).neg.cexp.const_mul (V t:ℂ))
def correction (a : ℝ) (V : ℝ → ℝ) (z : ℂ) := -Complex.exp (a*z)*cut a V z
lemma corr (hv : Reg d V) (a : ℝ) : AnalyticOnNhd ℂ (correction a V) univ := by
  have h : Differentiable ℂ (correction a V) :=
    (((differentiable_const (a:ℂ)).mul differentiable_id).cexp.neg).mul (entire_cut hv a)
  exact fun z _ => h.analyticAt z
theorem regular_E (hw : Weights w) (hc : 0<c) :
    LocallyIntegrableOn (E w c) (Ici 0) volume ∧ E w c =O[atTop] fun t => Real.exp (3*t) :=
  ⟨(regE hw hc).loc.locallyIntegrableOn _,(regE hw hc).growth (by norm_num)⟩
theorem regular_G (hw : Weights w) (hc : 0<c) (_hQ : 0<Q) :
    LocallyIntegrableOn (G w c Q) (Ici 0) volume ∧ G w c Q =O[atTop] fun t => Real.exp (3*t) :=
  ⟨(regG hw hc Q).loc.locallyIntegrableOn _,(regG hw hc Q).growth le_rfl⟩
theorem transform_E (hw : Weights w) (hc : 0<c) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ ∀ z : ℂ, 3 < z.re →
      laplace (E w c) z = ((Complex.exp (c*z)-1)/z)*
        (∑' p : Nat.Primes, (w p:ℂ)*Complex.exp (-(z*Real.log (p.val:ℝ)))) - c/z + F z := by
  refine ⟨_,corr (regS hw) c,fun z hz => ?_⟩
  have h : 2 < z.re := by linarith
  have lc : laplace (fun _ => c) z = c/z := by
    rw [lap]
    unfold K
    rw [integral_const_mul,tail _ (by linarith : 0<z.re)]
    simp [div_eq_mul_inv]
  have s := regS hw
  rw [window hw hc,lapsub ((s.shift c).sub s) (regC c) h,lapsub (s.shift c) s h,moved s hc.le h,ls hw h,lc]
  unfold L correction
  ring
#print axioms regular_E
#print axioms regular_G
#print axioms transform_E

lemma primitive_lap (hv : Reg d V) (hz : d < z.re) :
    laplace (prim V) z = laplace V z / z := by
  have hp := lt_of_le_of_lt hv.hd hz
  let μ := volume.restrict (Ioi (0:ℝ))
  let f := fun u t : ℝ => (Ioi u).indicator (fun x : ℝ => (V u:ℂ)*Complex.exp (-(z*x))) t
  have hm : Measurable (Function.uncurry f) := by
    have m := hv.meas
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (show Measurable (fun p : ℝ × ℝ => (V p.1:ℂ)*Complex.exp (-(z*p.2))) by fun_prop) measurable_const
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · refine Eventually.of_forall fun u => ?_
      apply Integrable.indicator _ measurableSet_Ioi
      simpa [μ] using (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).const_mul (V u:ℂ)
    · refine ((hv.ki hz).norm.div_const z.re).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      change ‖K V z u‖/z.re = ∫ t in Ioi 0, ‖f u t‖
      have he : (fun t => ‖f u t‖) = (Ioi u).indicator (fun t => ‖V u‖ * Real.exp (-z.re*t)) := by
        funext t
        by_cases h : u<t <;> simp [f,indicator,h,norm_mul,Complex.norm_exp]
      rw [he,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hu)),
        integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hp),neg_div_neg_eq,kn,mul_div_assoc]
  have he := integral_integral_swap (f:=f) hi
  calc
    _ = ∫ t, ∫ u, f u t ∂μ ∂μ := by
      rw [lap]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have e : (fun u => f u t) = (Iio t).indicator (fun u => (V u:ℂ)*Complex.exp (-(z*t))) := by
        funext u; rfl
      change K (prim V) z t = ∫ u in Ioi 0, f u t
      rw [e,setIntegral_indicator measurableSet_Iio,show Ioi (0:ℝ) ∩ Iio t = Ioo 0 t by rfl,
        ← integral_Ioc_eq_integral_Ioo,integral_mul_const]
      unfold K prim
      rw [intervalIntegral.integral_of_le (le_of_lt ht),integral_complex_ofReal]
    _ = ∫ u, ∫ t, f u t ∂μ ∂μ := he.symm
    _ = _ := by
      rw [lap,← integral_div]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      change (∫ t in Ioi 0, f u t) = K V z u / z
      unfold f K
      rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hu)),
        integral_const_mul,tail _ hp,mul_div_assoc]

theorem transform_G (hw : Weights w) (hc : 0<c) (hq : 0<Q) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F univ ∧ ∀ z : ℂ, 3 < z.re →
      laplace (G w c Q) z = ((Complex.exp (Q*z)-1)/z)*laplace (E w c) z + F z := by
  have h := (regE hw hc).primitive
  norm_num at h
  refine ⟨_,corr h Q,fun z hz => ?_⟩
  rw [window_G hw hc,lapsub (h.shift Q) h hz,moved h hq.le hz,primitive_lap (regE hw hc) (by linarith)]
  unfold correction
  ring
#print axioms primitive_lap
#print axioms transform_G

end PrimeOrb.Box26
