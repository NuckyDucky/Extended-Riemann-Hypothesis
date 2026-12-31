import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Logarithmic intervals and the residues of a prime series

The meromorphic function may have an arbitrary value at a removed
point. I use the order of its punctured germ. A coefficient of zero
means that there is no pole. The coefficients to which this test is
applied already combine the orders of all factors at the same point.
-/
noncomputable section
namespace PrimeOrb.BoxPole
open Filter Set
open scoped Topology

/-- The simple principal part of a meromorphic function, including
the case of a regular point. -/
structure Simple (F : ℂ → ℂ) (p r : ℂ) : Prop where
  mer : MeromorphicAt F p
  lim : Tendsto (fun z => (z-p)*F z) (𝓝[≠] p) (𝓝 r)

variable {F A : ℂ → ℂ} {p r : ℂ}

lemma Simple.analytic (h : AnalyticAt ℂ A p) : Simple A p 0 := by
  refine ⟨h.meromorphicAt, ?_⟩
  have t : Tendsto (fun z : ℂ => z) (𝓝[≠] p) (𝓝 p) := nhdsWithin_le_nhds
  simpa using (t.sub_const p).mul (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

lemma Simple.add (h : Simple F p r) (a : AnalyticAt ℂ A p) :
    Simple (fun z => F z + A z) p r := by
  refine ⟨h.mer.add a.meromorphicAt, ?_⟩
  simp only [mul_add]
  simpa only [add_zero] using h.lim.add (Simple.analytic a).lim

lemma Simple.mul (h : Simple F p r) (a : AnalyticAt ℂ A p) :
    Simple (fun z => A z * F z) p (A p * r) := by
  refine ⟨a.meromorphicAt.mul h.mer, ?_⟩
  refine ((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul h.lim).congr' ?_
  exact Eventually.of_forall fun z => mul_left_comm (A z) (z-p) (F z)

lemma Simple.of_regular_part (h : AnalyticAt ℂ (fun z => F z - r/(z-p)) p) :
    Simple F p r := by
  have principal : Simple (fun z => r/(z-p)) p r := by
    refine ⟨(MeromorphicAt.const r p).div (analyticAt_id.sub analyticAt_const).meromorphicAt, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (mul_div_cancel₀ r (sub_ne_zero.mpr (show z ≠ p from hz))).symm
  simpa only [add_sub_cancel] using principal.add h

theorem Simple.regular_iff (h : Simple F p r) :
    0 ≤ meromorphicOrderAt F p ↔ r = 0 := by
  have ma : MeromorphicAt (fun z => z-p) p :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have eq : r = 0 ↔ Tendsto ((fun z => z-p) * F) (𝓝[≠] p) (𝓝 0) :=
    ⟨fun e => e ▸ h.lim, fun t => tendsto_nhds_unique h.lim t⟩
  rw [eq, tendsto_zero_iff_meromorphicOrderAt_pos (ma.mul h.mer),
    meromorphicOrderAt_mul ma h.mer,meromorphicOrderAt_id_sub_const]
  cases meromorphicOrderAt F p with
  | top => simp
  | coe k =>
    change (((0:ℤ) : WithTop ℤ) ≤ ↑k ↔ ((0:ℤ) : WithTop ℤ) < ↑(1+k))
    rw [WithTop.coe_le_coe,WithTop.coe_lt_coe]
    omega

def H (a : ℝ) : ℂ → ℂ := dslope (fun z => Complex.exp (a*z)) 0

lemma H_analytic (a : ℝ) (p : ℂ) : AnalyticAt ℂ (H a) p :=
  (show AnalyticAt ℂ (fun z : ℂ => Complex.exp (a*z)) p by fun_prop).dslope 0

@[simp] lemma H_zero (a : ℝ) : H a 0 = a := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (a*z)) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (a:ℂ)).cexp
  rw [H, dslope_same, h.deriv]

lemma H_eq (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    H a z = (Complex.exp (a*z)-1)/z := by
  simp [H, dslope_of_ne _ hz, slope_def_field]

theorem H_ne {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < 0) : H a z ≠ 0 := by
  have h : z ≠ 0 := by rintro rfl; simp at hz
  rw [H_eq a h]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have small : ‖Complex.exp (a*z)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_pos_of_neg ha hz
  intro e
  simp [e] at small

theorem H_pos {a x : ℝ} (ha : 0 < a) (hx : x < 0) :
    ∃ t : ℝ, 0 < t ∧ H a x = (t:ℂ) := by
  refine ⟨(Real.exp (a*x)-1)/x, div_pos_of_neg_of_neg
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha hx))) hx, ?_⟩
  rw [H_eq a (Complex.ofReal_ne_zero.mpr hx.ne)]
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_one]

end PrimeOrb.BoxPole
end
#print axioms PrimeOrb.BoxPole.Simple.of_regular_part
#print axioms PrimeOrb.BoxPole.Simple.regular_iff
#print axioms PrimeOrb.BoxPole.H_analytic
#print axioms PrimeOrb.BoxPole.H_zero
#print axioms PrimeOrb.BoxPole.H_ne
#print axioms PrimeOrb.BoxPole.H_pos

noncomputable section
namespace PrimeOrb.BoxPole
open Filter Set
open scoped Topology

/-- F is in the variable s, with unit residue at 1. Its coefficients may
already be sums of several signed orders. -/
structure Data (F R : ℂ → ℂ) : Prop where
  regular (s : ℂ) : 1/2 < s.re → AnalyticAt ℂ (fun u => F u - R s/(u-s)) s
  one : R 1 = 1
  right (s : ℂ) : 1 ≤ s.re → s ≠ 1 → R s = 0
  sign (x : ℝ) : 1/2 < x → x < 1 → ∃ t : ℝ, 0 ≤ t ∧ R x = (t:ℂ)

def centered (F : ℂ → ℂ) (z : ℂ) : ℂ := F (1+z) - 1/z
def coeff (R : ℂ → ℂ) (z : ℂ) := if z = 0 then 0 else R (1+z)

variable {F R K A : ℂ → ℂ} {z : ℂ}

lemma Data.center (h : Data F R) (hz : -(1/2) < z.re) :
    Simple (centered F) z (coeff R z) := by
  have an : AnalyticAt ℂ (fun v => F (1+v) - R (1+z)/(v-z)) z := by
    have g : AnalyticAt ℂ (fun v : ℂ => 1+v) z := by fun_prop
    have hh : 1/2 < (1+z).re := by simp; linarith
    simpa only [Function.comp_def, add_sub_add_left_eq_sub] using
      (h.regular _ hh).comp g
  unfold centered
  by_cases zero : z = 0
  · subst z
    rw [coeff,ite_eq_left rfl]
    apply Simple.analytic
    simpa only [add_zero,sub_zero,h.one] using an
  · have correction : AnalyticAt ℂ (fun u : ℂ => -(1/u)) z :=
      (analyticAt_const.div analyticAt_id zero).neg
    have base : Simple (fun u => F (1+u)) z (R (1+z)) := Simple.of_regular_part an
    simpa only [coeff,ite_eq_right zero,sub_eq_add_neg] using base.add correction

lemma Data.boundary (h : Data F R) (hz : 0 ≤ z.re) : coeff R z = 0 := by
  unfold coeff
  split
  · rfl
  next hn =>
    exact h.right (1+z) (by simpa using hz) (by simpa using hn)

/-- A multiplier may vanish on the imaginary axis. Its value at zero is
used only for cancelling the main term. -/
structure Multiplier (K : ℂ → ℂ) : Prop where
  analytic (z : ℂ) : AnalyticAt ℂ K z
  ne (z : ℂ) : z.re < 0 → K z ≠ 0
  pos (x : ℝ) : x < 0 → ∃ t : ℝ, 0 < t ∧ K x = (t:ℂ)

theorem interval {a : ℝ} (ha : 0 < a) : Multiplier (H a) :=
  ⟨H_analytic a, fun _ => H_ne ha, fun _ => H_pos ha⟩

theorem Multiplier.product {L : ℂ → ℂ} (l : Multiplier L) (k : Multiplier K) :
    Multiplier (fun z => L z*K z) := by
  refine ⟨fun z => (l.analytic z).mul (k.analytic z),
    fun z hz => mul_ne_zero (l.ne z hz) (k.ne z hz), ?_⟩
  intro x hx
  obtain ⟨u,hu,eu⟩ := l.pos x hx
  obtain ⟨v,hv,ev⟩ := k.pos x hx
  exact ⟨u*v, mul_pos hu hv, by rw [eu,ev,Complex.ofReal_mul]⟩

/-- Analytic representative of K(z) F(1+z) - K(0)/z + A(z). -/
def transform (F K A : ℂ → ℂ) (z : ℂ) : ℂ :=
  K z * centered F z + dslope K 0 z + A z

theorem transform_eq (F K A : ℂ → ℂ) (hz : z ≠ 0) :
    transform F K A z = K z * F (1+z) - K 0 / z + A z := by
  rw [transform,centered,dslope_of_ne _ hz,slope_def_field,sub_zero]
  ring

theorem Data.transform_simple (h : Data F R) (k : Multiplier K)
    (a : AnalyticOnNhd ℂ A univ) (hz : -(1/2) < z.re) :
    Simple (transform F K A) z (K z * coeff R z) :=
  ((((h.center hz).mul (k.analytic z)).add ((k.analytic z).dslope 0)).add (a z (mem_univ _)))

theorem Data.strip_iff (h : Data F R) (k : Multiplier K)
    (a : AnalyticOnNhd ℂ A univ) (hz : -(1/2) < z.re) (hn : z.re < 0) :
    0 ≤ meromorphicOrderAt (transform F K A) z ↔ R (1+z) = 0 := by
  have nz : z ≠ 0 := by rintro rfl; simp at hn
  rw [(h.transform_simple k a hz).regular_iff, mul_eq_zero,
    or_iff_right (k.ne z hn),coeff,ite_eq_right nz]

theorem Data.real_pole (h : Data F R) (k : Multiplier K)
    (a : AnalyticOnNhd ℂ A univ) (x : ℝ) (hx : -(1/2) < x)
    (hp : meromorphicOrderAt (transform F K A) (x:ℂ) < 0) :
    ∃ r : ℝ, 0 < r ∧ Tendsto
      (fun z : ℂ => (z-x)*transform F K A z) (𝓝[≠] (x:ℂ)) (𝓝 (r:ℂ)) := by
  have S := h.transform_simple k a (z := (x:ℂ)) hx
  have nonzero : K x * coeff R x ≠ 0 := mt S.regular_iff.mpr hp.not_ge
  have neg : x < 0 := by
    by_contra! ha
    exact nonzero (by rw [h.boundary (z := (x:ℂ)) ha,mul_zero])
  obtain ⟨u,hu,eu⟩ := k.pos x neg
  obtain ⟨v,hv,ev⟩ := h.sign (1+x) (by linarith) (by linarith)
  have eq : K x * coeff R x = ((u*v:ℝ):ℂ) := by
    rw [eu,coeff,ite_eq_right (Complex.ofReal_ne_zero.mpr neg.ne),Complex.ofReal_mul,
      ← ev,Complex.ofReal_add,Complex.ofReal_one]
  have hp' : 0 < u*v := (mul_nonneg hu.le hv).lt_of_ne (by
    intro e
    apply nonzero
    rw [eq,← e,Complex.ofReal_zero])
  exact ⟨u*v,hp',eq ▸ S.lim⟩

end PrimeOrb.BoxPole
end
#print axioms PrimeOrb.BoxPole.Data.center
#print axioms PrimeOrb.BoxPole.Data.boundary
#print axioms PrimeOrb.BoxPole.interval
#print axioms PrimeOrb.BoxPole.Multiplier.product
#print axioms PrimeOrb.BoxPole.transform_eq
#print axioms PrimeOrb.BoxPole.Data.transform_simple
#print axioms PrimeOrb.BoxPole.Data.strip_iff
#print axioms PrimeOrb.BoxPole.Data.real_pole
