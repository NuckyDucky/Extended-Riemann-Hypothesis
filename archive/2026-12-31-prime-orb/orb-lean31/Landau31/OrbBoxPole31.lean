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
