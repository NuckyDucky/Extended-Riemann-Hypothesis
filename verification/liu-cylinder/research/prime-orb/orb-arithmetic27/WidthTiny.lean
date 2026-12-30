import WidthDirect
import WidthOptimize

/-! ## Choose one scale below the initial band and the measured core -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical

open private cutoff_small from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate
open AxisGrowth (Base)
variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
variable {j m : ℕ} {w x y c t p : ℝ}

variable {g : Gal(K/ℚ)} {U : ℝ}

variable [NeZero n] {C E : ℝ}

theorem tiny (st : Stock K w) (base : Base s d (primeWeight g))
    (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ k l, WidthLE (z k l) (height s d C))
    (el : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T) (back : Stored T z B j)
    (below : ∀ x ∈ B.carrier, x < 1/s.b)
    (len : C*√(log s.m) + 3 ≤ B.logLength/d) (U : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b*U ≤ (n:ℝ) ∧ Supports s g V S T z B j (height s d C) b w := by
  have good := base.and ((den B (B.logLength/d-1) (by linarith)).and (cutoff_small s.core s.m))
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  have cheap : ∀ᶠ b : ℝ in 𝓝 0, b*U ≤ (n:ℝ) := by
    have h : 0*U < (n:ℝ) := by rw [zero_mul]; exact_mod_cast NeZero.pos n
    exact (continuous_id'.mul continuous_const).continuousAt.eventually (ge_mem_nhds h)
  have small := eventually_lt_nhds (div_pos (show 0 < v from hv) (by norm_num : (0:ℝ)<200))
  obtain ⟨b,hb,core,bband,paid,hv'⟩ :=
    ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and
      ((tiny_below s.core).and ((tiny_below B).and ((cheap.and small).filter_mono nhdsWithin_le_nhds)))).exists
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun x hx hx' =>
      (below x hx').not_ge (s.regL.subset (s.regL.core_subset hx)).1
  refine ⟨b,hb,paid,st,back,keep,dis,fun y hy => hy.elim (core y) (bband y),?_,el,hh,width⟩
  intro x hx hx'
  obtain ⟨hxa,hxb,hc⟩ := hs
    (show x ∈ Set.Ioo 0 v from ⟨hx,by linarith only [hv',hx']⟩)
  refine ⟨?_,hc⟩
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hxa' := mul_le_mul_of_nonneg_left hxa hm.le
  rw [mul_sub,mul_one_div_cancel hm.ne'] at hxa'
  unfold height
  linarith only [hxa',hxb,len]

#print axioms tiny
end OrbArithmetic.Width
