import WidthTiny

/-! ## A fixed additive cost over the linear price of the deficit -/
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

variable [Mask.Law] [Sensors.Law] [Finite L] [Nonempty L] {g : Gal(K/ℚ)} {U : ℝ}

variable [NeZero n] {C E : ℝ}

def overhead (d : ℕ) (w : ℝ) := 8*w^2 + 7 + 3*(d:ℝ)/100

theorem straight (st : Stock K w) (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (hd : 0 < d) (base : Base s d (primeWeight g))
    (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (el : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T) (back : Backs T z B 0)
    (below : ∀ x ∈ B.carrier, x < 1/s.b) (eq : C * √(log s.m) = E)
    (hx : deficit d E B.logLength ≤ x) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ∃ (W : Sensors (𝓞 K) L) (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      N*a ≤ exp (-t)*b ∧ Preserves S W ∧ (∀ l, W.Has (z l) (broad ha hb)) ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + (d*x/100 + overhead d w)*n := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have xp : 0 ≤ x := le_trans (le_max_right ..) hx
  have ceiling : 0 < 1/(s.b:ℝ) := one_div_pos.mpr (by exact_mod_cast s.b_pos)
  let D := (d:ℝ)*(x+3)
  have big : 0 < D := by unfold D; positivity
  obtain ⟨R,F,holds,ready,low,len,cost⟩ := mesh_patch V (H.global i) (index D) back ceiling below big
  have minlen : C*√(log s.m) + 3 ≤ F.logLength /d := by
    rw [len,add_div,eq]
    unfold D
    rw [mul_div_cancel_left₀ _ dp.ne']
    have h : E-B.logLength/d ≤ x := le_trans (le_max_left ..) hx
    linarith
  have kept : Preserves S R := fun _ _ h => holds (keep h)
  obtain ⟨U,hu,old⟩ := Sensors.Law.exists_charged R V (H.global i)
  obtain ⟨b,hb,pay,supp⟩ := tiny st base den hh width el kept ready low minlen U
  obtain ⟨W,a,ha,small,ext,final,fee⟩ := supp.direct heat hPF old hu hb
    (show 0 < exp (-t)*b/N by positivity)
  refine ⟨W,a,b,ha,hb,(mul_comm N a).le.trans ((le_div_iff₀ hN).mp small),
    fun _ _ h => ext (kept h),final,?_⟩
  have near : tilt (index D) * D + 1 ≤ D/100+2 := by
    unfold tilt
    linarith only [small_decay big.le,decay_pos (index D)]
  have paid := cost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right near (Nat.cast_nonneg _)))
  unfold overhead
  unfold D at paid
  linarith only [paid,pay,fee]

#print axioms straight
end OrbArithmetic.Width
