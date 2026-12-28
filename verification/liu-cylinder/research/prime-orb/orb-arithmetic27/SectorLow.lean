import SectorCell

/-! ## Reflection preserves the frequency data and both low charges

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

def flipLow (b : Low Q E) : Low Q E := { b with cell := flipCell b.cell }

@[simp] lemma low_charge (b : Low Q E) : (flipLow b).charge = b.charge := by
  simp only [Low.charge,flipLow,reflect_integral]

@[simp] lemma low_budget (b : Low Q E) : (flipLow b).budget = b.budget := by
  simp only [Low.budget,flipLow,reflect_integral]

@[simp] lemma total_charge [Fintype ι] (a : ι → Low Q E) :
    charge (flipLow ∘ a) = charge a := by simp [charge]

lemma low_ok [Fintype ι] {M B : ℝ} (h : LowOK V n a M B) :
    LowOK (V.map reflY) n (flipLow ∘ a) M B := by
  refine ⟨fun i => reflect_on (h.holds i),?_,h.card,h.v_le,h.inv_s_le,h.card_S_le⟩
  simpa only [Function.comp_apply,low_budget] using h.budget

lemma with_lows [Finite ι] (V : View Plane E) (a : ι → Low Q E) :
    (V.withLows a).map reflY = (V.map reflY).withLows (flipLow ∘ a) := by
  simp only [View.withLows,View.map_sup,View.map_join,View.map_copy,Low.dest,
    map_smul,axis_fixed]
  rfl

lemma with_codes [Finite ι] (V : View Plane E) (a : ι → Low Q E) (f : E → X) :
    (V.withLows a ⊔ View.copy finalSite f).map reflY =
      (V.map reflY).withLows (flipLow ∘ a) ⊔ View.copy finalSite f := by
  rw [View.map_sup,with_lows,View.map_copy,final_fixed]

lemma mirror_gain [Finite E] [Fintype ι] (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) :
    gain (mirror G) (mirror J) V a y = gain G J (V.map reflY) (flipLow ∘ a) y := by
  unfold gain View.withFinal
  rw [center,center,with_codes,total_charge]

#print axioms low_ok
#print axioms with_codes
#print axioms mirror_gain
end OrbArithmetic.Sectors
