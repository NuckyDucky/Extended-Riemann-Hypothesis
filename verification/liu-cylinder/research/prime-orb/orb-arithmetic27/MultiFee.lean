import OrbVariablePeak
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula

/-! ## One archimedean penalty per sensor

Adapts OpenAI math Activation/Sensor/ProductFormula, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Simultaneous
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

open Real Sensors
open private pf_bar from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula

theorem separate [Mask.Law] {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h M c : ℝ} {R : T.I → ℝ}
      {d : T.I → ℝ} {D : Finset (FinPlace K)} {B : D → ℝ}
      (old : S.Charged V (H.global i) U)
      (hh : 0 ≤ h) (hR : ∀ j, 0 ≤ R j)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (cut : ∀ j, (T.tent j).ValidCut (d j))
      (hm : M = ∑ v : D, v.val.place.weight)
      (hM : 0 < M) (hc : 0 < c)
      (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          (S ++ T).price V (p.pricing ht) t ≤ B v + ε) :
    M * (S ++ T.lower (fun j => c / M * (h + R j))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (U + 4 * ∑ j, exp (-R j) / d j) := by
  obtain ⟨h', R', d', hh', hR', hw', cut', pay⟩ := old
  have bound := pf_bar (S := S ++ T) hPF
    (Sum.elim h' (fun _ => h)) (Sum.elim R' R) (Sum.elim d' d)
    (Sum.rec (fun j => add_nonneg (hh' j) (hR' j)) (fun j => add_nonneg hh (hR j)))
    (Sum.rec hw' hw) (Sum.rec cut' cut) hm hM hc hb
  let r (j : T.I) := c / M * (h + R j)
  have e :
      (fun j : (S ++ T).I => c / M * (Sum.elim h' (fun _ => h) j +
        Sum.elim R' R j)) =
      Sum.elim (fun j => c / M * (h' j + R' j)) r := by
    funext j; cases j <;> rfl
  rw [e, lower_append, sum_append] at bound
  simp only [Sum.elim_inl, Sum.elim_inr] at bound
  have paid := mul_le_mul_of_nonneg_left (pay (T.lower r) _ (div_pos hc hM).le) hM.le
  rw [← mul_assoc, mul_div_cancel₀ c hM.ne'] at paid
  linear_combination bound + paid

#print axioms separate
end OrbArithmetic.Simultaneous
