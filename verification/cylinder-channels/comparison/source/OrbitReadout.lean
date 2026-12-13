import Batteries.Tactic.OpenPrivate
import OrbitCatalyst
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Amplify

/-!
# Extraction at constant cost per lane

This proof sums the single-lane copy inequality of OpenAI math,
Activation/Extraction/Final.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We use a direct two-radius packing with exactly m copies.
The error is an explicit constant depending only on the field, output
width and bound on the sensor positions.
-/
namespace FieldTarget.OrbitReadout
open Real NumberField Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Extraction
open private lows_le Lane.copy_le from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Final

variable (K : Type) [Field K] [NumberField K]

noncomputable def cost (w d : ℝ) : ℝ :=
  (2 * |d| + 2 * ‖finalSite‖) * OrbitCatalyst.fee K w

theorem fixed [Mask.Law] [Sensors.Law] (w d : ℝ) (hw : 0 ≤ w) :
    ∀ᶠ m : ℕ in atTop,
      ∀ {A : Type} [Field A] (H : ColdPrice A) (i : K →+* A)
        (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)),
      IsReduction (H.global i) Q.res J →
      ∀ (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) (J' : ColdPrice (ZMod p)),
      IsReduction (H.global i) ρ J' →
      (m:ℝ)^2 ≤ log p →
      ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
        (V : View Plane E) (lows : ι → Low Q E) (z : Fin n → E → 𝓞 K)
        (S : Sensors (𝓞 K) E),
      (∀ a, S.Covers (lows a).x Q.q (lows a).v) →
      (∀ j, S.CoversSmall (z j) p (1 / 100) d) →
      (∀ j e, WidthLE (z j e) (w * m)) →
      J.center (V.withFinal lows z) ≤ S.bar V (H.global i) + n * cost K w d := by
  have hl : Module.finrank ℚ K * log 3 ≤ OrbitCatalyst.fee K w := by
    unfold OrbitCatalyst.fee
    rw [mul_add]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)) hw]
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((Module.finrank ℚ K:ℝ)*(w + OrbitCatalyst.fee K w + 2)))] with m hm h
  obtain ⟨b,_,_,cover,inj,cs,cz⟩ := OrbitCatalyst.fixed K w hw m hm h
  intro A _ H i Q J hJ p hp ρ J' hρ hbig E ι _ _ _ n V lows z S hlow hsmall hz
  let lane (j : Fin n) : Lane (𝓞 K) E :=
    ⟨S,b,(fun x => ⟨z j x,cover _ (hz j x)⟩),finalSite,d⟩
  let u (j : Fin n) := View.copy finalSite (lane j).w
  have hj : View.copy finalSite (fun x j => z j x) = View.join u := by
    ext
    simp [u,lane,funext_iff]
    exact forall_comm
  rw [View.withFinal,View.withLows_sup,hj]
  refine (lows_le hJ (V ⊔ View.join u) lows S hlow).trans ?_
  rw [show (n:ℝ) * cost K w d = ∑ _ : Fin n, cost K w d by simp]
  apply View.price_join_le_add (fun U => S.bar U (H.global i))
  intro U _ j
  exact Lane.copy_le (lane j) hρ (inj p hp.out.pos hbig ρ) rfl (hsmall j) trivAV_le_one
    (i.injective.comp (IsFractionRing.injective (𝓞 K) K)) U _ cs (cz.trans (add_le_add_right hl _))

end FieldTarget.OrbitReadout

#print axioms FieldTarget.OrbitReadout.fixed
