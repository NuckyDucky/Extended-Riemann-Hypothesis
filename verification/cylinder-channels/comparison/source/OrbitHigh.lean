/-
Adapted from OpenAI math, Activation/High/Bridge.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The actual sensor installation uses the vanishing-cost OrbitSchedule.
-/
import OrbitSchedule
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Tents

namespace FieldTarget.OrbitHigh
open Filter Real NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge

/-- Extend an eligible sensor family for arbitrary polynomial log-periods.
The normalized incremental cost can be made smaller than any fixed tolerance. -/
theorem extend [Sensors.Law] [Gain.Law] (K : Type) [Field K] [NumberField K]
    (cheb : Chebotarev K) (q : ℕ) (P : ScaleParams) (C A : ℝ) (R : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D > 0, ∀ᶠ s in Scale.large q P,
    ∀ h : Gal(K/ℚ), s.Excess h →
    ∀ ell : ℕ, 1 < ell → log ell ≤ A * (s.m : ℝ) ^ R →
    ∀ {F : Type} [Field F] [IsAlgClosed F] (H : ColdPrice F) (i : K →+* F), H.ProductFormulaAt i →
    ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} [NeZero n]
      (V : View Plane L) (z : Fin n → L → 𝓞 K) (S : Sensors (𝓞 K) L),
      0 ≤ height s (Module.finrank ℚ K) C →
      (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ K) C)) →
      S.Charged V (H.global i) (n * budget s) →
      (∀ j, Eligible s h⁻¹ V S (z j)) →
      ∃ T : Sensors (𝓞 K) L,
        (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧
        (∀ j, T.CoversSmall (z j) ell (1 / 100) D) ∧
        T.bar V (H.global i) ≤ S.bar V (H.global i) + δ * n := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  refine ⟨bound (radius P), bound_pos _, ?_⟩
  filter_upwards [OrbitSchedule.wide C A R hd hδ] with s hs
  intro h exc ell hell hlog F _ _ H i hPF L _ _ n _ V z S hh hz ch he
  have dens (g : Gal(K/ℚ)) : Density (Module.finrank ℚ K) (primeWeight g) :=
    fun B _ => cheb.band g B
  obtain ⟨hist, covers, cost⟩ := hs (dens h⁻¹) (dens 1) exc (step hPF hh hz ch he)
    (by exact_mod_cast hell) hlog
  refine ⟨install (shape (radius P)) z S hist, fun _ _ => install_has_old _ _ _, ?_, ?_⟩
  · exact covers.install_covers _ _ (shape_small _) (fun _ _ => shape_high_core) _
  · have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne'] at cost
    exact cost

theorem law [Sensors.Law] [Gain.Law] : High.Law := by
  intro K _ _ cheb q P C
  exact extend K cheb q P C 2 2 (by norm_num : (0:ℝ) < 3)

end FieldTarget.OrbitHigh

#print axioms FieldTarget.OrbitHigh.extend
#print axioms FieldTarget.OrbitHigh.law
