/-
Adapted from OpenAI math, Activation/High/Bridge.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
This variant of OrbitHigh keeps the same site bound at all widths,
log-period constants, polynomial degrees and cost tolerances.
-/
import OrbitSchedule
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Tents

namespace FieldTarget.OrbitUnitHigh
open Filter Real NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge

/-- The coordinate bound depends only on the regularity constant. -/
noncomputable def site (P : ScaleParams) : ℝ := bound (radius P)

theorem site_pos (P : ScaleParams) : 0 < site P := bound_pos _

theorem site_eq (P : ScaleParams) : site P = 32 / min 1 P.c := by
  change 2 * (4 / min (1 / 4) (P.c / 4)) = _
  rcases le_total 1 P.c with h | h
  · rw [min_eq_left (show 1 / 4 ≤ P.c / 4 by linarith), min_eq_left h]
    norm_num
  · rw [min_eq_right (show P.c / 4 ≤ 1 / 4 by linarith), min_eq_right h]
    rw [div_div_eq_mul_div]
    ring

/-- Extend an eligible sensor family for arbitrary polynomial log-periods.
The normalized incremental cost can be made smaller than any fixed tolerance. -/
theorem extend [Sensors.Law] [Gain.Law] (K : Type) [Field K] [NumberField K]
    (cheb : Chebotarev K) (q : ℕ) (P : ScaleParams) (C A : ℝ) (R : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large q P,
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
        (∀ j, T.CoversSmall (z j) ell (1 / 100) (site P)) ∧
        T.bar V (H.global i) ≤ S.bar V (H.global i) + δ * n := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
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

end FieldTarget.OrbitUnitHigh

#print axioms FieldTarget.OrbitUnitHigh.site
#print axioms FieldTarget.OrbitUnitHigh.site_pos
#print axioms FieldTarget.OrbitUnitHigh.site_eq
#print axioms FieldTarget.OrbitUnitHigh.extend
