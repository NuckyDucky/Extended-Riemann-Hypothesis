import FormalTargets.EffectiveMordellSharp

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Module MvPolynomial IsDedekindDomain
open EffectiveMordellSharp
open Arithmetic.PlaneModel Arithmetic.IntegralPoints Arithmetic.IntegralPoints.AllDegrees
namespace FourthPassHosted

theorem type_genus_to_largeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers)
    (g n : ℕ) (ht : Type' G g n) (hg : 2 ≤ g) : HasLargeHeight G := by
  rcases ht with ⟨hG, Ω, instF, instA, x, y, hx, hxy, hzero, hgenus, hcount⟩
  exact ⟨hG, Ω, instF, instA, x, y, g, hx, hxy, hzero, hg, hgenus⟩

theorem logIdealNorm_nonneg {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have hn : 1 ≤ Ideal.absNorm v.asIdeal :=
    Nat.one_le_iff_ne_zero.mpr (fun hz => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp hz))
  exact_mod_cast hn

/-- The exact all-degrees Mordell bound implies the Siegel-shaped bound in
genus at least two. No S-integrality condition is necessary in this subcase.
Genus zero and one, and the ABC-to-Mordell bridge, remain separate. -/
theorem mordell_to_siegel_highGenus (hM : Mordell) (δ g n : ℕ)
    (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hd : G.totalDegree ≤ δ) (ht : Type' (map i G) g n) (hg : 2 ≤ g)
    (hc : ∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H)
    (P : Fin 2 → K) (hp : eval P G = 0) (j : Fin 2) :
    AbcStatement.absoluteLogHeight (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + fieldTerm K) := by
  have hb := hM δ K i G H hd (type_genus_to_largeHeight (map i G) g n ht hg) hc P hp j
  have hsum : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_nonneg (fun v _ => logIdealNorm_nonneg v)
  have hterm : 0 ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / (finrank ℚ K : ℝ) :=
    div_nonneg hsum (Nat.cast_nonneg _)
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

#print axioms type_genus_to_largeHeight
#print axioms logIdealNorm_nonneg
#print axioms mordell_to_siegel_highGenus
end FourthPassHosted
