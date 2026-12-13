/-
The rational starting step adapts the residue and real-axis calculation
of OpenAI math, Primes/Theorem.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
import RelativeLayer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.RiemannReal

namespace FieldTarget.PrimePairs.RelativeSelector

open Filter NumberField ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private frequently_of_smoothed residue_sum_zero_iff from CommutatorSelect

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]

/-- A test for a chosen family of Frobenius readings, with repetitions allowed. -/
theorem signal {G : Type} [Fintype G] (j : G → Gal(K/ℚ)) {r : G → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight (j g)) (r g) (Module.finrank ℚ K))
    (hsum : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ g : G, ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess (j g)⁻¹ := by
  obtain ⟨g₀, h₀⟩ := hpole
  have hs := FieldTarget.OrbitSpread.selects (d := Module.finrank ℚ K)
    (Gaussian.explicit (G := G) (w := fun g => primeWeight (j g)) (r := r) hr)
    (fun g => by rw [(hr g).boundary 1 rfl, ite_eq_left rfl])
    (fun g _ => (hr g).conj) hsum ⟨g₀, ρ, hl, hu, h₀⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 1).and hs).exists
  obtain ⟨g, c, hc, h⟩ := h q hq
  exact ⟨g, ⟨J, hJ, c, hc⟩, frequently_of_smoothed q hq _ _ (hr g) h⟩

variable [IsGalois ℚ K]

/-- The arbitrary embedded base is kept fixed throughout the selection. -/
theorem relative_excess (i : k →+* K) (h : DedekindZetaRH k) (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {ρ : ℂ}
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ g : Layer i, ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess g.val⁻¹ := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  let : Fintype (Layer i) := Fintype.ofFinite (Layer i)
  choose r hr using ha
  obtain ⟨F,hF,_⟩ := existsContinuation k
  have total {z : ℂ} (a : 1/2 < z.re) (b : z.re < 1) :
      (∑ g : Layer i, r g.val z) = orderPerDegree K f z := by
    rw [layer_difference i hr hf hF a, base_order_zero hF h a b, sub_zero]
  apply signal (fun g : Layer i => g.val) (r := fun g => r g.val)
    (fun g => hr _) _ hl hu _ q hq
  · intro x hx hx'
    rw [total (z := ↑x) hx hx']
    exact order_nonneg hf hx'
  · by_contra! hall
    exact order_detects hf hz ((total hl hu).symm.trans (Finset.sum_eq_zero fun g _ => hall g))

/-- The first layer starts from nonvanishing on a *real interval*. -/
theorem rational_excess (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation ℚ f) {ρ : ℂ}
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ g : Gal(K/ℚ), ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess g⁻¹ := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  choose r hr using ha
  apply signal (fun g : Gal(K/ℚ) => g) hr _ hl hu _ q hq
  · intro x hx hx'
    have h : meromorphicZeta f x ≠ 0 := by
      rw [hf.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact riemannZeta_real_ne_zero (by linarith) hx'
    have a : ∑ g, r g x = 0 := by
      simpa using (residue_sum_zero_iff hr (algebraMap ℚ K) hf (z := ↑x) hx).mpr h
    simp [a]
  · by_contra! h
    exact (residue_sum_zero_iff hr (algebraMap ℚ K) hf hl).mp
      (by simp [h]) (by simp [meromorphicZeta,hz])

end FieldTarget.PrimePairs.RelativeSelector

#print axioms FieldTarget.PrimePairs.RelativeSelector.signal
#print axioms FieldTarget.PrimePairs.RelativeSelector.relative_excess
#print axioms FieldTarget.PrimePairs.RelativeSelector.rational_excess
