/-
Adapted from OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
License in ../../external-comparison/original/lean/LICENSE.
The two private rounding and residue lemmas below follow that file.
The identity pole, abelian-field cancellation, and subgroup selection replace
the full-group sign argument. This file imports only intermediate results.
-/
import CommutatorSums
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Zeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation
namespace FieldTarget.PrimePairs.CommutatorSelect

open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {K : Type} [Field K] [NumberField K]

/-- Restrict to scales with `b` a power of `q`, apply the rounding theorem
and assemble a regular scale at each sufficiently large such point. -/
private lemma frequently_of_smoothed
    (q : ℕ) (hq : 1 < q) (P : ScaleParams) (g : Gal(K/ℚ))
    {r : ℂ → ℂ} (hr : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hs : ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b ^ P.J) P.c H ∧
      Smoothed b (b ^ P.J) q H (Module.finrank ℚ K) (primeWeight g)) :
    ∃ᶠ s in Scale.large q P, s.Excess g⁻¹ := by
  rw [Scale.large, frequently_comap, frequently_atTop]
  intro b₀
  obtain ⟨t, ⟨⟨h₀, h₂⟩, H, hH, hsm⟩, hround⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually <|
      (((eventually_ge_atTop b₀).and (eventually_ge_atTop 2)).and hs).and
        (round_statement q P.J hq P.J_large)).exists
  obtain ⟨L, core, hL, hex⟩ := hround H _ _ hH.subset hr.nonneg hr.le hsm
  refine ⟨_, h₀, ⟨_, _, t * P.J, h₂, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, ?_⟩
  rwa [Scale.Excess, inv_inv]

variable [IsGalois ℚ K] {k : Type} [Field k] [NumberField k]

open scoped Classical in
/-- Residue formula for any embedded field; at the pole `meromorphicZeta` returns zero. -/
private lemma residue_sum_zero_iff [Fintype Gal(K/ℚ)]
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
    (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    {z : ℂ} (hz : 1 / 2 < z.re) :
    (∑ g, if ∀ x, g (i x) = i x then r g z else 0) = 0 ↔ meromorphicZeta f z ≠ 0 := by
  have h := congrArg (· = 0) ((frobZeta i hr).unique (zeta_hasResidues hf) hz)
  have hd : Module.finrank ℚ k ≠ 0 := Module.finrank_pos.ne'
  simpa [hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, eq_iff_iff] using h

/-- A zero of the Galois field forces excess in its derived subgroup. -/
theorem excess_of_zero (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {ρ : ℂ}
    (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ h ∈ commutator Gal(K/ℚ), ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess h := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  let H := commutator Gal(K/ℚ)
  let : Fintype H := Fintype.ofFinite H
  choose r hr using ha
  have hpole : r 1 ρ ≠ 0 := by
    intro h
    have hsum := (residue_full_field (K := K) (fun g => r g ρ)).trans h
    exact (residue_sum_zero_iff hr (RingHom.id K) hf hl).mp hsum (by simp [meromorphicZeta, hz])
  obtain ⟨G, hG, -⟩ := existsContinuation (base K)
  have hbase : ArtinPrimitiveRootsConjecture.IsDedekindZeta (base K) (meromorphicZeta G) :=
    ⟨fun _ hs => (hG.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hG.meromorphicZeta_eq hs⟩
  have hsum (x : ℝ) (hx : 1 / 2 < x) (hx' : x < 1) : ∑ g : H, r g.val x = 0 := by
    have h : meromorphicZeta G x ≠ 0 := by
      intro hz'
      exact hx.ne' (alpoge_base_rh K _ hbase x (by change 0 < x; linarith) hx' hz')
    have hfix := (residue_sum_zero_iff hr (base K).val.toRingHom hG (z := ↑x) hx).mpr h
    exact (residue_abelian_base (K := K) (fun g => r g x)).symm.trans hfix
  have hrs (g : H) : PrimeAnalytic (primeWeight g.val) (r g.val) (Module.finrank ℚ K) := hr _
  have hs := selects (d := Module.finrank ℚ K)
    (Gaussian.explicit (G := H) (w := fun g => primeWeight g.val) (r := fun g => r g.val) hrs)
    (fun g => by rw [(hrs g).boundary 1 rfl, ite_eq_left rfl])
    (fun g _ => (hrs g).conj) hsum ⟨1, ρ, hl, hu, hpole⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨g, c, hc, h⟩ := h q hq
  exact ⟨g.val⁻¹, H.inv_mem g.property, ⟨J, hJ, c, hc⟩,
    frequently_of_smoothed q hq _ _ (hrs g) h⟩

/-- For the embedded fields used by the prime target, the analytic input
comes from the cyclic Hecke expansion. -/
theorem excess_in_commutator (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    {f : ℂ → ℂ} (hf : IsContinuation L f) {ρ : ℂ}
    (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : q.Prime) :
    ∃ h ∈ commutator Gal(L/ℚ), ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess h :=
  excess_of_zero (frobAnalytic L) hf hl hu hz q hq.one_lt

#print axioms FieldTarget.PrimePairs.CommutatorSelect.excess_of_zero
#print axioms FieldTarget.PrimePairs.CommutatorSelect.excess_in_commutator
end FieldTarget.PrimePairs.CommutatorSelect

