import OrbitAllPowers
import CylinderDirect
import DyadicSign

/-!
# All prime directions and all embedded fields

The uniform comparison rules out an off-line pole in each individual
Frobenius reading. Summing over the stabilizer of an arbitrary embedded
field then gives the whole right half-plane at once. The aggregate over
the rationals uses the dyadic sign argument on the real interval.

The residue conversion uses the identity adapted in CommutatorSelect
from OpenAI math, Primes/Theorem.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.OrbitResidues
open NumberField ArtinPrimitiveRootsConjecture MinimalCompositum
open PrimePairs
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Every individual direction has zero residue to the right of the
critical line, with the single exception of the pole at one. -/
theorem vanishing {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
    {z : ℂ} (hl : 1/2 < z.re) (hn : z ≠ 1) : ∀ g, r g z = 0 := by
  rcases lt_or_ge z.re 1 with hu|hu
  · let := Fintype.ofFinite Gal(K/ℚ)
    have sign (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (∑ g, r g x).re := by
      obtain ⟨f,hf,_⟩ := existsContinuation ℚ
      have h : meromorphicZeta f x ≠ 0 := by
        rw [hf.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
        exact CylinderDyadic.real_nonzero (by linarith) hx'
      have e : ∑ g, r g x = 0 := by
        simpa using (residue_sum_zero_iff hr (algebraMap ℚ K) hf (z := ↑x) hx).mpr h
      simp [e]
    exact OrbitAllPowers.no_pole K (fun g : Gal(K/ℚ) => g) hr sign hl hu
  · intro g
    rcases hu.eq_or_lt with h|h
    · rw [(hr g).boundary z h.symm,ite_eq_right hn]
    obtain ⟨_,_,hs⟩ := (hr g).hasResidues
    exact (hs z h).1

/-- Each embedded field uses the same family of vanishing residues. -/
theorem embedded {F : Type} [Field F] [NumberField F] (i : F →+* K)
    {f : ℂ → ℂ} (hf : IsContinuation F f) {z : ℂ} (hl : 1/2 < z.re) : f z ≠ 0 := by
  by_cases hn : z = 1
  · exact hn.symm ▸ hf.one_ne_zero
  let := Fintype.ofFinite Gal(K/ℚ)
  choose r hr using PaintedTower.analytic K
  have hz := vanishing hr hl hn
  have h := (residue_sum_zero_iff hr i hf hl).mp (by simp [hz])
  exact fun hzero => h ((meromorphicZeta_zero_iff hn).mpr hzero)

theorem right {F : Type} [Field F] [NumberField F] {f : ℂ → ℂ}
    (hf : IsContinuation F f) {z : ℂ} (hl : 1/2 < z.re) : f z ≠ 0 :=
  embedded (algebraMap F (RationalNormalClosure F)) hf hl

theorem strip (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply RelativeERH.from_right
  intro f hf z hl _
  exact right hf hl

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip F _ (RelativeSelector.continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (right hf (by linarith only [hu]) hz).elim

end FieldTarget.OrbitResidues

#print axioms FieldTarget.OrbitResidues.vanishing
#print axioms FieldTarget.OrbitResidues.embedded
#print axioms FieldTarget.OrbitResidues.right
#print axioms FieldTarget.OrbitResidues.strip
#print axioms FieldTarget.OrbitResidues.supplied_erh
