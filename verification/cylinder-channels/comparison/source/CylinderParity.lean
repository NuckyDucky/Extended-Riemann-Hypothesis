import CylinderCertified
import DyadicSign

/-!
The rational start can be supplied by the Mellin transform of one bit.
We select directly in the degree-one field, then transfer the bound to
the two-turn cylinder and the measured grids. The comparison uses the
same digit, tensor and Frobenius inputs as CylinderDirect.
-/
namespace FieldTarget.PrimePairs.CylinderParity

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading CylinderCertified
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

theorem rational : DedekindZetaRH ℚ := by
  let := Fintype.ofFinite Gal(ℚ/ℚ)
  have ha := PaintedTower.analytic ℚ
  choose r hr using ha
  obtain ⟨Q,hq⟩ := hasDigitPrimes ℚ 1000000
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  have hreal (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (∑ g, r g x).re := by
    have h : meromorphicZeta f x ≠ 0 := by
      rw [hf.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact CylinderDyadic.real_nonzero (by linarith) hx'
    have a : ∑ g, r g x = 0 := by
      simpa using (residue_sum_zero_iff hr (algebraMap ℚ ℚ) hf (z := ↑x) hx).mpr h
    simp [a]
  have hp : ∃ g, r g z ≠ 0 := by
    by_contra! h
    exact (residue_sum_zero_iff hr (algebraMap ℚ ℚ) hf hl).mp
      (by simp [h]) (by simp [meromorphicZeta,hz])
  obtain ⟨g,A,often⟩ := signal (fun g : Gal(ℚ/ℚ) => g) hr hreal hl hu hp Q.q Q.prime_q.one_lt
  exact often ((CylinderComparison.no_excess ℚ (Primes.chebotarev ℚ (PaintedTower.analytic ℚ)) Q hq.le A).mono fun _ h => h g⁻¹)

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact CylinderDirect.lift_layer CommutatorField (algebraMap ℚ CommutatorField) rational

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨q,hq,bound⟩ := CylinderERH.estimate
  have h : CylinderCertified.One q := by
    intro A
    filter_upwards [bound A] with s hs
    obtain ⟨t,ht,hb⟩ := hs
    let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
    exact ⟨t,ht,P,hb P⟩
  obtain ⟨boxes, out⟩ := checks_of_one hq h lower
  exact of_checks Upper boxes out

theorem strip (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact CylinderDirect.lift_layer L (upperEmbedding L root incl).toRingHom upper

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip F _ (continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (CylinderDirect.boundary F hf hu hz).elim

theorem entire : ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  supplied_erh

end FieldTarget.PrimePairs.CylinderParity

#print axioms FieldTarget.PrimePairs.CylinderParity.rational
#print axioms FieldTarget.PrimePairs.CylinderParity.lower
#print axioms FieldTarget.PrimePairs.CylinderParity.upper
#print axioms FieldTarget.PrimePairs.CylinderParity.strip
#print axioms FieldTarget.PrimePairs.CylinderParity.supplied_erh
#print axioms FieldTarget.PrimePairs.CylinderParity.entire
