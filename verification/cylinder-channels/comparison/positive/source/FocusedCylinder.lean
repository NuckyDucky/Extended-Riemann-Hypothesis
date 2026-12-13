import OrbitFocused
import OrbitAnalyticTurn
import AnySelector
import OrbitAllPowers

/-!
# The signed cylinder with a fixed turn and restricted inputs

This assembly keeps the scheduled selector, two-moment certificates,
Super Zeta observations and degree-24 matrix in the same proof as the
positive-scale argument. The fixed turn carries half the relative residue. The rational step uses individual
vanishing residues, and all relative lifts use the exact determinant.

The residue comparison in CommutatorSelect adapts OpenAI math,
Primes/Theorem.lean, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The analytic, digit and tensor suppliers are credited in
OrbitFocused, OrbitAnalyticTurn and their dependencies.
-/
namespace FieldTarget.PrimePairs.FocusedCylinder

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

open private clear_at_iff from FixedDottieTwoGrid
open scoped ComplexConjugate

open AnySelector (signal_on_powers forced)

theorem boundary (F : Type) [Field F] [NumberField F] {f : ℂ → ℂ}
    (hf : IsContinuation F f) {z : ℂ} (hz : 1 ≤ z.re) : f z ≠ 0 := by
  by_cases h : z = 1
  · exact h.symm ▸ hf.one_ne_zero
  let K := RationalNormalClosure F
  let i : F →+* K := algebraMap F K
  let := Fintype.ofFinite Gal(K/ℚ)
  choose r hr using OrbitReciprocity.analytic K
  have hr0 (g : Gal(K/ℚ)) : r g z = 0 := by
    rcases hz.eq_or_lt with he|hl
    · rw [(hr g).boundary z he.symm, ite_eq_right h]
    obtain ⟨_,_,hs⟩ := (hr g).hasResidues
    exact (hs z hl).1
  have hs := (residue_sum_zero_iff hr i hf (z := z) (by linarith)).mp (by simp [hr0])
  exact fun hzero => hs ((meromorphicZeta_zero_iff h).mpr hzero)

variable (schedule : ℕ → ℕ)
include schedule

theorem lift_of_exact {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) {q : ℕ} (hq : q.Prime)
    (cap : RelativeGrid.ExactCap j q) : DedekindZetaRH L := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨g,A,often⟩ :=
    forced schedule j hk (OrbitReciprocity.analytic L) hf hl hu hz
  apply often q hq.one_lt
  filter_upwards [cap A] with s hs he
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at he
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (he t ht)

theorem lift_layer {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,cap⟩ := OrbitFocused.matrices L
  exact lift_of_exact schedule L j hk hq (cap j)

theorem rational : DedekindZetaRH ℚ := by
  let := Fintype.ofFinite Gal(ℚ/ℚ)
  have ha := OrbitReciprocity.analytic ℚ
  choose r hr using ha
  obtain ⟨q,hq,test⟩ := OrbitFocused.raw ℚ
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
  obtain ⟨g,A,often⟩ := signal_on_powers schedule (fun g : Gal(ℚ/ℚ) => g) hr hreal hl hu hp
  exact often q hq.one_lt (((OrbitCap.raw_iff ℚ q A).mp (test A)).mono fun _ h => h g⁻¹)

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer schedule CommutatorField (algebraMap ℚ CommutatorField) (rational schedule)

/-- Fix either turn before seeing the disk, the zero or the scale.
The lower-field order vanishes, so half the relative residue detects
the entire upper-field zero set in the right half of the strip. -/
theorem checks {q : ℕ} (hq : q.Prime) (h : CylinderCertified.One q) :
    CylinderCertified.Records Upper ∧ CylinderCertified.Outside Upper := by
  have prevent (g : Layer lowerInclusion) (P : ScaleParams)
      (often : ∃ᶠ s in Scale.large q P, s.Excess g.val⁻¹) : False := by
    apply often
    filter_upwards [h P] with s hs he
    obtain ⟨t,ht,paint,bound⟩ := hs
    exact (CylinderERH.reverse paint s g).mp he t ht bound
  have hk := lower schedule
  obtain ⟨g⟩ := turn_nonempty
  obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
  have stable {f : ℂ → ℂ} (hf : IsContinuation Upper f) {z : ℂ}
      (hl : 1/2 < z.re) (hu : z.re < 1) : orderPerDegree Upper f z = 0 := by
    let r : Unit → ℂ → ℂ := fun _ w =>
      (orderPerDegree Upper f w - orderPerDegree CommutatorField F w) / 2
    have hr (i : Unit) : PrimeAnalytic (primeWeight g.val) (r i) (Module.finrank ℚ Upper) :=
      OrbitAnalyticTurn.turn g hf hF
    have hreal (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (∑ i, r i x).re := by
      rw [Fintype.sum_unique]
      change 0 ≤ ((orderPerDegree Upper f x - orderPerDegree CommutatorField F x) / 2).re
      rw [base_order_zero hF hk (z := ↑x) hx hx',sub_zero,Complex.div_ofNat_re]
      exact div_nonneg (order_nonneg hf (z := ↑x) hx') (by norm_num)
    by_contra hn
    have hit : ∃ i, r i z ≠ 0 := ⟨(),by simpa [r,base_order_zero hF hk hl hu] using hn⟩
    obtain ⟨_,P,often⟩ := signal_on_powers schedule (fun _ : Unit => g.val)
      (r := r) hr hreal hl hu hit
    exact prevent g P (often q hq.one_lt)
  constructor
  · intro B hB N H
    apply (clear_iff_checked_grid Upper B hB N H).mp
    intro a _
    apply (clear_at_iff Upper a).mpr
    apply (nonzero_iff_two_moments Upper a).mpr
    obtain ⟨f,hf,_⟩ := existsContinuation Upper
    exact (twoPass_iff_orders hf a).mpr fun _ hz => stable hf (disk_strip hz).1 (disk_strip hz).2
  · intro f hf z hl hu _ hz
    exact order_detects hf hz (stable hf hl hu)

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨q,hq,bound⟩ := OrbitFocused.cylinder
  have h : CylinderCertified.One q := by
    intro A
    filter_upwards [bound A] with s hs
    obtain ⟨t,ht,hb⟩ := hs
    let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
    exact ⟨t,ht,P,hb P⟩
  obtain ⟨grid,out⟩ := checks schedule hq h
  exact CylinderCertified.of_checks Upper grid out

theorem strip (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact lift_layer schedule L (upperEmbedding L root incl).toRingHom (upper schedule)

theorem conclusion : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip schedule F _ (continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (boundary F hf hu hz).elim

omit schedule in
/-- The calibrated endpoint fully exercises the zero physical exponent. -/
theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  conclusion (fun _ => 0)

end FieldTarget.PrimePairs.FocusedCylinder

#print axioms FieldTarget.PrimePairs.FocusedCylinder.boundary
#print axioms FieldTarget.PrimePairs.FocusedCylinder.lift_of_exact
#print axioms FieldTarget.PrimePairs.FocusedCylinder.lift_layer
#print axioms FieldTarget.PrimePairs.FocusedCylinder.rational
#print axioms FieldTarget.PrimePairs.FocusedCylinder.lower
#print axioms FieldTarget.PrimePairs.FocusedCylinder.checks
#print axioms FieldTarget.PrimePairs.FocusedCylinder.upper
#print axioms FieldTarget.PrimePairs.FocusedCylinder.strip
#print axioms FieldTarget.PrimePairs.FocusedCylinder.conclusion
#print axioms FieldTarget.PrimePairs.FocusedCylinder.supplied_erh
