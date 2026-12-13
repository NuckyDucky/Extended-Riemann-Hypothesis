import AnySelector
import OrbitAllPowers

/-!
# The signed cylinder with a single crossing test

This assembly keeps the scheduled selector, two-moment certificates,
Super Zeta observations and degree-24 matrix in the same proof as the
uniform positive-scale theorem. The rational step uses individual
vanishing residues, and all relative lifts use the exact determinant.

The residue comparison in CommutatorSelect adapts OpenAI math,
Primes/Theorem.lean, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The analytic, digit and tensor suppliers are credited in
OrbitGuard and its dependencies.
-/
namespace FieldTarget.PrimePairs.GuardedCylinder

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

open private clear_at_iff from FixedDottieTwoGrid
open scoped ComplexConjugate

open AnySelector (signal_on_powers forced lift_of_exact)

/-- A single cutoff for all exponents at the chosen regularity supplies
the integer matrix inequality for every subfield embedding. -/
theorem matrices (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ q : ℕ, q.Prime ∧ ∀ {k : Type} [Field k] (i : k →+* L), RelativeGrid.ExactCap i q := by
  obtain ⟨q,hq,h⟩ := OrbitAllPowers.all_exponents L
  have cap (P : ScaleParams) : OrbitCap.Raw L q P :=
    (h P.c P.c_pos).mono fun _ hs => (hs.raw P.J).mpr P.J_large
  exact ⟨q,hq,fun {_} _ i => OrbitGuard.matrix cap i⟩

/-- Only the degree-one residue family is used to start the tower. -/
theorem rational : DedekindZetaRH ℚ := by
  let := Fintype.ofFinite Gal(ℚ/ℚ)
  have ha := PaintedTower.analytic ℚ
  choose r hr using ha
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  have hreal (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (∑ g, r g x).re := by
    have h : meromorphicZeta f x ≠ 0 := by
      rw [hf.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact CylinderDyadic.real_nonzero (by linarith) hx'
    have a : ∑ g, r g x = 0 := by
      simpa using (residue_sum_zero_iff hr (algebraMap ℚ ℚ) hf (z := ↑x) hx).mpr h
    simp [a]
  have zero := OrbitAllPowers.no_pole ℚ (fun g : Gal(ℚ/ℚ) => g) hr hreal hl hu
  exact (residue_sum_zero_iff hr (algebraMap ℚ ℚ) hf hl).mp
    (by simp [zero]) (by simp [meromorphicZeta,hz])

variable (schedule : ℕ → ℕ)
include schedule

theorem lift_layer {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,cap⟩ := matrices L
  exact lift_of_exact schedule L j hk hq (cap j)

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer schedule CommutatorField (algebraMap ℚ CommutatorField) rational

/-- A failed two-moment certificate on any disk singles out a nonzero
relative reading. The same schedule handles the complementary region. -/
theorem checks {q : ℕ} (hq : q.Prime) (h : CylinderCertified.One q) :
    CylinderCertified.Records Upper ∧ CylinderCertified.Outside Upper := by
  have prevent (g : Layer lowerInclusion) (P : ScaleParams)
      (often : ∃ᶠ s in Scale.large q P, s.Excess g.val⁻¹) : False := by
    apply often
    filter_upwards [h P] with s hs he
    obtain ⟨t,ht,paint,bound⟩ := hs
    exact (CylinderERH.reverse paint s g).mp he t ht bound
  have ha := PaintedTower.analytic Upper
  have hk := lower schedule
  constructor
  · intro B hB N H
    apply (clear_iff_checked_grid Upper B hB N H).mp
    intro a _
    apply (clear_at_iff Upper a).mpr
    apply (nonzero_iff_two_moments Upper a).mpr
    obtain ⟨f,hf,_⟩ := existsContinuation Upper
    obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
    have hb : TwoPass CommutatorField a := (twoPass_iff_orders hF a).mpr
      fun _ hz => base_order_zero hF hk (disk_strip hz).1 (disk_strip hz).2
    classical
    let := Fintype.ofFinite Gal(Upper/ℚ)
    let : Fintype (Layer lowerInclusion) := Fintype.ofFinite (Layer lowerInclusion)
    choose r hr using ha
    by_contra miss
    obtain ⟨z,hz,hn⟩ := (layer_disk_detects lowerInclusion hr hf hF hb).mpr miss
    have hreal (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) :
        0 ≤ (∑ g : Layer lowerInclusion, r g.val x).re := by
      rw [layer_difference lowerInclusion hr hf hF (z := ↑x) hx,base_order_zero hF hk hx hx',
        sub_zero]
      exact order_nonneg hf hx'
    have hp : ∃ g : Layer lowerInclusion, r g.val z ≠ 0 := by
      by_contra! hh
      exact hn (Finset.sum_eq_zero fun g _ => hh g)
    obtain ⟨g,P,often⟩ := signal_on_powers schedule (fun g : Layer lowerInclusion => g.val)
      (r := fun g => r g.val) (fun _ => hr _) hreal (disk_strip hz).1 (disk_strip hz).2
      hp
    exact prevent g P (often q hq.one_lt)
  · intro f hf z hl hu _ hz
    obtain ⟨g,P,often⟩ := forced schedule lowerInclusion hk ha hf hl hu hz
    exact prevent g P (often q hq.one_lt)

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨q,hq,bound⟩ := OrbitGuard.cylinder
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
  · exact (CylinderDirect.boundary F hf hu hz).elim

omit schedule in
/-- The calibrated endpoint fully exercises the zero physical exponent. -/
theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  conclusion (fun _ => 0)

end FieldTarget.PrimePairs.GuardedCylinder

#print axioms FieldTarget.PrimePairs.GuardedCylinder.matrices
#print axioms FieldTarget.PrimePairs.GuardedCylinder.rational
#print axioms FieldTarget.PrimePairs.GuardedCylinder.lift_layer
#print axioms FieldTarget.PrimePairs.GuardedCylinder.lower
#print axioms FieldTarget.PrimePairs.GuardedCylinder.checks
#print axioms FieldTarget.PrimePairs.GuardedCylinder.upper
#print axioms FieldTarget.PrimePairs.GuardedCylinder.strip
#print axioms FieldTarget.PrimePairs.GuardedCylinder.conclusion
#print axioms FieldTarget.PrimePairs.GuardedCylinder.supplied_erh
