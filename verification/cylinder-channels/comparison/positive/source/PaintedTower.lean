import PaintedDetCap
import RelativeUpperEmbedding
import RelativeERH
import FrobeniusConjugacy

/-!
# A failure test on the degree-24 cylinder and its place in the tower

The local obstruction is independent of the upper estimate. The proof
for larger fields repeats the relative comparison above the cylinder.
-/
namespace FieldTarget.PrimePairs.PaintedTower

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private clear_at_iff from FixedDottieTwoGrid
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

theorem analytic (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : FrobAnalytic L := by
  let i : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K : IntermediateField ℚ ℂ := i.fieldRange
  let e : L ≃ₐ[ℚ] K := AlgEquiv.ofBijective i.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective i⟩
  let : FiniteDimensional ℚ K := Module.Finite.of_surjective e.toLinearMap e.surjective
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsGalois ℚ K := IsGalois.of_algEquiv e
  exact (FrobeniusConjugacy.frobAnalytic_equiv e).mpr (frobAnalytic K)

/-- A missed disk forces simultaneous failure over *all* paint choices and
integer precisions, at arbitrarily late scales for every q greater than 1. -/
theorem failure_of_disk (ha : FrobAnalytic Upper)
    {f F : ℂ → ℂ} (hf : IsContinuation Upper f) (hF : IsContinuation CommutatorField F)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 →
      (orderPerDegree CommutatorField F x).re ≤ (orderPerDegree Upper f x).re)
    {a : Address} (hbase : TwoPass CommutatorField a) (hmiss : ¬ TwoPass Upper a)
    (q : ℕ) (hq : 1 < q) :
    ∃ A : ScaleParams, ∃ᶠ s in Scale.large q A, ∀ (P : PlaceChoices) (t : ℝ),
      t ∈ s.H.carrier → ∀ n, ¬ TurnReading.Witness (TurnReading.density P) s t n := by
  obtain ⟨g,A,often⟩ := disk_excess lowerInclusion ha hf hF hreal hbase hmiss q hq
  exact ⟨A, often.mono fun s hs P => (TurnReading.obstruction P s g).mp hs⟩

theorem lift_layer {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  have ha := analytic L
  obtain ⟨q,hq,h⟩ := RelativeGrid.cap_of_comparison j (FieldTarget.OrbitFrob.chebotarev L ha)
  exact RelativeGrid.field_of_cap j hq h ha hk

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer CommutatorField (algebraMap ℚ CommutatorField) RelativeERH.rational

theorem prime_input : ∃ q : ℕ, q.Prime ∧ RelativeGrid.Cap lowerInclusion q :=
  RelativeGrid.cap_of_comparison lowerInclusion (FieldTarget.OrbitFrob.chebotarev Upper (analytic Upper))

theorem upper_of_det (P : PlaceChoices) {q : ℕ} (hq : q.Prime)
    (h : TurnReading.DetCap (TurnReading.density P) q) : DedekindZetaRH Upper := by
  obtain ⟨f,hf,_⟩ := existsContinuation Upper
  obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
  obtain ⟨b,hb⟩ := exists_nat_gt (twoCap Upper)
  have hB : twoCap Upper ≤ ((b : ℚ) : ℝ) := by simpa using hb.le
  apply (rh_iff_checked_grid Upper b hB).mpr
  intro N
  apply (clear_iff_checked_grid Upper b hB N N).mp
  intro a _
  apply (clear_at_iff Upper a).mpr
  apply (nonzero_iff_two_moments Upper a).mpr
  by_contra hmiss
  have hbase : TwoPass CommutatorField a := (twoPass_iff_orders hF a).mpr
    (fun _ hz => base_order_zero hF lower (disk_strip hz).1 (disk_strip hz).2)
  have hreal : ∀ x : ℝ, 1/2 < x → x < 1 →
      (orderPerDegree CommutatorField F x).re ≤ (orderPerDegree Upper f x).re := by
    intro x hx hx'
    rw [base_order_zero hF lower (z := ↑x) hx hx',Complex.zero_re]
    exact order_nonneg hf hx'
  obtain ⟨A,often⟩ := failure_of_disk (analytic Upper) hf hF hreal hbase hmiss q hq.one_lt
  apply often
  filter_upwards [h A] with s hs hbad
  obtain ⟨t,ht,n,hn⟩ := hs
  exact hbad P t ht n hn

theorem supplied_of_upper (h : DedekindZetaRH Upper) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  intro F _ _
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact lift_layer L (upperEmbedding L root incl).toRingHom h

end FieldTarget.PrimePairs.PaintedTower

#print axioms FieldTarget.PrimePairs.PaintedTower.analytic
#print axioms FieldTarget.PrimePairs.PaintedTower.failure_of_disk
#print axioms FieldTarget.PrimePairs.PaintedTower.lift_layer
#print axioms FieldTarget.PrimePairs.PaintedTower.lower
#print axioms FieldTarget.PrimePairs.PaintedTower.prime_input
#print axioms FieldTarget.PrimePairs.PaintedTower.upper_of_det
#print axioms FieldTarget.PrimePairs.PaintedTower.supplied_of_upper
