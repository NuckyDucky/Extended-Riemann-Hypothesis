import RelativeSelect
import CylinderComparison
import GeneralReceiver

/-!
# ERH by relative Frobenius layers

The rational start uses only the real-axis sign, analytic Frobenius inputs,
and the common comparison. Each subsequent step tests nonidentity elements
fixing the preceding field. The final descent uses the project's sextic and
twelfth-root overfield construction.
-/

namespace FieldTarget.PrimePairs.RelativeERH

open Filter NumberField ArtinPrimitiveRootsConjecture RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

variable {k : Type} [Field k] [NumberField k]

/-- A right-hand test stated for any continuation with the supplied normalization. -/
theorem from_right (avoid : ∀ ⦃f : ℂ → ℂ⦄, IsContinuation k f →
    ∀ ⦃z : ℂ⦄, 1/2 < z.re → z.re < 1 → f z ≠ 0) : DedekindZetaRH k := by
  obtain ⟨f, hf, hreflect⟩ := existsContinuation k
  have hzeta : IsDedekindZeta k (meromorphicZeta f) :=
    ⟨fun _ hs => (hf.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hf.meromorphicZeta_eq hs⟩
  apply (dedekindZetaRH_iff_strip hzeta).mpr
  intro s h0 h1 hz
  have hs : s ≠ 1 := by rintro rfl; simp at h1
  have hzero := (meromorphicZeta_zero_iff hs).mp hz
  rcases lt_trichotomy s.re (1/2) with hl | he | hr
  · have ha : 1/2 < (1-s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hb : (1-s).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
    exact (avoid hf ha hb (hreflect s h0 h1 hzero)).elim
  · exact he
  · exact (avoid hf hr h1 hzero).elim

/-- Start with the ordinary zeta function in a degree-one ambient field. -/
theorem rational : DedekindZetaRH ℚ := by
  let K : IntermediateField ℚ ℂ := ⊥
  have : FiniteDimensional ℚ K := by unfold K; infer_instance
  let : NumberField K := NumberField.of_module_finite ℚ K
  have : IsGalois ℚ K := by unfold K; infer_instance
  obtain ⟨q,hq,h⟩ := CylinderComparison.all_late K
  apply from_right
  intro f hf z hl hu hz
  obtain ⟨g,P,often⟩ := rational_excess (frobAnalytic K) hf hl hu hz q hq.one_lt
  exact often ((h P).mono fun _ hs => hs g⁻¹)

/-- This step uses only excesses fixing the embedded field and different from one. -/
theorem lift_embedded (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (i : k →+* K) (hk : DedekindZetaRH k) : DedekindZetaRH K := by
  obtain ⟨q,hq,h⟩ := CylinderComparison.all_late K
  apply from_right
  intro f hf z hl hu hz
  obtain ⟨g,P,often⟩ := relative_excess i hk (frobAnalytic K) hf hl hu hz q hq.one_lt
  exact often ((h P).mono fun _ hs => hs g.val⁻¹)

theorem lift_over (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (j : k →+* L) (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  let i : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K : IntermediateField ℚ ℂ := i.fieldRange
  let e : L ≃ₐ[ℚ] K := AlgEquiv.ofBijective i.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective i⟩
  let : FiniteDimensional ℚ K :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsGalois ℚ K := IsGalois.of_algEquiv e
  exact dedekindZetaRH_of_galois_embedding L K e.toAlgHom
    (lift_embedded K (e.toAlgHom.toRingHom.comp j) hk)

theorem base_rh (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH (base L) := by
  let : IsAbelianGalois ℚ (base L) := commutator_fixedField_isAbelian ℚ L
  exact lift_over (base L) (algebraMap ℚ (base L)) rational

theorem galois_rh (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    DedekindZetaRH L :=
  lift_over L (base L).val.toRingHom (base_rh L)

theorem all_fields (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ _ _
  exact galois_rh L

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  NinthPass.supplied_erh_iff_all_field_rh.mpr all_fields

end FieldTarget.PrimePairs.RelativeERH

#print axioms FieldTarget.PrimePairs.RelativeERH.from_right
#print axioms FieldTarget.PrimePairs.RelativeERH.rational
#print axioms FieldTarget.PrimePairs.RelativeERH.lift_embedded
#print axioms FieldTarget.PrimePairs.RelativeERH.lift_over
#print axioms FieldTarget.PrimePairs.RelativeERH.base_rh
#print axioms FieldTarget.PrimePairs.RelativeERH.galois_rh
#print axioms FieldTarget.PrimePairs.RelativeERH.all_fields
#print axioms FieldTarget.PrimePairs.RelativeERH.supplied_erh
