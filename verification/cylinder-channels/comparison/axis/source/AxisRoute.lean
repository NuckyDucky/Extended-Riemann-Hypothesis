import OrbitGuard
import AxisLayer
import CylinderCertified
import DyadicSign

/-!
# From one averaged prime reading and a simultaneous bound to all fields

Work backwards from the literal all-field statement. The two inputs below
are propositions, discharged separately in the unconditional application.
No individual nonidentity Frobenius series is requested for a general
extension. We use the two-turn specialization on the degree-24 cylinder.
-/
namespace FieldTarget.PrimePairs.AxisRoute

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private clear_at_iff from FixedDottieTwoGrid
open scoped Classical

def Signal : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {G : Type} [Fintype G] [Nonempty G]
    (j : G → Gal(K/ℚ)) {r : ℂ → ℂ},
    PrimeAnalytic (fun p => (∑ g, primeWeight (j g) p) / Fintype.card G) r
      (Module.finrank ℚ K) →
    (∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re) →
    ∀ {z : ℂ}, 1/2 < z.re → z.re < 1 → r z ≠ 0 →
    ∃ P : ScaleParams, ∀ q : ℕ, 1 < q → ∃ᶠ s in Scale.large q P, ∃ g, s.Excess (j g)⁻¹

def Control : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ q : ℕ, q.Prime ∧ ∀ P : ScaleParams, OrbitCap.Raw K q P

theorem single (force : Signal) {K : Type} [Field K] [NumberField K]
    (g : Gal(K/ℚ)) {r : ℂ → ℂ} (h : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hr : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) (hn : r z ≠ 0) :
    ∃ P : ScaleParams, ∀ q : ℕ, 1 < q → ∃ᶠ s in Scale.large q P, s.Excess g⁻¹ := by
  obtain ⟨P,hP⟩ := force (fun _ : Unit => g) (r := r) (by simpa using h) hr hl hu hn
  exact ⟨P,fun q hq => (hP q hq).mono fun _ h => h.choose_spec⟩

theorem lift_of_exact (force : Signal) {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) {q : ℕ} (hq : q.Prime)
    (cap : RelativeGrid.ExactCap j q) : DedekindZetaRH L := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨F,hF,_⟩ := existsContinuation k
  have diff : orderPerDegree L f z - orderPerDegree k F z ≠ 0 := by
    rw [base_order_zero hF hk hl hu,sub_zero]
    exact order_detects hf hz
  let := AxisLayer.nonempty j hf hF hl diff
  let := Fintype.ofFinite (Layer j)
  have sign (x : ℝ) (ha : 1/2 < x) (hb : x < 1) : 0 ≤ (AxisLayer.residue j f F x).re := by
    rw [AxisLayer.residue,base_order_zero hF hk (z := ↑x) ha hb,sub_zero,
      ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact div_nonneg (order_nonneg hf (z := ↑x) hb) (Nat.cast_nonneg _)
  have hit : AxisLayer.residue j f F z ≠ 0 :=
    div_ne_zero diff (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card (Layer j) : ℂ) ≠ 0)
  obtain ⟨A,often⟩ := force (fun g : Layer j => g.val)
    (AxisLayer.analytic j hf hF inferInstance) sign hl hu hit
  apply often q hq.one_lt
  filter_upwards [cap A] with s hs he
  obtain ⟨g,hg⟩ := he
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at hg
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (hg t ht)

theorem matrices (cap : Control) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ q : ℕ, q.Prime ∧ ∀ {k : Type} [Field k] (i : k →+* L), RelativeGrid.ExactCap i q := by
  obtain ⟨q,hq,h⟩ := cap L
  exact ⟨q,hq,fun {_} _ i => OrbitGuard.matrix h i⟩

theorem lift_layer (force : Signal) (cap : Control)
    {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,h⟩ := matrices cap L
  exact lift_of_exact force L j hk hq (h j)

theorem rational (force : Signal) (cap : Control) : DedekindZetaRH ℚ := by
  obtain ⟨q,hq,test⟩ := cap ℚ
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  have sign (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (-orderPerDegree ℚ f x).re := by
    have h : meromorphicZeta f x ≠ 0 := by
      rw [hf.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact CylinderDyadic.real_nonzero (by linarith) hx'
    have he : orderPerDegree ℚ f x = 0 := by
      simp [orderPerDegree, WithTop.untop₀_eq_zero, hf.order_ne_top,
        (hf.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, h]
    simp [he]
  obtain ⟨A,often⟩ := single force (1 : Gal(ℚ/ℚ)) (OrbitAnalyticTurn.identity hf)
    sign hl hu (neg_ne_zero.mpr (order_detects hf hz))
  exact often q hq.one_lt (((OrbitCap.raw_iff ℚ q A).mp (test A)).mono fun _ h => h _)

theorem lower (force : Signal) (cap : Control) : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer force cap CommutatorField (algebraMap ℚ CommutatorField) (rational force cap)

/-- Fix either turn before seeing the disk, the zero or the scale.
The lower-field order vanishes, so half the relative residue detects
the entire upper-field zero set in the right half of the strip. -/
theorem checks (force : Signal) (cap : Control) {q : ℕ} (hq : q.Prime) (h : CylinderCertified.One q) :
    CylinderCertified.Records Upper ∧ CylinderCertified.Outside Upper := by
  have prevent (g : Layer lowerInclusion) (P : ScaleParams)
      (often : ∃ᶠ s in Scale.large q P, s.Excess g.val⁻¹) : False := by
    apply often
    filter_upwards [h P] with s hs he
    obtain ⟨t,ht,paint,bound⟩ := hs
    exact (CylinderERH.reverse paint s g).mp he t ht bound
  have hk := lower force cap
  obtain ⟨g⟩ := turn_nonempty
  obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
  have stable {f : ℂ → ℂ} (hf : IsContinuation Upper f) {z : ℂ}
      (hl : 1/2 < z.re) (hu : z.re < 1) : orderPerDegree Upper f z = 0 := by
    let r (w : ℂ) := (orderPerDegree Upper f w - orderPerDegree CommutatorField F w) / 2
    have hreal (x : ℝ) (hx : 1/2 < x) (hx' : x < 1) : 0 ≤ (r x).re := by
      dsimp only [r]
      rw [base_order_zero hF hk (z := ↑x) hx hx',sub_zero,Complex.div_ofNat_re]
      exact div_nonneg (order_nonneg hf (z := ↑x) hx') (by norm_num)
    by_contra hn
    have hit : r z ≠ 0 := by simpa [r,base_order_zero hF hk hl hu] using hn
    obtain ⟨P,often⟩ := single force g.val (OrbitAnalyticTurn.turn g hf hF)
      hreal hl hu hit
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

open SuperZeta.Moments Topology

theorem cylinder (cap : Control) : ∃ q : ℕ, q.Prime ∧ CylinderERH.Bound q := by
  obtain ⟨q,hq,h⟩ := matrices cap Upper
  have hc := (RelativeGrid.exactCap_iff lowerInclusion q).mp (h lowerInclusion)
  obtain ⟨w,hw⟩ := observations_exist 1 one_ne_zero
  obtain ⟨N,hv⟩ := (SpireReader.uniform SpireReader.neutral_exists hw
    (e := fun _ _ => 0) (fun _ => tendsto_const_nhds)).exists
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact ⟨q,hq,CylinderERH.of_observed hv P ((SpireReader.cap_exact hv P q).mpr hc)⟩

theorem upper (force : Signal) (cap : Control) : DedekindZetaRH Upper := by
  obtain ⟨q,hq,bound⟩ := cylinder cap
  have h : CylinderCertified.One q := by
    intro A
    filter_upwards [bound A] with s hs
    obtain ⟨t,ht,hb⟩ := hs
    let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
    exact ⟨t,ht,P,hb P⟩
  obtain ⟨grid,out⟩ := checks force cap hq h
  exact CylinderCertified.of_checks Upper grid out

theorem strip (force : Signal) (cap : Control) (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact lift_layer force cap L (upperEmbedding L root incl).toRingHom (upper force cap)

theorem conclusion (force : Signal) (cap : Control) : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip force cap F _ (continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (AxisLayer.right hf hu hz).elim

end FieldTarget.PrimePairs.AxisRoute

#print axioms FieldTarget.PrimePairs.AxisRoute.single
#print axioms FieldTarget.PrimePairs.AxisRoute.lift_of_exact
#print axioms FieldTarget.PrimePairs.AxisRoute.matrices
#print axioms FieldTarget.PrimePairs.AxisRoute.lift_layer
#print axioms FieldTarget.PrimePairs.AxisRoute.rational
#print axioms FieldTarget.PrimePairs.AxisRoute.lower
#print axioms FieldTarget.PrimePairs.AxisRoute.checks
#print axioms FieldTarget.PrimePairs.AxisRoute.cylinder
#print axioms FieldTarget.PrimePairs.AxisRoute.upper
#print axioms FieldTarget.PrimePairs.AxisRoute.strip
#print axioms FieldTarget.PrimePairs.AxisRoute.conclusion
