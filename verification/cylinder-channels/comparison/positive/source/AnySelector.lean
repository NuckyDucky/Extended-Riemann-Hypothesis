import OrbitSpire
import OrbitFieldPowers
import OrbitTogether
import OrbitPositiveCap
import CylinderCertified
import DyadicSign

/-!
# The cylinder selector at an arbitrary physical exponent

Adapted from the field and determinant steps in OrbitSelector and from
OpenAI math, Primes/Theorem.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. See UPSTREAM-LICENSE.

Choose the resolution from the pole. The physical exponent is allowed
to depend on that resolution. The observation and comparison meet via
uniqueness of the digit interval at a physical base.
-/
namespace FieldTarget.PrimePairs.AnySelector

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

open private clear_at_iff from FixedDottieTwoGrid
open scoped ComplexConjugate

variable (schedule : ℕ → ℕ)
include schedule

section Selection
variable {K : Type} [Field K] [NumberField K]
variable {k : Type} [Field k] [NumberField k]

/-- The selector keeps one direction while covering longer and longer
initial segments of physical exponents. All labels of a record have
the same center, as expressed by OrbitTogether.same_bands. -/
theorem common_signal {G : Type} [Fintype G] (j : G → Gal(K/ℚ)) {r : G → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight (j g)) (r g) (Module.finrank ℚ K))
    (hsum : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g : G, ∃ᶠ N : ℕ in atTop, ∃ A : ℕ, N+2 ≤ A ∧
      OrbitTogether.Covers (OrbitRescale.exponent A (schedule A)) N ∧
      ∃ P : ScaleParams, P.J = OrbitRescale.exponent A (schedule A) ∧
        ∀ q : ℕ, 1 < q → ∃ᶠ s in Scale.large q P, s.Excess (j g)⁻¹ := by
  obtain ⟨g,h⟩ := OrbitTogether.synchronized schedule
    (w := fun g => primeWeight (j g)) hr hsum hl hu hpole
  refine ⟨g,h.mono ?_⟩
  rintro N ⟨A,ha,cover,c,hc,hw⟩
  have ha' : 2 ≤ A := by omega
  exact ⟨A,ha,cover,⟨OrbitRescale.exponent A (schedule A),OrbitRescale.pos ha',c,hc⟩,
    rfl,fun q hq => OrbitFieldPowers.frequent (J := schedule A) (j g) ha' hq hc (hw q hq)⟩

/-- One direction and one parameter record serve every digit prime. -/
theorem signal_on_powers {G : Type} [Fintype G] (j : G → Gal(K/ℚ)) {r : G → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight (j g)) (r g) (Module.finrank ℚ K))
    (hsum : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g : G, ∃ P : ScaleParams, ∀ q : ℕ, 1 < q → ∃ᶠ s in Scale.large q P, s.Excess (j g)⁻¹ := by
  obtain ⟨g,h⟩ := common_signal schedule j hr hsum hl hu hpole
  obtain ⟨_,_,_,_,P,_,hs⟩ := h.exists
  exact ⟨g,P,hs⟩

variable [IsGalois ℚ K]

/-- The arbitrary embedded base is kept fixed throughout the selection. -/
theorem forced (i : k →+* K) (h : DedekindZetaRH k) (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {ρ : ℂ}
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0) :
    ∃ g : Layer i, ∃ P : ScaleParams, ∀ q : ℕ, 1 < q → ∃ᶠ s in Scale.large q P, s.Excess g.val⁻¹ := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  let : Fintype (Layer i) := Fintype.ofFinite (Layer i)
  choose r hr using ha
  obtain ⟨F,hF,_⟩ := existsContinuation k
  have total {z : ℂ} (a : 1/2 < z.re) (b : z.re < 1) :
      (∑ g : Layer i, r g.val z) = orderPerDegree K f z := by
    rw [layer_difference i hr hf hF a, base_order_zero hF h a b, sub_zero]
  apply signal_on_powers schedule (fun g : Layer i => g.val) (r := fun g => r g.val)
    (fun g => hr _) _ hl hu _
  · intro x hx hx'
    rw [total (z := ↑x) hx hx']
    exact order_nonneg hf hx'
  · by_contra! hall
    exact order_detects hf hz ((total hl hu).symm.trans (Finset.sum_eq_zero fun g _ => hall g))

end Selection

/-- Every field lift is tested through a fixed integral multiplicity
at each scale. The actual direction can depend on the proposed zero. -/
theorem lift_of_exact {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) {q : ℕ} (hq : q.Prime)
    (cap : RelativeGrid.ExactCap j q) : DedekindZetaRH L := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨g,A,often⟩ :=
    forced schedule j hk (PaintedTower.analytic L) hf hl hu hz
  apply often q hq.one_lt
  filter_upwards [cap A] with s hs he
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at he
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (he t ht)

theorem lift_layer {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,cap⟩ := OrbitCap.cap j
  exact lift_of_exact schedule L j hk hq ((RelativeGrid.exactCap_iff j q).mpr cap)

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
  obtain ⟨g,A,often⟩ := signal_on_powers schedule (fun g : Gal(ℚ/ℚ) => g) hr hreal hl hu hp
  exact often Q.q Q.prime_q.one_lt ((OrbitCap.no_excess ℚ Q hq.le A).mono fun _ h => h g⁻¹)

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer schedule CommutatorField (algebraMap ℚ CommutatorField) (rational schedule)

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
  obtain ⟨q,hq,bound⟩ := OrbitCap.estimate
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

end FieldTarget.PrimePairs.AnySelector

#print axioms FieldTarget.PrimePairs.AnySelector.common_signal
#print axioms FieldTarget.PrimePairs.AnySelector.signal_on_powers
#print axioms FieldTarget.PrimePairs.AnySelector.forced
#print axioms FieldTarget.PrimePairs.AnySelector.lift_of_exact
#print axioms FieldTarget.PrimePairs.AnySelector.lift_layer
#print axioms FieldTarget.PrimePairs.AnySelector.rational
#print axioms FieldTarget.PrimePairs.AnySelector.lower
#print axioms FieldTarget.PrimePairs.AnySelector.checks
#print axioms FieldTarget.PrimePairs.AnySelector.upper
#print axioms FieldTarget.PrimePairs.AnySelector.strip
#print axioms FieldTarget.PrimePairs.AnySelector.conclusion
