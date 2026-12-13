import CylinderCertified
import DyadicSign

/-! Adapted from CommutatorSelect, RelativeSelect, CylinderDirect CylinderParity and CylinderSquares.
Adapted from OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
License in ../../external-comparison/original/lean/LICENSE.
-/
namespace FieldTarget.PrimePairs.OrbitSelector

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

open private clear_at_iff from FixedDottieTwoGrid
open scoped ComplexConjugate

/-- The two inputs at the analytic-to-finite transition are replaceable.
The prescribed family can be a relative layer. -/
structure Method : Prop where
  spread :
    ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
      Gaussian.Explicit w r →
      (∀ g, r g 1 = 1 / (d : ℂ)) →
      (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
      (∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re) →
      (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
      ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
        ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
          let m := b ^ J
          ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g)
  round : RoundStatement

variable (D : Method)
include D

section Selection
variable {K : Type} [Field K] [NumberField K]

/-- Every sufficiently late power of q carries a witness, with a fixed
direction and the same exponent J on the entire geometric sequence. -/
theorem powers (q : ℕ) (hq : 1 < q) (P : ScaleParams) (g : Gal(K/ℚ))
    {r : ℂ → ℂ} (hr : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hs : ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b ^ P.J) P.c H ∧
      Smoothed b (b ^ P.J) q H (Module.finrank ℚ K) (primeWeight g)) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Scale q P, s.b = q^n ∧ s.u = n*P.J ∧ s.Excess g⁻¹ := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [hp.eventually (eventually_ge_atTop 2), hp.eventually hs,
    hp.eventually (D.round q P.J hq P.J_large)] with n hb h ht
  obtain ⟨H,hH,hsm⟩ := h
  obtain ⟨L,core,hL,hw⟩ := ht H _ _ hH.subset hr.nonneg hr.le hsm
  refine ⟨⟨q^n,_,n*P.J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩,rfl,rfl,?_⟩
  rwa [Scale.Excess,inv_inv]

variable {k : Type} [Field k] [NumberField k]

/-- A test for a chosen family of Frobenius readings, with repetitions allowed. -/
theorem signal_on_powers {G : Type} [Fintype G] (j : G → Gal(K/ℚ)) {r : G → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight (j g)) (r g) (Module.finrank ℚ K))
    (hsum : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ g : G, ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess (j g)⁻¹ := by
  obtain ⟨g₀, h₀⟩ := hpole
  have hs := D.spread (d := Module.finrank ℚ K)
    (Gaussian.explicit (G := G) (w := fun g => primeWeight (j g)) (r := r) hr)
    (fun g => by rw [(hr g).boundary 1 rfl, ite_eq_left rfl])
    (fun g _ => (hr g).conj) hsum ⟨g₀, ρ, hl, hu, h₀⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨g, c, hc, h⟩ := h q hq
  let P : ScaleParams := ⟨J,hJ,c,hc⟩
  refine ⟨g,P,?_⟩
  have hp := powers D q hq P (j g) (hr g) h
  rw [Scale.large,frequently_comap,frequently_atTop]
  intro b₀
  obtain ⟨n,hn,s,hb,_,hs⟩ :=
    (((tendsto_pow_atTop_atTop_of_one_lt hq).eventually (eventually_ge_atTop b₀)).and hp).exists
  exact ⟨_,hn,s,hb,hs⟩

variable [IsGalois ℚ K]

/-- The arbitrary embedded base is kept fixed throughout the selection. -/
theorem forced (i : k →+* K) (h : DedekindZetaRH k) (ha : FrobAnalytic K)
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
  apply signal_on_powers D (fun g : Layer i => g.val) (r := fun g => r g.val)
    (fun g => hr _) _ hl hu _ q hq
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
    forced D j hk (PaintedTower.analytic L) hf hl hu hz q hq.one_lt
  apply often
  filter_upwards [cap A] with s hs he
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at he
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (he t ht)

theorem lift_layer {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,cap⟩ := RelativeGrid.cap_of_comparison j (chebotarev L (PaintedTower.analytic L))
  exact lift_of_exact D L j hk hq ((RelativeGrid.exactCap_iff j q).mpr cap)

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
  obtain ⟨g,A,often⟩ := signal_on_powers D (fun g : Gal(ℚ/ℚ) => g) hr hreal hl hu hp Q.q Q.prime_q.one_lt
  exact often ((CylinderComparison.no_excess ℚ (Primes.chebotarev ℚ (PaintedTower.analytic ℚ)) Q hq.le A).mono fun _ h => h g⁻¹)

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer D CommutatorField (algebraMap ℚ CommutatorField) (rational D)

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
  have hk := lower D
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
    obtain ⟨g,P,often⟩ := signal_on_powers D (fun g : Layer lowerInclusion => g.val)
      (r := fun g => r g.val) (fun _ => hr _) hreal (disk_strip hz).1 (disk_strip hz).2
      hp q hq.one_lt
    exact prevent g P often
  · intro f hf z hl hu _ hz
    obtain ⟨g,P,often⟩ := forced D lowerInclusion hk ha hf hl hu hz q hq.one_lt
    exact prevent g P often

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨q,hq,bound⟩ := CylinderERH.estimate
  have h : CylinderCertified.One q := by
    intro A
    filter_upwards [bound A] with s hs
    obtain ⟨t,ht,hb⟩ := hs
    let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
    exact ⟨t,ht,P,hb P⟩
  obtain ⟨grid,out⟩ := checks D hq h
  exact CylinderCertified.of_checks Upper grid out

theorem strip (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact lift_layer D L (upperEmbedding L root incl).toRingHom (upper D)

theorem conclusion : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip D F _ (continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (CylinderDirect.boundary F hf hu hz).elim

end FieldTarget.PrimePairs.OrbitSelector

#print axioms FieldTarget.PrimePairs.OrbitSelector.powers
#print axioms FieldTarget.PrimePairs.OrbitSelector.signal_on_powers
#print axioms FieldTarget.PrimePairs.OrbitSelector.forced
#print axioms FieldTarget.PrimePairs.OrbitSelector.lift_of_exact
#print axioms FieldTarget.PrimePairs.OrbitSelector.lift_layer
#print axioms FieldTarget.PrimePairs.OrbitSelector.rational
#print axioms FieldTarget.PrimePairs.OrbitSelector.lower
#print axioms FieldTarget.PrimePairs.OrbitSelector.checks
#print axioms FieldTarget.PrimePairs.OrbitSelector.upper
#print axioms FieldTarget.PrimePairs.OrbitSelector.strip
#print axioms FieldTarget.PrimePairs.OrbitSelector.conclusion
