import CylinderDirect
import DyadicSign
import SquareRound

/-! Adapted from CommutatorSelect, RelativeSelect, CylinderDirect and CylinderParity.
Adapted from OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
License in ../../external-comparison/original/lean/LICENSE.
-/
namespace FieldTarget.PrimePairs.CylinderSquares

open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

section Selection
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
        (FieldTarget.SquareRound.rounded q P.J hq P.J_large)).exists
  obtain ⟨L, core, hL, hex⟩ := hround H _ _ hH.subset hr.nonneg hr.le hsm
  refine ⟨_, h₀, ⟨_, _, t * P.J, h₂, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, ?_⟩
  rwa [Scale.Excess, inv_inv]

variable {k : Type} [Field k] [NumberField k]

/-- A test for a chosen family of Frobenius readings, with repetitions allowed. -/
theorem square_signal {G : Type} [Fintype G] (j : G → Gal(K/ℚ)) {r : G → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight (j g)) (r g) (Module.finrank ℚ K))
    (hsum : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ g : G, ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess (j g)⁻¹ := by
  obtain ⟨g₀, h₀⟩ := hpole
  have hs := PositiveSelection.selects (d := Module.finrank ℚ K)
    (Gaussian.explicit (G := G) (w := fun g => primeWeight (j g)) (r := r) hr)
    (fun g => by rw [(hr g).boundary 1 rfl, ite_eq_left rfl])
    (fun g _ => (hr g).conj) hsum ⟨g₀, ρ, hl, hu, h₀⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨g, c, hc, h⟩ := h q hq
  exact ⟨g, ⟨J, hJ, c, hc⟩, frequently_of_smoothed q hq _ _ (hr g) h⟩

variable [IsGalois ℚ K]

/-- The arbitrary embedded base is kept fixed throughout the selection. -/
theorem square_relative_excess (i : k →+* K) (h : DedekindZetaRH k) (ha : FrobAnalytic K)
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
  apply square_signal (fun g : Layer i => g.val) (r := fun g => r g.val)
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
    square_relative_excess j hk (PaintedTower.analytic L) hf hl hu hz q hq.one_lt
  apply often
  filter_upwards [cap A] with s hs he
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at he
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (he t ht)

theorem lift_layer {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,cap⟩ := RelativeGrid.cap_of_comparison j (chebotarev L (PaintedTower.analytic L))
  exact lift_of_exact L j hk hq ((RelativeGrid.exactCap_iff j q).mpr cap)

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
  obtain ⟨g,A,often⟩ := square_signal (fun g : Gal(ℚ/ℚ) => g) hr hreal hl hu hp Q.q Q.prime_q.one_lt
  exact often ((CylinderComparison.no_excess ℚ (Primes.chebotarev ℚ (PaintedTower.analytic ℚ)) Q hq.le A).mono fun _ h => h g⁻¹)

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer CommutatorField (algebraMap ℚ CommutatorField) rational

theorem upper_of_one {q : ℕ} (hq : q.Prime)
    (h : ∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
      ∃ t ∈ s.H.carrier, ∃ P : PlaceChoices, CylinderERH.Small P s t) :
    DedekindZetaRH Upper := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨g,A,often⟩ := square_relative_excess lowerInclusion lower
    (PaintedTower.analytic Upper) hf hl hu hz q hq.one_lt
  apply often
  filter_upwards [h A] with s hs he
  obtain ⟨t,ht,P,hsmall⟩ := hs
  exact (CylinderERH.reverse P s g).mp he t ht hsmall

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨q,hq,bound⟩ := CylinderERH.estimate
  apply upper_of_one hq
  intro A
  filter_upwards [bound A] with s hs
  obtain ⟨t,ht,hb⟩ := hs
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact ⟨t,ht,P,hb P⟩

theorem strip (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact lift_layer L (upperEmbedding L root incl).toRingHom upper

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip F _ (continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (CylinderDirect.boundary F hf hu hz).elim

end FieldTarget.PrimePairs.CylinderSquares

#print axioms FieldTarget.PrimePairs.CylinderSquares.square_signal
#print axioms FieldTarget.PrimePairs.CylinderSquares.square_relative_excess
#print axioms FieldTarget.PrimePairs.CylinderSquares.lift_of_exact
#print axioms FieldTarget.PrimePairs.CylinderSquares.lift_layer
#print axioms FieldTarget.PrimePairs.CylinderSquares.rational
#print axioms FieldTarget.PrimePairs.CylinderSquares.lower
#print axioms FieldTarget.PrimePairs.CylinderSquares.upper_of_one
#print axioms FieldTarget.PrimePairs.CylinderSquares.upper
#print axioms FieldTarget.PrimePairs.CylinderSquares.strip
#print axioms FieldTarget.PrimePairs.CylinderSquares.supplied_erh
