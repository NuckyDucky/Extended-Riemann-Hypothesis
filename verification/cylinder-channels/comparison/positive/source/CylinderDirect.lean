import CylinderERH

/-!
# ERH with one Frobenius argument up to and including the boundary

A putative zero is tested on the prescribed Dottie mesh where it is
covered. Elsewhere the relative selector applies at the point itself.
On and beyond Re(s)=1 the prime series already give the residues required
by the same Frobenius identity. At the pole use the normalization at one.
-/
namespace FieldTarget.PrimePairs.CylinderDirect

open Filter NumberField Metric ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private residue_sum_zero_iff from CommutatorSelect
open scoped Classical

/-- At the boundary the residue sum vanishes term by term, except at the pole. -/
theorem boundary (F : Type) [Field F] [NumberField F] {f : ℂ → ℂ}
    (hf : IsContinuation F f) {z : ℂ} (hz : 1 ≤ z.re) : f z ≠ 0 := by
  by_cases h : z = 1
  · exact h.symm ▸ hf.one_ne_zero
  let K := RationalNormalClosure F
  let i : F →+* K := algebraMap F K
  let := Fintype.ofFinite Gal(K/ℚ)
  choose r hr using PaintedTower.analytic K
  have hr0 (g : Gal(K/ℚ)) : r g z = 0 := by
    rcases hz.eq_or_lt with he|hl
    · rw [(hr g).boundary z he.symm, ite_eq_right h]
    obtain ⟨_,_,hs⟩ := (hr g).hasResidues
    exact (hs z hl).1
  have hs := (residue_sum_zero_iff hr i hf (z := z) (by linarith)).mp (by simp [hr0])
  exact fun hzero => hs ((meromorphicZeta_zero_iff h).mpr hzero)

/-- Every field lift is tested through a fixed integral multiplicity
at each scale. The actual direction can depend on the proposed zero. -/
theorem lift_of_exact {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) {q : ℕ} (hq : q.Prime)
    (cap : RelativeGrid.ExactCap j q) : DedekindZetaRH L := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨g,A,often⟩ :=
    relative_excess j hk (PaintedTower.analytic L) hf hl hu hz q hq.one_lt
  apply often
  filter_upwards [cap A] with s hs he
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at he
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (he t ht)

theorem lift_layer {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,cap⟩ := RelativeGrid.cap_of_comparison j (FieldTarget.OrbitFrob.chebotarev L (PaintedTower.analytic L))
  exact lift_of_exact L j hk hq ((RelativeGrid.exactCap_iff j q).mpr cap)

theorem lower : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer CommutatorField (algebraMap ℚ CommutatorField) RelativeERH.rational

/-- A zero anywhere on the right forces a large signed determinant.
The implication needs no estimate on the upper-field primes. -/
theorem forced (hk : DedekindZetaRH CommutatorField)
    {f : ℂ → ℂ} (hf : IsContinuation Upper f) {z : ℂ}
    (hl : 1/2 < z.re) (hu : z.re < 1) (hz : f z = 0) (q : ℕ) (hq : 1 < q) :
    ∃ A : ScaleParams, ∃ᶠ s in Scale.large q A,
      ∀ (P : PlaceChoices) (t : ℝ), t ∈ s.H.carrier → ¬ CylinderERH.Small P s t := by
  by_cases covered : z.re ≤ 1/2 + 16/33 ∧ 0 ≤ z.im
  · obtain ⟨N,hN⟩ := eventually_clear (sub_pos.mpr hl)
    obtain ⟨H,hH⟩ := exists_nat_gt z.im
    obtain ⟨a,_,ha⟩ := covers (N := N) (H := H) (w := z)
      (by linarith only [hN N le_rfl]) covered.1 covered.2 hH.le
    have hmem : z ∈ closedBall (point a) (size a) := ball_subset_closedBall (inside ha)
    have hmiss : ¬ TwoPass Upper a := fun hp =>
      order_detects hf hz ((twoPass_iff_orders hf a).mp hp z hmem)
    obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
    have hpass : TwoPass CommutatorField a := (twoPass_iff_orders hF a).mpr
      (fun _ hw => base_order_zero hF hk (disk_strip hw).1 (disk_strip hw).2)
    have hreal : ∀ x : ℝ, 1/2 < x → x < 1 →
        (orderPerDegree CommutatorField F x).re ≤ (orderPerDegree Upper f x).re := by
      intro x hx hx'
      rw [base_order_zero hF hk (z := ↑x) hx hx',Complex.zero_re]
      exact order_nonneg hf hx'
    obtain ⟨A,often⟩ := PaintedTower.failure_of_disk (PaintedTower.analytic Upper)
      hf hF hreal hpass hmiss q hq
    refine ⟨A,often.mono fun s hs P t ht hb => ?_⟩
    obtain ⟨n,h⟩ := (CylinderERH.small_iff P s ht).mp hb
    exact hs P t ht n h
  · obtain ⟨g,A,often⟩ := relative_excess lowerInclusion hk
      (PaintedTower.analytic Upper) hf hl hu hz q hq
    exact ⟨A,often.mono fun s hs P => (CylinderERH.reverse P s g).mp hs⟩

theorem upper_of_bound {q : ℕ} (hq : q.Prime) (cap : CylinderERH.Bound q) :
    DedekindZetaRH Upper := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨A,often⟩ := forced lower hf hl hu hz q hq.one_lt
  apply often
  filter_upwards [cap A] with s hs hbad
  obtain ⟨t,ht,h⟩ := hs
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact hbad P t ht (h P)

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨q,hq,h⟩ := CylinderERH.estimate
  exact upper_of_bound hq h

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
  · exact (boundary F hf hu hz).elim

theorem entire : ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  supplied_erh

end FieldTarget.PrimePairs.CylinderDirect

#print axioms FieldTarget.PrimePairs.CylinderDirect.boundary
#print axioms FieldTarget.PrimePairs.CylinderDirect.lift_of_exact
#print axioms FieldTarget.PrimePairs.CylinderDirect.lift_layer
#print axioms FieldTarget.PrimePairs.CylinderDirect.lower
#print axioms FieldTarget.PrimePairs.CylinderDirect.forced
#print axioms FieldTarget.PrimePairs.CylinderDirect.upper_of_bound
#print axioms FieldTarget.PrimePairs.CylinderDirect.upper
#print axioms FieldTarget.PrimePairs.CylinderDirect.strip
#print axioms FieldTarget.PrimePairs.CylinderDirect.supplied_erh
#print axioms FieldTarget.PrimePairs.CylinderDirect.entire
