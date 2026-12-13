import RootedChannel

/-!
# From the corrected root sum to the full family

The first zero detector uses the corrected rational root spectrum.
Each higher detector uses the normalized quotient and its actual order
in the same variable. The turn detector also goes through the painted
matrix bound and the certified two-moment disks. The final change of
variable gives the standard all-field statement.

Based on AxisSparse and the OpenAI continuation and scale interfaces,
OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
namespace FieldTarget.Rooted

open PrimePairs
open PrimePairs.AxisSparse (meet Control DenseAt)
open Filter NumberField ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private clear_at_iff from FixedDottieTwoGrid
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ} {s : ℂ}

theorem field_zero (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ)
    (hs : 0 < s.re) : field K f s = 0 ↔ meromorphicZeta f (2*s) = 0 := by
  simp only [field,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,mul_eq_zero,
    (pow_ne_zero _ (SuperZeta.Spectrum.riemannFactor_ne_zero hs)),false_or]

theorem away (hu : s.re < 1/2) : 2*s ≠ 1 := by
  intro he
  have h := twice s
  rw [he,Complex.one_re] at h
  linarith

/-- A nonzero relative order gives a layer direction on the same
core where the strict determinant estimate must hold. -/
theorem lift_of_exact {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) {q : ℕ} (hq : q.Prime)
    (cap : AxisSparse.Exact j q) : DedekindZetaRH L := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨F,hF,_⟩ := existsContinuation k
  have diff : orderPerDegree L f z - orderPerDegree k F z ≠ 0 := by
    rw [base_order_zero hF hk hl hu,sub_zero]
    exact order_detects hf hz
  let := AxisLayer.nonempty j hf hF hl diff
  let := Fintype.ofFinite (Layer j)
  let s := z/2
  have hs : 2*s = z := by dsimp [s]; ring
  have ha : 1/4 < s.re := by rw [show s = z/2 from rfl,half]; linarith
  have hb : s.re < 1/2 := by rw [show s = z/2 from rfl,half]; linarith
  have sign (x : ℝ) (hx : 1/4 < x) (hy : x < 1/2) :
      0 ≤ (relative L k (Fintype.card (Layer j)) f F x).re := by
    have hx' : 1/2 < (2*(x:ℂ)).re := by rw [twice,Complex.ofReal_re]; linarith
    have hy' : (2*(x:ℂ)).re < 1 := by rw [twice,Complex.ofReal_re]; linarith
    have hp : 0 < (x:ℂ).re := by rw [Complex.ofReal_re]; linarith
    rw [relative,relative_order (AxisLayer.degree j) hf hF hp,
      base_order_zero hF hk hx' hy',sub_zero,← Complex.ofReal_natCast,Complex.div_ofReal_re]
    exact div_nonneg (order_nonneg hf hy') (Nat.cast_nonneg _)
  have hit : relative L k (Fintype.card (Layer j)) f F s ≠ 0 := by
    rw [relative,relative_order (AxisLayer.degree j) hf hF (by linarith : 0 < s.re),hs]
    exact div_ne_zero diff (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card (Layer j) : ℂ) ≠ 0)
  obtain ⟨A,often⟩ := force (fun g : Layer j => g.val)
    (layer_reading j hf hF) sign ha hb hit
  obtain ⟨s,⟨g,hg⟩,hs⟩ := meet (often q hq.one_lt) (cap A)
  obtain ⟨t,ht,hm⟩ := hs g
  rw [Scale.Excess, BandExcess, inv_inv] at hg
  exact ((CylinderDet.exact_scale_pass s g.val ht).mp hm).not_ge (hg t ht)

theorem lift_layer (cap : Control)
    {k : Type} [Field k] [NumberField k] (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (j : k →+* L)
    (hk : DedekindZetaRH k) : DedekindZetaRH L := by
  obtain ⟨q,hq,h⟩ := AxisSparse.matrices cap L
  exact lift_of_exact L j hk hq (h j)

theorem root_clear (cap : Control) (hl : 1/4 < s.re) (hu : s.re < 1/2) : roots s ≠ 0 := by
  obtain ⟨q,hq,test⟩ := cap ℚ
  obtain ⟨f,hf,_⟩ := existsContinuation ℚ
  intro hz
  have h0 : 0 < s.re := by linarith
  have hζ : f (2*s) = 0 := (meromorphicZeta_zero_iff (away hu)).mp
    ((field_zero ℚ f h0).mp ((rational_value hf (away hu)).trans hz))
  have hit : -order roots s ≠ 0 := by
    rw [order_roots hf h0]
    exact neg_ne_zero.mpr (order_detects hf hζ)
  have sign (x : ℝ) (hx : 1/4 < x) (hy : x < 1/2) : 0 ≤ (-order roots x).re := by
    have hp : 0 < (x:ℂ).re := by rw [Complex.ofReal_re]; linarith
    have h : meromorphicZeta f (2*(x:ℂ)) ≠ 0 := by
      rw [hf.meromorphicZeta_eq_riemannZeta (away (show (x:ℂ).re < 1/2 from hy))]
      have h' := CylinderDyadic.real_nonzero (x := 2*x) (by linarith) (by linarith)
      push_cast at h'
      exact h'
    have he : orderPerDegree ℚ f (2*(x:ℂ)) = 0 := by
      simp [orderPerDegree,WithTop.untop₀_eq_zero,hf.order_ne_top,
        (hf.meromorphicNFAt _).meromorphicOrderAt_eq_zero_iff,h]
    simp [order_roots hf hp,he]
  obtain ⟨A,often⟩ := single (1 : Gal(ℚ/ℚ)) (rational_reading hf) sign hl hu hit
  obtain ⟨_,he,hc⟩ := meet (often q hq.one_lt) (test A)
  exact hc _ he

theorem rational (cap : Control) : DedekindZetaRH ℚ := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  have ha : 1/4 < (z/2).re := by rw [half]; linarith
  have hb : (z/2).re < 1/2 := by rw [half]; linarith
  apply root_clear cap ha hb
  rw [← rational_value hf (away hb),field_zero ℚ f (by linarith : 0 < (z/2).re),
      show 2*(z/2)=z by ring,meromorphicZeta,hz,zero_div]

theorem lower (cap : Control) : DedekindZetaRH CommutatorField := by
  let : IsAbelianGalois ℚ (base Upper) := commutator_fixedField_isAbelian ℚ Upper
  exact lift_layer cap CommutatorField (algebraMap ℚ CommutatorField) (rational cap)

/-- Fix either turn before seeing the disk, the zero or the scale.
The lower-field order vanishes, so half the relative residue detects
the entire upper-field zero set in the right half of the strip. -/
theorem checks (cap : Control) {q : ℕ} (hq : q.Prime) (h : AxisSparse.One q) :
    CylinderCertified.Records Upper ∧ CylinderCertified.Outside Upper := by
  have prevent (g : Layer lowerInclusion) (P : ScaleParams)
      (often : DenseAt q P (fun s => s.Excess g.val⁻¹)) : False := by
    obtain ⟨s,he,hs⟩ := meet often (h P)
    obtain ⟨t,ht,paint,bound⟩ := hs
    exact (CylinderERH.reverse paint s g).mp he t ht bound
  have hk := lower cap
  obtain ⟨g⟩ := turn_nonempty
  obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
  have stable {f : ℂ → ℂ} (hf : IsContinuation Upper f) {z : ℂ}
      (hl : 1/2 < z.re) (hu : z.re < 1) : orderPerDegree Upper f z = 0 := by
    have hreal (x : ℝ) (hx : 1/4 < x) (hy : x < 1/2) : 0 ≤ (turnResidue f F x).re := by
      have hp : 0 < (x:ℂ).re := by rw [Complex.ofReal_re]; linarith
      have hx' : 1/2 < (2*(x:ℂ)).re := by rw [twice,Complex.ofReal_re]; linarith
      have hy' : (2*(x:ℂ)).re < 1 := by rw [twice,Complex.ofReal_re]; linarith
      rw [turn_formula hf hF hp,base_order_zero hF hk hx' hy',sub_zero,Complex.div_ofNat_re]
      exact div_nonneg (order_nonneg hf hy') (by norm_num)
    by_contra hn
    have ha : 1/4 < (z/2).re := by rw [half]; linarith
    have hb : (z/2).re < 1/2 := by rw [half]; linarith
    have hit : turnResidue f F (z/2) ≠ 0 := by
      rw [turn_formula hf hF (by linarith : 0 < (z/2).re),show 2*(z/2)=z by ring,
        base_order_zero hF hk hl hu,sub_zero]
      exact div_ne_zero hn (by norm_num)
    obtain ⟨P,often⟩ := single g.val (turn_reading g hf hF) hreal ha hb hit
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

theorem upper (cap : Control) : DedekindZetaRH Upper := by
  obtain ⟨q,hq,h⟩ := AxisSparse.cylinder cap
  obtain ⟨grid,out⟩ := checks cap hq h
  exact CylinderCertified.of_checks Upper grid out

theorem strip (cap : Control) (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact lift_layer cap L (upperEmbedding L root incl).toRingHom (upper cap)

/-- The all-field question in the half-scale variable. -/
def Quarter : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] ⦃f : ℂ → ℂ⦄, IsContinuation K f →
    ∀ ⦃s : ℂ⦄, 0 < s.re → s.re < 1/2 → field K f s = 0 → s.re = 1/4

theorem quarter (cap : Control) : Quarter := by
  intro K _ _ f hf s h0 hu hz
  have hp : 0 < (2*s).re := by rw [twice]; linarith
  have ht : (2*s).re < 1 := by rw [twice]; linarith
  have h := strip cap K _ (continuation_dedekind hf) (2*s) hp ht ((field_zero K f h0).mp hz)
  rw [twice] at h
  linarith

theorem contact (h : Quarter) (h0 : 0 < s.re) (hu : s.re < 1/2)
    (hz : roots s = 0) : s.re = 1/4 := by
  obtain ⟨f,hf,_⟩ := existsContinuation ℚ
  exact h ℚ hf h0 hu ((rational_value hf (away hu)).trans hz)

theorem conclusion (h : Quarter) : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have ha : 0 < (z/2).re := by rw [half]; linarith
    have hb : (z/2).re < 1/2 := by rw [half]; linarith
    have hit : field F f (z/2) = 0 := by
      rw [field_zero F f ha,show 2*(z/2)=z by ring,meromorphicZeta,hz,zero_div]
    have hl := h F hf ha hb hit
    rw [half] at hl
    linarith
  · exact (AxisLayer.right hf hu hz).elim

theorem equivalence : Quarter ↔ _root_.ExtendedRiemannHypothesis.Statement := by
  refine ⟨conclusion,?_⟩
  intro h K _ _ f hf s h0 hu hz
  obtain ⟨g,hg,hg',zeros⟩ := h K
  have he : f = g := hf.eq_of_agrees hg hg'
  have hn := (meromorphicZeta_zero_iff (away hu)).mp ((field_zero K f h0).mp hz)
  rw [he] at hn
  have hl := zeros (2*s) (by rw [twice]; linarith) hn
  rw [twice] at hl
  linarith

end FieldTarget.Rooted

#print axioms FieldTarget.Rooted.field_zero
#print axioms FieldTarget.Rooted.away
#print axioms FieldTarget.Rooted.lift_of_exact
#print axioms FieldTarget.Rooted.lift_layer
#print axioms FieldTarget.Rooted.root_clear
#print axioms FieldTarget.Rooted.rational
#print axioms FieldTarget.Rooted.lower
#print axioms FieldTarget.Rooted.checks
#print axioms FieldTarget.Rooted.upper
#print axioms FieldTarget.Rooted.strip
#print axioms FieldTarget.Rooted.Quarter
#print axioms FieldTarget.Rooted.quarter
#print axioms FieldTarget.Rooted.contact
#print axioms FieldTarget.Rooted.conclusion
#print axioms FieldTarget.Rooted.equivalence
