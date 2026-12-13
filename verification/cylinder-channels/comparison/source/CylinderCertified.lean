import CylinderDirect

/-!
# ERH with the finite Dottie checker retained

The two inputs to the disk argument are separate. The finite records
control the covered region. The complementary region uses the same prime
inequality at the proposed zero itself. This implication does not use an
auxiliary wide zero-free strip. All finite boxes are returned explicitly.
-/
namespace FieldTarget.PrimePairs.CylinderCertified

open Filter NumberField Metric ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open RelativeSelector FixedDottieMesh TurnReading
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

def Records (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ B : ℚ, twoCap F ≤ B → ∀ N H : ℕ,
    ∃ (t : ℕ) (D : GridData N H t), Measured F t t D ∧ checkGrid N H t t t B D = true

def Outside (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ ⦃f : ℂ → ℂ⦄, IsContinuation F f → ∀ ⦃z : ℂ⦄, 1/2 < z.re → z.re < 1 →
    ¬ (z.re ≤ 1/2 + 16/33 ∧ 0 ≤ z.im) → f z ≠ 0

/-- Soundness of finite measurements inside the grid and point tests outside. -/
theorem of_checks (F : Type) [Field F] [NumberField F]
    (boxes : Records F) (out : Outside F) : DedekindZetaRH F := by
  apply RelativeERH.from_right
  intro f hf z hl hu
  by_cases hc : z.re ≤ 1/2 + 16/33 ∧ 0 ≤ z.im
  · obtain ⟨N,hN⟩ := eventually_clear (sub_pos.mpr hl)
    obtain ⟨H,hH⟩ := exists_nat_gt z.im
    obtain ⟨b,hb⟩ := exists_nat_gt (twoCap F)
    have hB : twoCap F ≤ ((b : ℚ) : ℝ) := by simpa using hb.le
    obtain ⟨t,D,ha,hp⟩ := boxes b hB N H
    have hclear := checked_grid_sound F b hB ha hp
    have hn := zero_free_rectangle F hclear (w := z) (by linarith only [hN N le_rfl])
      hc.1 hc.2 hH.le
    have h1 : z ≠ 1 := by rintro rfl; simp at hu
    rw [continuation_eq_off_one (mixedThetaContinuation_isDedekind F)
      (continuation_dedekind hf) h1] at hn
    exact fun hz => hn ((meromorphicZeta_zero_iff h1).mpr hz)
  · exact out hf hl hu hc

/-- A bounded signed matrix for a single painting per scale is enough.
The painting as well as the dilation may vary with the scale. -/
def One (q : ℕ) : Prop :=
  ∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
    ∃ t ∈ s.H.carrier, ∃ P : PlaceChoices, CylinderERH.Small P s t

theorem checks_of_one {q : ℕ} (hq : q.Prime) (h : One q)
    (hk : DedekindZetaRH CommutatorField) :
    Records Upper ∧ Outside Upper := by
  have cap : RelativeGrid.Cap lowerInclusion q := by
    apply (RelativeGrid.cap_iff lowerInclusion q).mpr
    intro A
    filter_upwards [h A] with s hs g he
    obtain ⟨t,ht,P,hsmall⟩ := hs
    exact (CylinderERH.reverse P s g).mp he t ht hsmall
  constructor
  · intro B hB N H
    exact RelativeGrid.records lowerInclusion hq cap (PaintedTower.analytic Upper) hk B hB N H
  · intro f hf z hl hu _ hz
    obtain ⟨g,A,often⟩ := relative_excess lowerInclusion hk (PaintedTower.analytic Upper)
      hf hl hu hz q hq.one_lt
    exact often (((RelativeGrid.cap_iff lowerInclusion q).mp cap A).mono fun _ hs => hs g)

theorem upper_checks : Records Upper ∧ Outside Upper := by
  obtain ⟨q,hq,bound⟩ := CylinderERH.estimate
  refine checks_of_one hq ?_ CylinderDirect.lower
  intro A
  filter_upwards [bound A] with s hs
  obtain ⟨t,ht,hb⟩ := hs
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact ⟨t,ht,P,hb P⟩

theorem upper : DedekindZetaRH Upper :=
  of_checks Upper upper_checks.1 upper_checks.2

theorem strip (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ root incl
  exact CylinderDirect.lift_layer L (upperEmbedding L root incl).toRingHom upper

/-- This also supplies measured certificates for arbitrary number fields. -/
theorem all_records (F : Type) [Field F] [NumberField F] : Records F :=
  fun B hB N H => (clear_iff_checked_grid F B hB N H).mp (clear_of_rh F (strip F) N H)

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip F _ (continuation_dedekind hf) z hp hu ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (CylinderDirect.boundary F hf hu hz).elim

theorem entire : ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  supplied_erh

end FieldTarget.PrimePairs.CylinderCertified

#print axioms FieldTarget.PrimePairs.CylinderCertified.of_checks
#print axioms FieldTarget.PrimePairs.CylinderCertified.checks_of_one
#print axioms FieldTarget.PrimePairs.CylinderCertified.upper_checks
#print axioms FieldTarget.PrimePairs.CylinderCertified.upper
#print axioms FieldTarget.PrimePairs.CylinderCertified.strip
#print axioms FieldTarget.PrimePairs.CylinderCertified.all_records
#print axioms FieldTarget.PrimePairs.CylinderCertified.supplied_erh
#print axioms FieldTarget.PrimePairs.CylinderCertified.entire
