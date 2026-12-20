import PairGapOrbit
import PairGapCut

/-!
One real number per dyadic cutoff. The formula uses only the gamma and
discriminant terms, prime ideal powers and finite arithmetic. Neither the
test nor its cutoff is chosen from the zeros.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open NewtonReview.SquareTest NewtonReview.SquareTest.PrimeExpansion
open NewtonReview.SquareTest.SpectralReview
open Filter Topology ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K]

/-- Every occurrence of the ladder in this reading uses the same
logarithmic cutoff n log 2. The next reading uses a fresh cutoff. -/
def reading (n : ℕ) : ℝ := pair (dyadic K n) n 0 0

theorem displacement :
    Tendsto (fun n => (reading K n - full (mass K) (site K) n)/scale^n)
      atTop (𝓝 0) := by
  have h := error_limit (difference_bound K) (dyadic_error K)
  simp_rw [pair_eq_full (realizes K)] at h
  exact h

theorem field_iff :
    DedekindZetaRH K ↔ ∃ᶠ n in atTop, reading K (n+1) ≤ reading K n := by
  obtain ⟨b,d⟩ := field_data K
  exact (site_real_iff K).symm.trans
    (finite_criterion d (realizes K) (difference_bound K) (dyadic_error K))

theorem eventually_falls (h : DedekindZetaRH K) :
    ∀ᶠ n in atTop, reading K (n+1) < reading K n := by
  obtain ⟨b,d⟩ := field_data K
  have hz := (site_real_iff K).mpr h
  obtain ⟨hm,hn,hp⟩ := d.real_case hz
  exact decrease (real_lower d.disk d.summable hz hm hn hp) (displacement K)

theorem eventually_rises (h : ¬ DedekindZetaRH K) :
    ∀ᶠ n in atTop, reading K n < reading K (n+1) := by
  simpa only [not_frequently, not_le] using mt (field_iff K).mpr h

theorem field_iff_falls :
    DedekindZetaRH K ↔ ∀ᶠ n in atTop, reading K (n+1) < reading K n :=
  ⟨eventually_falls K, fun h => (field_iff K).mpr
    ((h.mono fun _ hn => hn.le).frequently)⟩

theorem statement_iff :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L],
        ∃ᶠ n in atTop, reading L (n+1) ≤ reading L n :=
  ⟨fun h L _ _ => (field_iff L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff L).mpr (h L))⟩

#print axioms field_iff
#print axioms field_iff_falls
#print axioms eventually_rises
#print axioms statement_iff

end FieldTarget.CylinderThesis.PairGap
