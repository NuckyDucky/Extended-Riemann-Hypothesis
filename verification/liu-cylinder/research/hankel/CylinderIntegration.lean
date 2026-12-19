import DottieSpectrumCutoff
import OrientedResidual

/-!
# Joint arithmetic and geometric readings

The mask may depend on the entire row at the stage being tested.
The value read on an individual row may change with that choice.
Every lower bound on the whole coefficient box is invariant.
-/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter MeasureTheory ArtinPrimitiveRootsConjecture NumberField
open NewtonReview.SquareTest NewtonReview.SquareTest.PrimeExpansion
open PaintBlock.Motion.Turn Oriented

/-- Coefficient bounds stated on all indices are convenient for zero padding. -/
def fits {n : ℕ} (H : ℕ) (q : Row n) : Prop := ∀ i, |vector q i| ≤ (H:ℝ)

variable (K : Type) [Field K] [NumberField K]

/-- The excess in the quaternion test, divided by two. -/
def excess {n : ℕ} (m : ℕ → Bool) (q : Row n) : ℝ :=
  |signedK K m q| - (negScalar K m q - signedK K m q)/2

theorem excess_eq {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    excess K m q = -min (Gap K (coefficients q) n)
      (Gap K (coefficients (reflect m q)) n) := by
  unfold excess
  linarith only [signed_lower_gap K m q]

/-- The same threshold works for all visible rows, even if the mask is
chosen separately for each row. The assertion holds at each finite index. -/
theorem envelope_iff (n H : ℕ) (pick : Row n → ℕ → Bool) (E : ℝ) :
    (∀ q : Row n, fits H q → excess K (pick q) q ≤ E) ↔
      ∀ q : Row n, fits H q → -E ≤ Gap K (coefficients q) n := by
  constructor
  · intro h q hq
    have hh := h q hq
    rw [excess_eq, neg_le] at hh
    exact (le_min_iff.mp hh).1
  · intro h q hq
    rw [excess_eq, neg_le, le_min_iff]
    refine ⟨h q hq,h _ ?_⟩
    intro i
    rw [abs_reflect]
    exact hq i

theorem joint_success (h : DedekindZetaRH K) (B : ℕ → ℕ) (b : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j : ℕ in atTop,
      (∀ pick, Test K j pick) ∧ GramAt K B j ∧
        ∀ C > A, RecoveryJet.sites K b C j = ∅ := by
  obtain ⟨A,hA,he⟩ := common_success K h B b
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with j hj
  refine ⟨fun pick => (pass_iff_test K j pick).mp hj.1,hj.2.1,?_⟩
  intro C hc
  rw [RecoveryJet.sites_eq K b (hA.trans_lt hc),hj.2.2 C hc]

/-- One fixed polynomial has excessive signed readings for every mask.
Choose a sufficiently large box and then a strength. The Newton list and
the local recovery-area test fail at those same late indices. -/
theorem joint_failure (h : ¬ DedekindZetaRH K) (B : ℕ → ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ N : ℕ, ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧
      ∃ b₀ : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ b ≥ b₀, ∀ C > A, ∀ᶠ j : ℕ in atTop,
        (∃ q : Row j, coefficients q = z ∧ ∀ m, M < excess K m q) ∧
        ¬GramAt K B j ∧ ENNReal.ofReal (Real.pi/(16*C^2)) <
          volume (RecoveryJet.sites K b C j) := by
  obtain ⟨N,z,hz,b₀,A,ha,hb⟩ := common_failure K h B hM
  refine ⟨N,z,hz,b₀,A,ha,?_⟩
  intro b h₀ C hc
  filter_upwards [hb b h₀ C hc] with j hj
  obtain ⟨⟨q,hq⟩,hg,_,hr,hv⟩ := hj
  rw [RecoveryJet.sites_eq K b (ha.trans hc)]
  refine ⟨⟨q,hq,?_⟩,hr,hv⟩
  intro m
  rw [excess_eq,hq,lt_neg]
  exact (min_le_left _ _).trans_lt hg

/-- The lower-strip test of the corrected Dottie unit spectrum reads the
rational field. The full field statement has a separate quantifier over K. -/
theorem quarter_iff_oriented (pick : ∀ n, Row n → ℕ → Bool) :
    DottieSpectrum.Quarter ↔ ∃ᶠ n : ℕ in atTop, Test ℚ n (pick n) :=
  DottieSpectrum.quarter_iff_field.trans (field_iff_test ℚ pick)

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.envelope_iff
#print axioms FieldTarget.CylinderThesis.joint_success
#print axioms FieldTarget.CylinderThesis.joint_failure
#print axioms FieldTarget.CylinderThesis.quarter_iff_oriented
