import SquarePrimeBump
import SquareSingle

/-!
Finite integer polynomials and the box criterion for one number field.
The index shared below is a test index. Each measurement keeps its own units.
No estimate of the required threshold is assumed or deduced.
-/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter Topology NumberField ArtinPrimitiveRootsConjecture MeasureTheory Finset
open AreaReview AreaReview.Scale PaintBlock.Motion PaintBlock.Motion.Turn
open NewtonReview.SquareTest NewtonReview.SquareTest.PrimeExpansion
open NewtonReview.SquareTest.PoleShift NewtonReview.SquareTest.EndpointReview

variable (K : Type) [Field K] [NumberField K]

def Region : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
    ∃ᶠ j : ℕ in atTop, volume (recovering K n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2))

theorem empty_of_field (h : DedekindZetaRH K) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j : ℕ in atTop, ∀ C > A, recovering K n C j = ∅ := by
  obtain ⟨A,hA,hu⟩ := uniform_slopes K h n
  refine ⟨A,hA,?_⟩
  filter_upwards [hu] with j hj C hC
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hb,_,hs⟩ := (recovering_iff K n (hA.trans_lt hC) j w).mp hw
  linarith only [(abs_le.mp (hj w hb)).1, hC, hs]

def Forced : Prop :=
  ∃ N : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ n ≥ N, ∀ C > A, ∀ᶠ j : ℕ in atTop,
    ENNReal.ofReal (Real.pi/(16*C^2)) < volume (recovering K n C j)

theorem forced_of_failure (h : ¬ DedekindZetaRH K) : Forced K := by
  have hd := mixedThetaEntireReading_differentiable K
  rw [field_iff_sparse, sparse_iff hd.differentiableOn, thin_iff hd.differentiableOn] at h
  push Not at h
  obtain ⟨s,hs,hz⟩ := h
  obtain ⟨m,hm,ho,_⟩ := entire_order K hs hz
  exact forced_recovery K hs hm ho

theorem field_iff_region : DedekindZetaRH K ↔ Region K := by
  constructor
  · intro h N
    obtain ⟨A,_,he⟩ := empty_of_field K h N
    let C := max ((N:ℝ)+1) (A+1)
    refine ⟨N,le_rfl,C,le_max_left _ _,he.frequently.mono fun j hj => ?_⟩
    have hC : A < C := lt_of_lt_of_le (by linarith : A < A+1) (le_max_right _ _)
    rw [hj C hC,measure_empty]
    exact bot_le
  · intro h
    by_contra hn
    obtain ⟨N,A,_,hA⟩ := forced_of_failure K hn
    obtain ⟨J,hJ⟩ := exists_nat_gt A
    obtain ⟨n,hn,C,hC,hj⟩ := h (max N J)
    have hl : (J : ℝ) ≤ ↑(max N J) := Nat.cast_le.mpr (le_max_right _ _)
    obtain ⟨j,hsmall,hbig⟩ := (hj.and_eventually
      (hA n ((le_max_left _ _).trans hn) C (by linarith only [hl,hJ,hC]))).exists
    exact hbig.not_ge hsmall

def GramAt (B : ℕ → ℕ) (j : ℕ) : Prop :=
  Newton.GramLists K B (Newton.center j) (Newton.radius j)

theorem field_iff_rows (B : ℕ → ℕ) :
    DedekindZetaRH K ↔ ∃ᶠ j : ℕ in atTop, GramAt K B j := by
  rw [Newton.field_iff_finite K B]
  exact ⟨fun h => h.mono fun j =>
      (Newton.lists_iff_gram K B (Newton.geometry j).1 (Newton.geometry j).2.1).mp,
    fun h => h.mono fun j =>
      (Newton.lists_iff_gram K B (Newton.geometry j).1 (Newton.geometry j).2.1).mpr⟩

theorem rows_of_field (h : DedekindZetaRH K) (B : ℕ → ℕ) (j : ℕ) : GramAt K B j := by
  obtain ⟨F,hf,hm,hz⟩ := (PaintBlock.entire_iff_field K).mpr h
  obtain ⟨ha,hR,_,he⟩ := Newton.geometry j
  apply (Newton.lists_iff_gram K B ha hR).mp
  apply Newton.lists_of_closed K B hf hm ha hR (by linarith)
  intro s hs h0
  have ht := Newton.inside j hs
  exact ht.ne' (hz s (by linarith) h0)

theorem rows_iff_region (B : ℕ → ℕ) :
    (∃ᶠ j : ℕ in atTop, GramAt K B j) ↔ Region K :=
  (field_iff_rows K B).symm.trans (field_iff_region K)

theorem leading_iff_region : (∀ n, 0 < delta K n) ↔ Region K :=
  (field_iff_leading K).symm.trans (field_iff_region K)

theorem prime_iff_region : uniformFloor K 1 ↔ Region K :=
  (field_iff_unit_floor K).symm.trans (field_iff_region K)

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.rows_iff_region
#print axioms FieldTarget.CylinderThesis.leading_iff_region
#print axioms FieldTarget.CylinderThesis.prime_iff_region
