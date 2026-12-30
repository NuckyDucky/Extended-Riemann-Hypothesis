import Energy

/-!
# Nested cylinders

These identities concern finite stopped energies, the composition of successive
segments and a nonnegative series indexed by depth. The analytic estimates on
the L-functions are separate inputs. Complex sums use ℂ as a real inner product space.
-/

noncomputable section
open Filter Finset
open scoped InnerProductSpace
namespace GrandRH.Nesting

section Segments
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Increment, mass, first moment and energy for a segment started at zero. -/
@[ext] structure Segment (E : Type*) where
  d : E
  m : ℝ
  h : E
  e : ℝ

def Segment.cost (A : Segment E) (v : E) : ℝ :=
  A.m * ‖v‖ ^ 2 + 2 * ⟪v, A.h⟫_ℝ + A.e

/-- A is traversed first. B inherits the sum accumulated at the seam. -/
def Segment.append (A B : Segment E) : Segment E where
  d := A.d + B.d
  m := A.m + B.m
  h := A.h + B.h + B.m • A.d
  e := A.e + B.e + 2 * ⟪A.d, B.h⟫_ℝ + B.m * ‖A.d‖ ^ 2

theorem Segment.out_append (A B : Segment E) (v : E) :
    v + (A.append B).d = v + A.d + B.d := (add_assoc _ _ _).symm

theorem Segment.cost_append (A B : Segment E) (v : E) :
    (A.append B).cost v = A.cost v + B.cost (v + A.d) := by
  simp only [cost, append, norm_add_sq_real, inner_add_left, inner_add_right,
    real_inner_smul_right]
  ring

theorem Segment.append_assoc (A B C : Segment E) :
    (A.append B).append C = A.append (B.append C) := by
  apply Segment.ext
  · exact add_assoc _ _ _
  · exact add_assoc _ _ _
  · simp only [append, smul_add, add_smul]
    abel
  · simp only [append, norm_add_sq_real, inner_add_left, inner_add_right,
      real_inner_smul_right]
    ring

/-! ## Stopping the energy at an integer endpoint -/

def weight (j : ℕ) : ℝ := 1 / ((max j 1 : ℕ) : ℝ) ^ 2

def running (S : Finset ℕ) (a : ℕ → E) (j : ℕ) : E :=
  ∑ n ∈ S, if n ≤ j then a n else 0

private theorem expand (S : Finset ℕ) (a : ℕ → E) (j : ℕ) :
    ‖running S a j‖ ^ 2 =
      ∑ n ∈ S, ∑ m ∈ S, DeltaEnergy.contribution ⟪a n, a m⟫_ℝ 1 n m j := by
  rw [← real_inner_self_eq_norm_sq, running, sum_inner]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [inner_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  by_cases hn : n ≤ j <;> by_cases hm : m ≤ j <;>
    simp [DeltaEnergy.contribution, max_le_iff, hn, hm]

/-- The final atom at X has zero weight. The term at j = 0 also vanishes. -/
theorem stopped (S : Finset ℕ) (a : ℕ → E) (X : ℕ) (h : ∀ n ∈ S, n ≤ X) :
    (∑ j ∈ range X, (weight j - weight (j + 1)) * ‖running S a j‖ ^ 2) =
      ∑ n ∈ S, ∑ m ∈ S, (weight (max n m) - weight X) * ⟪a n, a m⟫_ℝ := by
  simp_rw [expand, mul_sum]
  rw [sum_comm (s := range X)]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [sum_comm (s := range X)]
  refine sum_congr rfl fun m hm ↦ ?_
  have t := DeltaEnergy.tail weight n m X ⟪a n, a m⟫_ℝ 1
  have e : DeltaEnergy.contribution ⟪a n, a m⟫_ℝ 1 n m X = ⟪a n, a m⟫_ℝ := by
    rw [DeltaEnergy.contribution, ite_eq_left (max_le (h n hn) (h m hm)), mul_one]
  rw [e] at t
  rw [sub_mul, eq_sub_iff_add_eq]
  exact t

end Segments

/-! ## U k denotes the energy at cutoff 2^(2^k). -/

def layer (U : ℕ → ℝ) (k : ℕ) := U k / 4 ^ k

variable {U : ℕ → ℝ} (hU : ∀ k, 0 ≤ U k)
include hU

theorem summable_of_growth {C : ℝ} (h : ∀ k : ℕ, U k ≤ C * (1 + 2 ^ k)) :
    Summable (layer U) := by
  have a := summable_geometric_of_lt_one (show 0 ≤ (1 : ℝ) / 4 by norm_num) (by norm_num)
  have b := summable_geometric_of_lt_one (show 0 ≤ (1 : ℝ) / 2 by norm_num) (by norm_num)
  refine ((a.add b).mul_left C).of_nonneg_of_le
    (fun k ↦ div_nonneg (hU k) (by positivity)) fun k ↦ ?_
  change U k / 4 ^ k ≤ C * ((1 / 4) ^ k + (1 / 2) ^ k)
  rw [show (1 : ℝ) / 2 = 2 / 4 by norm_num, div_pow, div_pow, one_pow, ← add_div,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h k) (by positivity)

theorem bound_of_summable (h : Summable (layer U)) (k : ℕ) :
    U k ≤ (∑' i, layer U i) * 4 ^ k := by
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)]
  exact h.le_tsum k fun i _ ↦ div_nonneg (hU i) (by positivity)

/-- A single bound valid at arbitrarily large depths suffices. -/
theorem summable_iff_cofinal : Summable (layer U) ↔
    ∃ C : ℝ, ∃ᶠ N : ℕ in atTop, ∑ k ∈ range N, layer U k ≤ C := by
  have hn : ∀ k, 0 ≤ layer U k := fun k ↦ div_nonneg (hU k) (by positivity)
  constructor
  · intro h
    exact ⟨_, (Eventually.of_forall fun N ↦ h.sum_le_tsum (range N) fun k _ ↦ hn k).frequently⟩
  · rintro ⟨C, hc⟩
    refine summable_of_sum_range_le (c := C) hn fun N ↦ ?_
    obtain ⟨M, hm, hnm⟩ := (hc.and_eventually (eventually_ge_atTop N)).exists
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hnm) (fun k _ _ ↦ hn k)).trans hm

#print axioms Segment.out_append
#print axioms Segment.cost_append
#print axioms Segment.append_assoc
#print axioms stopped
#print axioms summable_of_growth
#print axioms bound_of_summable
#print axioms summable_iff_cofinal
end GrandRH.Nesting
