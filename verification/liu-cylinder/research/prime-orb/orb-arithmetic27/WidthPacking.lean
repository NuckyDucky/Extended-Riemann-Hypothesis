import WidthCollision
import WidthMillion

/-! ## Packing radii on the ordinary prime line -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open MeasureTheory
open scoped ENNReal
variable {A B : Set ℝ} {l r : ℝ}

variable {P : Finset Nat.Primes} {ρ L U : ℝ}

/-- Min spacing without ordering the primes. Pack half-open real intervals
starting at each sample into a single slightly longer interval. -/
lemma gap_packing (h : Separates P ρ) (nn : 0 ≤ ρ) (pos : 0 ≤ L) (le : L ≤ U)
    (locate : ∀ p ∈ P, L ≤ (p.val:ℝ) ∧ (p.val:ℝ) ≤ U) :
    ((P.card:ℝ)-1)*(2*ρ*L) ≤ U-L := by
  let d := 2*ρ*L
  have dn : 0 ≤ d := by unfold d; positivity
  let B (p : Nat.Primes) := Set.Ico (p.val:ℝ) (p.val+d)
  have dis : (P : Set Nat.Primes).PairwiseDisjoint B := by
    intro p hp t ht ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have low : d ≤ ρ*((p.val:ℝ)+t.val) := by
      rw [show d = ρ*(L+L) by unfold d;ring]
      exact mul_le_mul_of_nonneg_left (add_le_add (locate _ hp).1 (locate _ ht).1) nn
    apply (low.trans_lt (h.gap hp ht ne)).not_ge
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have sub : (⋃ p ∈ P, B p) ⊆ Set.Ico L (U+d) := by
    apply Set.iUnion₂_subset
    intro p hp x hx
    exact ⟨(locate p hp).1.trans hx.1,hx.2.trans_le (add_le_add_left (locate p hp).2 _)⟩
  have bound := measure_mono (μ:=volume) sub
  rw [measure_biUnion_finset dis (fun p _ => measurableSet_Ico),Real.volume_Ico] at bound
  simp only [B,Real.volume_Ico,add_sub_cancel_left,sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at bound
  have v := (ENNReal.ofReal_le_ofReal_iff (by linarith only [dn,le] : 0 ≤ U+d-L)).mp bound
  change ((P.card:ℝ)-1)*d ≤ _
  linarith only [v]

/-- Top half of the input prime range. -/
def upperHalf (s : Scale q sa) := (span s).filter (fun p => s.b*s.X/2 < (p.val:ℝ))

theorem packed (h : Separates (span s) ρ) (nn : 0 ≤ ρ) :
    (((upperHalf s).card:ℝ)-1)*ρ ≤ 1/2 := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have u := mul_pos b s.X_pos
  have smaller : Separates (upperHalf s) ρ := by
    rw [separates_iff]
    exact fun _ hp _ ht => h.gap (mem_filter.mp hp).1 (mem_filter.mp ht).1
  have a := gap_packing (L:=s.b*s.X/2) (U:=s.b*s.X) smaller nn (by positivity)
    (by linarith only [u]) (fun p hp => ⟨(mem_filter.mp hp).2.le,
      ((mem_span s).mp (mem_filter.mp hp).1).2.le⟩)
  apply le_of_mul_le_mul_right _ u
  linarith only [a]

#print axioms gap_packing
#print axioms packed
end OrbArithmetic.Peak
