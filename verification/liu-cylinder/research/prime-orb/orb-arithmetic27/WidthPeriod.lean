import WidthInterchange

/-! ## One period is the least length of a cover -/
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

/-- Any measurable cover modulo a positive period pays at least one period in length. -/
theorem period_le {h : ℝ} (hp : 0 < h) (ma : MeasurableSet A)
    (cov : ∀ x : ℝ, ∃ k : ℤ, x+k*h ∈ A) : ENNReal.ofReal h ≤ volume A := by
  let T (k : ℤ) := A ∩ Set.Ico (k*h) (k*h+h)
  have ord {i j : ℤ} (e : i < j) : (i:ℝ)*h+h ≤ j*h := by
    have f : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    simpa [add_mul] using mul_le_mul_of_nonneg_right f hp.le
  have dis : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x xi xj
    rcases lt_or_gt_of_ne ne with e|e
    · exact xi.2.2.not_ge ((ord e).trans xj.2.1)
    · exact xj.2.2.not_ge ((ord e).trans xi.2.1)
  have cover : Set.Ico 0 h ⊆ ⋃ k : ℤ, translate (T k) (k*h) := by
    intro x hx
    obtain ⟨k,hk⟩ := cov x
    refine Set.mem_iUnion.mpr ⟨k,hk,?_,?_⟩
    · linarith only [hx.1]
    · linarith only [hx.2]
  calc
    ENNReal.ofReal h = volume (Set.Ico 0 h) := by rw [Real.volume_Ico,sub_zero]
    _ ≤ volume (⋃ k : ℤ, translate (T k) (k*h)) := measure_mono cover
    _ ≤ ∑' k : ℤ, volume (translate (T k) (k*h)) := measure_iUnion_le _
    _ = ∑' k : ℤ, volume (T k) := by
      apply tsum_congr
      intro k
      rw [translate,measure_preimage_add_right]
    _ = volume (⋃ k, T k) :=
      (measure_iUnion dis (fun _ => ma.inter measurableSet_Ico)).symm
    _ ≤ volume A := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

#print axioms period_le
end OrbArithmetic.Peak
