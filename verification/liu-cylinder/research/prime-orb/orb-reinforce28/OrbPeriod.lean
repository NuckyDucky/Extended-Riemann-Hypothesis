import OrbLipschitz

/-! Uniform estimates for translated period subprobabilities. -/
noncomputable section
namespace PrimeOrb.LipschitzTest
open Filter Real Finset MeasureTheory NumberField
open OrbArithmetic.Points OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.concreteInstances false


structure Test (L : ℝ) (W : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ W x
  lip : LipschitzWith 1 W
  periods : ∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * L) ≤ 1

variable {L : ℝ} {W : ℝ → ℝ}

theorem make (pos : ∀ x, 0 ≤ W x) (lip : ∀ x y, W x ≤ W y + |x-y|)
    (per : ∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * L) ≤ 1) :
    Test L W := by
  refine ⟨pos,LipschitzWith.of_dist_le_mul ?_,per⟩
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  have b := lip y x
  rw [abs_sub_comm y x] at b
  exact abs_sub_le_iff.mpr ⟨by linarith only [lip x y],by linarith only [b]⟩

namespace Test
variable (h : Test L W)
include h

theorem at_most (x : ℝ) : |W x| ≤ 1 := by
  rw [abs_of_nonneg (h.pos x)]
  simpa using h.periods x {0}

theorem shift (t : ℝ) : Test L (fun u => W (u+t)) := by
  refine ⟨fun u => h.pos _,h.lip.comp (LipschitzWith.of_dist_le_mul ?_ : LipschitzWith 1
    (fun x : ℝ => x+t)) |>.weaken (by simp),?_⟩
  · intro x y
    simp [Real.dist_eq]
  · intro x s
    convert h.periods (x+t) s using 1
    exact sum_congr rfl fun i _ => by rw [add_right_comm]

theorem block (x : ℝ) (n : ℕ) (hl : 0 < L) :
    (∫ u in x..(x+n*L), W u) ≤ L := by
  let a := fun k : ℕ => x+(k:ℝ)*L
  let f := fun (k : ℕ) (t : ℝ) => W (t+k*L)
  have eq : (∫ u in x..(x+n*L), W u) =
      ∑ k ∈ range n, ∫ u in a k..a (k+1), W u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (f := W) (a := a) (fun _ _ => h.lip.continuous.intervalIntegrable ..)]
    simp [a]
  have tr (k : ℕ) : (∫ u in a k..a (k+1), W u) = (∫ u in x..(x+L), f k u) := by
    unfold f a
    rw [intervalIntegral.integral_comp_add_right]
    push_cast
    rw [show x + ((k:ℝ)+1)*L = x+L+k*L by ring]
  have fi : ∀ k ∈ range n, IntervalIntegrable (f k) volume x (x+L) :=
    fun k _ => (h.lip.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable ..
  have pt (u : ℝ) : ∑ k ∈ range n, f k u ≤ 1 := by
    have e := h.periods u ((range n).image (fun k : ℕ => (k:ℤ)))
    rw [sum_image (by intro i _ j _ hij; change (i:ℤ) = j at hij; omega)] at e
    simpa [f] using e
  rw [eq,sum_congr rfl (fun k _ => tr k),← intervalIntegral.integral_finsetSum fi]
  refine (intervalIntegral.integral_mono_on (show x ≤ x+L by linarith)
    (int_sum fi) (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => pt t)).trans_eq ?_
  simp

theorem mass {x y : ℝ} (xy : x ≤ y) (hl : 0 < L) :
    (∫ u in x..y, W u) ≤ L := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/L)
  have le : y ≤ x+n*L := by linarith only [(div_lt_iff₀ hl).mp hn]
  exact (intervalIntegral.integral_mono_interval le_rfl xy le
    (Eventually.of_forall h.pos) (h.lip.continuous.intervalIntegrable ..)).trans (h.block x n hl)

end Test
#print axioms make
#print axioms Test.shift
#print axioms Test.mass
end PrimeOrb.LipschitzTest
