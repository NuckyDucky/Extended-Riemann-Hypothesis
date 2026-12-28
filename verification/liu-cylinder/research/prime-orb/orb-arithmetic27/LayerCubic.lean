import LayerGrid

/-! ## A cubic bound on the grid sizes -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

def factor (c : ℝ) := 8000*c/allowance c+1
lemma factor_pos {c : ℝ} (hc : 0 < c) : 0 < factor c := by
  have := allowance_pos hc
  unfold factor
  positivity

namespace Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {i j : Fin N} {I : Finset (Fin N)} {x : ℝ}
lemma size_bound (i : Fin N) : (R.size i:ℝ) ≤ factor c * countR i ^ 3 := by
  have hp := mesh_pos R.pos i
  have hm := count_one i
  have hA := allowance_pos R.pos
  have hC := R.pos
  have hn := count_pos i
  have hn' := count_pos (i.val+1)
  have upper : R.hi i - R.lo i ≤ 2*c := by
    unfold lo hi
    linarith only [R.high i,inset_pos R.pos i]
  have h : 2*c/mesh c i ≤ 8000*c/allowance c * countR i ^ 3 := by
    rw [mesh,inset]
    calc
      _ = (4000*c/allowance c * countR i ^ 2)*countR (i.val+1) := by
        field_simp
        ring
      _ ≤ (4000*c/allowance c * countR i ^ 2) * (2*countR i) :=
        mul_le_mul_of_nonneg_left (by rw [count_next];linarith only [hm]) (by positivity)
      _ = _ := by ring
  have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr (R.wide i).le) hp.le)
  rw [size,Nat.cast_add,Nat.cast_one,factor,add_mul,one_mul]
  exact add_le_add (hfl.trans ((div_le_div_of_nonneg_right upper hp.le).trans h))
    (one_le_pow₀ hm)
end Row

#print axioms factor_pos
#print axioms Row.size_bound
end OrbArithmetic.Layers
