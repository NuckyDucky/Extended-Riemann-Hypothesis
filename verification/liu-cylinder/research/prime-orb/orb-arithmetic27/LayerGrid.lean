import LayerBand
import LayerTent

/-! ## One grid on each shortened interval -/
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

namespace Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {i j : Fin N} {I : Finset (Fin N)} {x : ℝ}

def size (i : Fin N) : ℕ := ⌊(R.hi i - R.lo i) / mesh c i⌋₊ + 1
def center (i : Fin N) (k : Fin (R.size i)) := R.lo i + (k.val:ℝ) * mesh c i
def batch (i : Fin N) (k : Fin (R.size i)) : Batch := ⟨.first, R.center i k⟩

lemma center_mem (i : Fin N) (k : Fin (R.size i)) :
    R.center i k ∈ Set.Icc (R.lo i) (R.hi i) := by
  have hp := mesh_pos R.pos i
  have h : (k.val:ℝ) ≤ (R.hi i - R.lo i) / mesh c i :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)).trans
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr (R.wide i).le) hp.le))
  exact ⟨le_add_of_nonneg_right (by positivity),
    by unfold center; linarith only [(le_div_iff₀ hp).mp h]⟩

lemma throughout {k : Fin (R.size i)} (h : x ∈ (R.batch i k).window (rad R.pos i)) :
    log x ∈ Set.Icc (R.start i) (R.start i + R.width i) := by
  have hw : |log x - R.center i k| ≤ inset c i := (Batch.mem_window.mp h).2
  have hh := R.center_mem i k
  rw [Set.mem_Icc,lo,hi] at hh
  constructor <;> linarith only [abs_le.mp hw,hh]

lemma near_center (h : x ∈ Set.Icc (R.lo i) (R.hi i)) :
    ∃ k : Fin (R.size i), |x - R.center i k| ≤ mesh c i := by
  have hp := mesh_pos R.pos i
  let t := (x - R.lo i) / mesh c i
  have hk : ⌊t⌋₊ < R.size i := Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub h.2 le_rfl) hp.le))
  refine ⟨⟨_,hk⟩,?_⟩
  have le := (le_div_iff₀ hp).mp (Nat.floor_le (show 0 ≤ t from
    div_nonneg (sub_nonneg.mpr h.1) hp.le))
  have lt := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one t)
  change |x - (R.lo i + (⌊t⌋₊:ℝ) * mesh c i)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [le,lt,hp]

lemma trimmed (h : x ∈ Set.Icc (R.lo i) (R.hi i)) :
    x ∈ Set.Icc (R.start i) (R.start i + R.width i) :=
  ⟨(R.above i).le.trans h.1,h.2.trans (R.under i).le⟩

include R in
lemma buffer : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin N, δ ≤ mesh c i := by
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i : Fin N, δ ≤ mesh c i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (mesh_pos R.pos i)).filter_mono
      nhdsWithin_le_nhds |>.mono (fun _ h => h.le)
  have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (pos.and h).exists
end Row

#print axioms Row.center_mem
#print axioms Row.throughout
#print axioms Row.near_center
#print axioms Row.buffer
end OrbArithmetic.Layers
