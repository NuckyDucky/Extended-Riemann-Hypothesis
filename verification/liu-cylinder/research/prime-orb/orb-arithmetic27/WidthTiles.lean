import AxisTrim
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.BandOps

/-! ## A partition for reading a finite set of primes at one dilation -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

/-- There are r+1 multiplicative layers of ratio q in [1/b,b].
Z is the left prime endpoint and q D is the right endpoint. -/
structure Frame where
  q : ℕ
  b : ℕ
  Z : ℕ
  r : ℕ
  D : ℕ
  prime : q.Prime
  layers : 0 < r
  radix : q^(r+1) = b^2
  large : q < Z
  multiple : q ∣ Z
  tiles : D = q^r * Z

namespace Frame

variable (F : Frame)

lemma q1 : 1 < F.q := F.prime.one_lt
lemma qpos : 0 < F.q := F.prime.pos
lemma bpos : 0 < F.b := by
  have h := pow_pos F.qpos (F.r+1)
  rw [F.radix] at h
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e] at h
  simp at h

lemma zpos : 0 < F.Z := F.qpos.trans F.large
lemma dpos : 0 < F.D := by rw [F.tiles]; exact mul_pos (pow_pos F.qpos _) F.zpos
lemma big : F.q < F.D := by
  rw [F.tiles]
  exact F.large.trans_le (Nat.le_mul_of_pos_left _ (pow_pos F.qpos _))
lemma span : F.D < F.q*F.D := by
  simpa using Nat.mul_lt_mul_of_pos_right F.q1 F.dpos
lemma finish : F.q*F.D = F.b^2*F.Z := by
  rw [F.tiles,← mul_assoc,← pow_succ',F.radix]
lemma qreal : 1 < (F.q:ℝ) := by exact_mod_cast F.q1
lemma br : 0 < (F.b:ℝ) := by exact_mod_cast F.bpos
lemma dr : 0 < (F.D:ℝ) := by exact_mod_cast F.dpos
lemma zr : 0 < (F.Z:ℝ) := by exact_mod_cast F.zpos
lemma power : (F.q:ℝ)^(F.r+1) = (F.b:ℝ)^2 := by exact_mod_cast F.radix

def indices := Finset.Ico F.D (F.q*F.D)

/-- The end cuts are fixed. Every interior integer has a half-unit margin. -/
def cut (i : ℕ) : ℝ :=
  if i = F.D ∨ i = F.q*F.D then i else (i:ℝ)-1/2

@[simp] lemma start_cut : F.cut F.D = F.D := by simp [cut]
@[simp] lemma end_cut : F.cut (F.q*F.D) = F.q*F.D := by simp [cut]

lemma bounds (i : ℕ) : (i:ℝ)-1/2 ≤ F.cut i ∧ F.cut i ≤ i := by
  unfold cut
  split <;> constructor <;> linarith

lemma cut_step (i : ℕ) : (1:ℝ)/2 ≤ F.cut (i+1)-F.cut i := by
  have e := (F.bounds (i+1)).1
  push_cast at e
  linarith only [e,(F.bounds i).2]

lemma cut_mono : StrictMono F.cut := by
  apply strictMono_nat_of_lt_succ
  intro i
  linarith only [F.cut_step i]

lemma cell_bounds {i : ℕ} (hi : i ∈ F.indices) :
    (F.D:ℝ) ≤ F.cut i ∧ F.cut (i+1) ≤ (F.q:ℝ)*F.D := by
  obtain ⟨u,v⟩ := mem_Ico.mp hi
  exact ⟨F.start_cut.symm.trans_le (F.cut_mono.monotone u),
    (F.cut_mono.monotone v).trans_eq F.end_cut⟩

lemma cover {t : ℝ} (hl : (F.D:ℝ) ≤ t) (hr : t ≤ (F.q:ℝ)*F.D) :
    ∃ i ∈ F.indices, F.cut i ≤ t ∧ t ≤ F.cut (i+1) := by
  suffices e : ∀ n : ℕ, F.D < n → t ≤ F.cut n →
      ∃ i ∈ Finset.Ico F.D n, F.cut i ≤ t ∧ t ≤ F.cut (i+1) from
    e _ F.span (hr.trans_eq F.end_cut.symm)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro low high
    by_cases h : F.cut n ≤ t
    · exact ⟨n,mem_Ico.mpr ⟨Nat.le_of_lt_succ low,Nat.lt_succ_self _⟩,h,high⟩
    have l : F.D < n := F.cut_mono.lt_iff_lt.mp (F.start_cut.trans_le hl |>.trans_lt (lt_of_not_ge h))
    obtain ⟨i,hi,u⟩ := ih l (le_of_not_ge h)
    exact ⟨i,mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)⟩,u⟩

end Frame

#print axioms Frame.cover
#print axioms Frame.cell_bounds
end OrbArithmetic.Sampling
