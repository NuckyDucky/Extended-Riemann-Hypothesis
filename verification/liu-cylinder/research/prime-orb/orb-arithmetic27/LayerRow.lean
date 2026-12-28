import RateLength
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Basic

/-! ## Log intervals in decreasing order -/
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

structure Row (c : ℝ) (N : ℕ) where
  pos : 0 < c
  start : Fin N → ℝ
  width : Fin N → ℝ
  low : ∀ i, c ≤ width i
  high : ∀ i, width i ≤ 2*c
  sep : ∀ ⦃i j⦄, i < j → start j + width j ≤ start i

variable {c : ℝ} {N : ℕ} (R : Row c N)

def Row.Runs (U : ℝ → Prop) : Prop :=
  ∀ i : Fin N, ∀ x ∈ Set.Icc (R.start i) (R.start i + R.width i), U x

lemma Row.distance {i j : Fin N} (h : i ≤ j) :
    R.start j + ((j.val:ℝ)-i.val)*c ≤ R.start i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    have mono : Antitone (fun k : Fin (n+1) => R.start k + k.val*c) := by
      apply Fin.antitone_iff_succ_le.mpr
      intro k
      have hk := R.sep (i := k.castSucc) Fin.castSucc_lt_succ
      have he := R.low k.succ
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      linarith only [hk,he]
    linarith only [show R.start j + j.val*c ≤ R.start i + i.val*c from mono h]

theorem order {I : Type} [Fintype I] (hc : 0 < c)
    (l w : I → ℝ) (lo : ∀ i, c ≤ w i) (hi : ∀ i, w i ≤ 2*c)
    (dis : ∀ i j, i ≠ j → l i+w i ≤ l j ∨ l j+w j ≤ l i)
    {U : ℝ → Prop} (ok : ∀ i, ∀ x ∈ Set.Icc (l i) (l i+w i), U x) :
    ∃ S : Row c (Fintype.card I), S.Runs U ∧ ∑ j, S.width j = ∑ j, w j := by
  let e := (Fintype.equivFin I).symm
  let a := l ∘ e
  let σ := (Tuple.sortDesc a).trans e
  have dec : Antitone (l ∘ σ) := Tuple.antitone_sortDesc a
  have sep : ∀ ⦃i j⦄, i < j → l (σ j)+w (σ j) ≤ l (σ i) := by
    intro i j hij
    rcases dis (σ i) (σ j) (σ.injective.ne hij.ne) with h|h
    · have x : l (σ j) ≤ l (σ i) := dec hij.le
      linarith only [x,h,lo (σ i),hc]
    · exact h
  refine ⟨⟨hc,l ∘ σ,w ∘ σ,fun i => lo (σ i),fun i => hi (σ i),sep⟩,
    fun i => ok (σ i),?_⟩
  exact Equiv.sum_comp σ w

lemma split_count {w : ℝ} (hc : 0 < c) (hw : c ≤ w) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : ℝ, c ≤ a ∧ a ≤ 2*c ∧ (k:ℝ)*a = w := by
  let k := ⌊w/c⌋₊
  have one : (1:ℕ) ≤ k := Nat.le_floor (by
    rw [Nat.cast_one];exact (le_div_iff₀ hc).mpr (by simpa using hw))
  have hk : (1:ℝ) ≤ k := by exact_mod_cast one
  have h : 0 < (k:ℝ) := zero_lt_one.trans_le hk
  have hl : k*c ≤ w := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (hc.le.trans hw) hc.le))
  have hr : w < ((k:ℝ)+1)*c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  refine ⟨k,one,w/k,(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr ?_,
    mul_div_cancel₀ _ h.ne'⟩
  nlinarith only [hr,mul_le_mul_of_nonneg_right hk hc.le]

#print axioms Row.distance
#print axioms order
#print axioms split_count
end OrbArithmetic.Layers
