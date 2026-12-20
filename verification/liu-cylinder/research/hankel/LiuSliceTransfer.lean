import LiuSliceBound
import LiuSliceSeries

/-!
From one compact sum to all dilations. The series and its ordinary
tails are explicit hypotheses. The constant in the conclusion is
uniform in the second dilation, although its limiting hypothesis is
separate for each fixed dilation.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Real

def inc (Z : ℝ → ℝ) (c d x : ℝ) := Z (d*x) - Z x - c * log d

def Uniform (V Z : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d, 1 ≤ d → ∀ x, 0 < x → |inc Z c d x| ≤ C * V x

def Local (q : ℝ) (w : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ shell q x ⌈q^7*x⌉₊, w n * signed q (x/(n:ℝ))

variable {q u v c d x : ℝ} {Z V : ℝ → ℝ} {w : ℕ → ℝ}

theorem swap (Z : ℝ → ℝ) (c q d x : ℝ) :
    step q 1 (inc Z c d) x = inc Z c q (d*x) - inc Z c q x := by
  unfold step inc
  rw [mul_left_comm d q x]
  ring

theorem local_eq (h : Series w F Z) (hw : w 0 = 0) (hq : 1 ≤ q) (hx : 0 < x) :
    Local q w x = compact q Z x :=
  (exact_cut h hw hq hx _ (Nat.le_ceil _)).symm

theorem one_step (hv : Envelope q u v V) (ht : Tails (inc Z c q)) :
    Bound V (compact q Z) ↔ Bound V (inc Z c q) := by
  rw [← recover hv ht]
  unfold Bound
  have ha : ∀ x, |compact q Z x| = |op q (inc Z c q) x| := by
    intro y
    rw [compact_eq q (c * log q),abs_neg]
    rfl
  simp only [ha]

theorem all_steps (hv : Envelope q u v V)
    (hm : ∀ d, 1 ≤ d → ∀ x, 0 < x → V (d*x) ≤ V x)
    (ht : ∀ d, 1 ≤ d → Tails (inc Z c d)) :
    Bound V (inc Z c q) ↔ Uniform V Z c := by
  constructor
  · rintro ⟨C,hC,h⟩
    have hC' : 0 ≤ C+C := add_nonneg hC hC
    refine ⟨(C+C)/(1-u),div_nonneg hC' (sub_nonneg.mpr hv.fast.le),?_⟩
    intro d hd
    apply recover_forward hv (ht d hd).limit (le_refl (1:ℝ)) hC'
    intro y hy
    rw [swap,add_mul]
    exact (abs_sub _ _).trans (add_le_add
      ((h _ (mul_pos (zero_lt_one.trans_le hd) hy)).trans
        (mul_le_mul_of_nonneg_left (hm d hd y hy) hC)) (h y hy))
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,h q hv.ratio.le⟩

theorem transfer (h : Series w F Z) (hw : w 0 = 0) (hv : Envelope q u v V)
    (hm : ∀ d, 1 ≤ d → ∀ x, 0 < x → V (d*x) ≤ V x)
    (ht : ∀ d, 1 ≤ d → Tails (inc Z c d)) :
    Bound V (Local q w) ↔ Uniform V Z c := by
  have aux : Bound V (Local q w) ↔ Bound V (compact q Z) := by
    constructor
    · rintro ⟨C,hC,hb⟩
      refine ⟨C,hC,fun y hy => ?_⟩
      rw [← local_eq h hw hv.ratio.le hy]
      exact hb y hy
    · rintro ⟨C,hC,hb⟩
      refine ⟨C,hC,fun y hy => ?_⟩
      rw [local_eq h hw hv.ratio.le hy]
      exact hb y hy
  exact aux.trans ((one_step hv (ht _ hv.ratio.le)).trans (all_steps hv hm ht))

#print axioms swap
#print axioms local_eq
#print axioms one_step
#print axioms all_steps
#print axioms transfer
end Scott.Endpoint.Slice
