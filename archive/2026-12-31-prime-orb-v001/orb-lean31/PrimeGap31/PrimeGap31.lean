import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

noncomputable section
open Real
namespace PrimeOrb.Fejer31
def Spaced (N : ℕ) (θ : ℕ → ℝ) (d : ℝ) : Prop :=
  0 < d ∧ (∀ i<N, 0 ≤ θ i ∧ θ i ≤ π/2) ∧
  (∀ i<N, ∀ j<N, i ≤ j → ((j:ℝ)-i)*d ≤ θ j-θ i) ∧
  (∀ i<N, ∀ j<N, ((i:ℝ)+j+1)*d ≤ θ i+θ j)
end PrimeOrb.Fejer31

namespace PrimeOrb.PrimeGap31
open PrimeOrb.Fejer31
set_option maxHeartbeats 1000000

def angle (A p : ℝ) := π/4 + (π/(3*log 2)) * (log (p/A) - log 2/2)
def sep (A g : ℝ) := π*g/(6*A*log 2)

variable {A g x y : ℝ} {N : ℕ}

theorem bounds (hA : 0 < A) (hx : A ≤ x) (hu : x ≤ 2*A) :
    π/12 ≤ angle A x ∧ angle A x ≤ 5*π/12 := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hm : 1 ≤ x/A := (le_div_iff₀ hA).mpr (by simpa)
  have hr : log (x/A) ≤ log 2 :=
    log_le_log (zero_lt_one.trans_le hm) ((div_le_iff₀ hA).mpr hu)
  have hk : 0 < π/(3*log 2) := by positivity
  have he : π/(3*log 2) * log 2 = π/3 := by field_simp
  unfold angle
  constructor <;> linarith [mul_nonneg hk.le (log_nonneg hm),mul_le_mul_of_nonneg_left hr hk.le]

theorem log_gap (hA : 0 < A) (hx : A ≤ x) (hxy : x ≤ y) (hy : y ≤ 2*A) :
    (y-x)/(2*A) ≤ log (y/A) - log (x/A) := by
  have hp := hA.trans_le hx
  have hq := hp.trans_le hxy
  have ht := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at ht
  rw [log_div hq.ne' hA.ne',log_div hp.ne' hA.ne']
  calc
    _ ≤ (y-x)/y := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hq hy
    _ = 1 - x/y := by rw [sub_div,div_self hq.ne']
    _ ≤ _ := by linarith

theorem spaced (hA : 0<A) (hg : 0<g) (h : g ≤ A*log 2) (p : ℕ → ℝ)
    (hp : ∀ i<N, A ≤ p i ∧ p i ≤ 2*A)
    (step : ∀ i<N, ∀ j<N, i≤j → ((j:ℝ)-i)*g ≤ p j - p i) :
    Spaced N (fun i => angle A (p i)) (sep A g) := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 < sep A g := by unfold sep; positivity
  have hs : sep A g ≤ π/6 := by
    unfold sep
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have gap (i : ℕ) (hi : i<N) (j : ℕ) (hj : j<N) (hij : i ≤ j) :
      ((j:ℝ)-i)*sep A g ≤ angle A (p j) - angle A (p i) := by
    have ht := step i hi j hj hij
    have hn : (i:ℝ) ≤ j := by exact_mod_cast hij
    have he : p i ≤ p j := by linarith [mul_nonneg (sub_nonneg.mpr hn) hg.le]
    have hz := log_gap hA (hp i hi).1 he (hp j hj).2
    have ht' := div_le_div_of_nonneg_right ht (show 0 ≤ 2*A by positivity)
    calc
      _ = π/(3*log 2) * (((j:ℝ)-i)*g/(2*A)) := by unfold sep; ring
      _ ≤ π/(3*log 2) * (log (p j/A) - log (p i/A)) :=
        mul_le_mul_of_nonneg_left (ht'.trans hz) (by positivity)
      _ = _ := by unfold angle; ring
  refine ⟨hd,?_,gap,?_⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := bounds hA (hp i hi).1 (hp i hi).2
    constructor <;> linarith [pi_pos]
  · intro i hi j hj
    have hn : 0 < N := Nat.zero_lt_of_lt hi
    have h0 := (bounds hA (hp 0 hn).1 (hp 0 hn).2).1
    have h1 := gap 0 hn i hi (Nat.zero_le _)
    have h2 := gap 0 hn j hj (Nat.zero_le _)
    simp only [Nat.cast_zero,sub_zero] at h1 h2
    linarith

/-- Strict order, oddness and a common class modulo three suffice.
No density or primality hypothesis is needed. -/
theorem same_slot (p : ℕ → ℕ) (inc : ∀ i<N, ∀ j<N, i<j → p i < p j)
    (odd : ∀ i<N, p i % 2 = 1) (slot : ∀ i<N, p i % 3 = p 0 % 3) :
    ∀ i<N, ∀ j<N, i≤j → ((j:ℝ)-i)*6 ≤ (p j : ℝ) - p i := by
  intro i hi j hj hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hj' : j < N := by omega
    have h : p j + 6 ≤ p (j+1) := by
      have := inc j hj' (j+1) hj (by omega)
      have ho := odd j hj'
      have ho' := odd (j+1) hj
      have hs := slot j hj'
      have hs' := slot (j+1) hj
      omega
    have hh : (p j : ℝ) + 6 ≤ p (j+1) := by exact_mod_cast h
    rw [Nat.cast_succ]
    linarith [ih hj']

#print axioms bounds
#print axioms log_gap
#print axioms spaced
#print axioms same_slot
end PrimeOrb.PrimeGap31
end
