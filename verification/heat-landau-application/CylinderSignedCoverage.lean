import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite signed interval coverage, with arithmetic endpoints indexed at the
integer carried by the coefficient. The weighted evaluation is valid over the
reals and complexes, so the same coverage can be tested by either kernel. -/

namespace CylinderSignedCoverage

open Finset
open scoped BigOperators
noncomputable section

section Finite
variable {R : Type*} [CommRing R]

def prefixSum (c : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), c k

theorem interval_drop (q : ℕ → R) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (q k - q (k + 1)) = q a - q b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = a + d + 1 by omega,
      Finset.sum_Ico_succ_top (show a ≤ a + d by omega), ih (by omega)]
    ring

theorem signed_interval_drop (q : ℕ → R) (m : R) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, m * (q k - q (k + 1)) = m * (q a - q b) := by
  rw [← Finset.mul_sum, interval_drop q hab]

theorem interval_drop_le_sum (q : ℕ → R) {a b T : ℕ} (hab : a ≤ b) (hb : b ≤ T)
    (m : R) :
    ∑ k ∈ range T, (if a ≤ k ∧ k < b then m else 0) * (q k - q (k + 1)) =
      m * (q a - q b) := by
  have hfilter : (range T).filter (fun k => a ≤ k ∧ k < b) = Ico a b := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, hfilter]
  exact signed_interval_drop q m hab

def signedCoverage {I : Type*} (S : Finset I) (a b : I → ℕ) (w : I → R)
    (k : ℕ) : R :=
  ∑ i ∈ S, if a i ≤ k ∧ k < b i then w i else 0

/-- Overlap is combined inside each cell, with the sign of every pair kept.
In particular any cancellation of coverage in one cell holds for every weight. -/
theorem signed_coverage_evaluate {I : Type*} (S : Finset I) (a b : I → ℕ)
    (w : I → R) (q : ℕ → R) (T : ℕ)
    (hab : ∀ i ∈ S, a i ≤ b i) (hT : ∀ i ∈ S, b i ≤ T) :
    ∑ k ∈ range T, signedCoverage S a b w k * (q k - q (k + 1)) =
      ∑ i ∈ S, w i * (q (a i) - q (b i)) := by
  simp only [signedCoverage, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i hi => interval_drop_le_sum q (hab i hi) (hT i hi) (w i))

theorem signed_pair_shifted (q : ℕ → R) (m : R) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico (a - 1) (b - 1), m * (q k - q (k + 1)) =
      m * (q (a - 1) - q (b - 1)) :=
  signed_interval_drop q m (by omega)

/-- The difference of the nested prefix readings is the signed active cell.
The cutoff convention is exactly the integer shell (k/2,k]. -/
def dyadicCell (c : ℕ → R) (N k : ℕ) : R :=
  signedCoverage (range (N + 1)) id (fun n => 2 * n) c k

theorem dyadic_cell_eq_prefix (c : ℕ → R) {N k : ℕ} (hk : k ≤ N) :
    dyadicCell c N k = prefixSum c k - prefixSum c (k / 2) := by
  have hfilter (j : ℕ) (hj : j ≤ N) :
      (range (N + 1)).filter (fun n => n ≤ j) = range (j + 1) := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  unfold dyadicCell signedCoverage prefixSum
  simp only [id_eq]
  have hterm (n : ℕ) :
      (if n ≤ k ∧ k < 2 * n then c n else 0) =
        (if n ≤ k then c n else 0) - (if n ≤ k / 2 then c n else 0) := by
    split_ifs <;> first | omega | ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter,
    hfilter k hk, hfilter (k / 2) (by omega)]

def dyadicWeight (q : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | j + 1, n => q n + dyadicWeight q j (2 * n)

theorem dyadic_weight_endpoints (q : ℕ → R) (J n : ℕ) :
    dyadicWeight q J n - dyadicWeight q J (2 * n) = q n - q (2 ^ J * n) := by
  induction J generalizing n with
  | zero => simp [dyadicWeight]
  | succ J ih =>
    simp only [dyadicWeight, pow_succ, Nat.mul_assoc]
    linear_combination ih (2 * n)

/-- Reweighting the original activation intervals recovers the same
coefficient sum. The remaining term is the explicitly dilated atom sum. -/
theorem dyadic_coverage_evaluate (c q : ℕ → R) (N J : ℕ) :
    ∑ k ∈ range (2 * N), dyadicCell c N k *
        (dyadicWeight q J k - dyadicWeight q J (k + 1)) =
      ∑ n ∈ range (N + 1), c n * (q n - q (2 ^ J * n)) := by
  unfold dyadicCell
  rw [signed_coverage_evaluate _ _ _ _ _ _ (by intro i _; simp; omega)
    (by intro i hi; have := mem_range.mp hi; omega)]
  simp only [id_eq, dyadic_weight_endpoints]

theorem volume_summation_by_parts (v a : ℕ → R) (N : ℕ) :
    (∑ k ∈ range N, a k * (v k - v (k + 1))) =
      a 0 * v 0 + (∑ k ∈ range N, (a (k + 1) - a k) * v (k + 1)) -
        a N * v N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

end Finite

def staircaseArea (P Q : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N,
    (Q (k + 1) * (P (k + 1) - P k) - P k * (Q (k + 1) - Q k)) / 2

/-- Horizontal leg first, then vertical. The path is open, so the
product of the endpoint coordinates must be subtracted. -/
theorem staircase_area_endpoints (P Q : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range N, P k * (Q k - Q (k + 1))) =
      staircaseArea P Q N - (P N * Q N - P 0 * Q 0) / 2 := by
  unfold staircaseArea
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

theorem dyadic_weight_antitone {q : ℕ → ℝ} (hq : Antitone q) (J : ℕ) :
    Antitone (dyadicWeight q J) := by
  induction J with
  | zero => intro _ _ _; rfl
  | succ J ih =>
    intro n m h
    exact add_le_add (hq h) (ih (by omega : 2 * n ≤ 2 * m))

/-- Forward gains and backward losses on one block give two upper
envelopes with their original signed anchors. Taking their minimum
costs neither a second block budget nor an absolute signed net. -/
theorem cell_le_two_anchored_bounds (C : ℕ → ℝ) {l k r : ℕ}
    (hlk : l ≤ k) (hkr : k ≤ r) :
    C k ≤ min
      (C l + ∑ i ∈ Ico l k, max (C (i+1) - C i) 0)
      (C r + ∑ i ∈ Ico k r, max (C i - C (i+1)) 0) := by
  apply le_min
  · have h := interval_drop (fun n => -C n) hlk
    simp only [neg_sub_neg] at h
    have hh := sum_le_sum (s := Ico l k)
      (fun i _ => le_max_left (C (i+1) - C i) 0)
    linarith only [h, hh]
  · have h := interval_drop C hkr
    have hh := sum_le_sum (s := Ico k r)
      (fun i _ => le_max_left (C i - C (i+1)) 0)
    linarith only [h, hh]

/-- Single-window finite signed coverage is recovered from a sharp dyadic
cell without reference to how opposite masses were matched. -/
theorem cutoff_shell_membership {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) < x ↔
      n ≤ ⌈x⌉₊ - 1 ∧ ⌈x⌉₊ - 1 < 2 * n := by
  have hpos := Nat.ceil_pos.mpr hx
  have hlo : x / 2 ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ 2 * n := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    rw [mul_comm]
  rw [hlo, ← Nat.lt_ceil]
  omega

def chordArea (X Y : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (X k * Y (k + 1) - Y k * X (k + 1)) / 2

/-- Collinear paths can have identical signed Green readings and
arbitrarily different readings against a strictly decreasing weight. -/
theorem radial_area_obstruction (q : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hq : q b < q a) (L : ℝ) :
    ∃ m > 0, chordArea (fun k => if a ≤ k ∧ k < b then m else 0) (fun _ => 0) b = 0 ∧
      L < ∑ k ∈ Ico a b, m * (q k - q (k + 1)) := by
  have hd : 0 < q a - q b := sub_pos.mpr hq
  let m := (max L 0 + 1) / (q a - q b)
  refine ⟨m, div_pos (by linarith [le_max_right L 0]) hd, by simp [chordArea], ?_⟩
  rw [signed_interval_drop q m hab]
  dsimp [m]
  rw [div_mul_cancel₀ _ hd.ne']
  linarith [le_max_left L 0]

theorem cofinal_windows_may_be_disjoint :
    let A : Set ℝ := {u | ∃ n : ℕ, u = 2 * (n : ℝ)}
    let B : Set ℝ := {u | ∃ n : ℕ, u = 2 * (n : ℝ) + 1}
    (∀ U : ℝ, ∃ u ∈ A, U ≤ u) ∧ (∀ U : ℝ, ∃ u ∈ B, U ≤ u) ∧ Disjoint A B := by
  dsimp only
  refine ⟨?_, ?_, Set.disjoint_left.mpr ?_⟩
  · intro U
    obtain ⟨n, hn⟩ := exists_nat_ge U
    exact ⟨_, ⟨n, rfl⟩, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  · intro U
    obtain ⟨n, hn⟩ := exists_nat_ge U
    exact ⟨_, ⟨n, rfl⟩, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  · intro x ⟨n, hn⟩ ⟨m, hm⟩
    have h : 2 * n = 2 * m + 1 := by exact_mod_cast hn.symm.trans hm
    omega

end
end CylinderSignedCoverage

#print axioms CylinderSignedCoverage.interval_drop
#print axioms CylinderSignedCoverage.signed_pair_shifted
#print axioms CylinderSignedCoverage.signed_coverage_evaluate
#print axioms CylinderSignedCoverage.dyadic_cell_eq_prefix
#print axioms CylinderSignedCoverage.dyadic_coverage_evaluate
#print axioms CylinderSignedCoverage.dyadic_weight_antitone
#print axioms CylinderSignedCoverage.cell_le_two_anchored_bounds
#print axioms CylinderSignedCoverage.cutoff_shell_membership
#print axioms CylinderSignedCoverage.staircase_area_endpoints
#print axioms CylinderSignedCoverage.volume_summation_by_parts
#print axioms CylinderSignedCoverage.radial_area_obstruction
#print axioms CylinderSignedCoverage.cofinal_windows_may_be_disjoint
