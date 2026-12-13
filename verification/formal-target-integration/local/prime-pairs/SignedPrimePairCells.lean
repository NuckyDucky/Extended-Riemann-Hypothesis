import DedekindRelativeNonsplitArea
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Signed degree-weighted prime pairs on the actual dyadic cells.
Each unordered pair occurs twice. No independence of the marks is assumed.
-/

namespace FieldTarget.PrimePairs

open DyadicPrimeWindow Finset Filter
open scoped Classical Asymptotics
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

def shell (m : ℕ) : Finset ℕ := (cellIndices m).filter Nat.Prime

def degreeMark (K : Type) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  if rationalPrimeSplitsCompletely K p then (Module.finrank ℚ K : ℝ) else 0

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

def weight (p : ℕ) : ℝ := (degreeMark K p - degreeMark L p) * Real.log p

def score (a : ℕ → ℝ) (m : ℕ) : ℝ := ∑ p ∈ shell m, a p

def diagonal (a : ℕ → ℝ) (m : ℕ) : ℝ := ∑ p ∈ shell m, (a p)^2

def distinct (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ shell m, ∑ q ∈ (shell m).erase p, a p * a q

theorem degree_score (m : ℕ) : score (weight K L) m =
    centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m := by
  unfold score shell weight degreeMark centeredSplitPrimeCellScore
  rw [sub_sub_sub_cancel_left, mul_sum, mul_sum]
  simp only [sum_filter]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  split_ifs <;> ring

theorem split_square (a : ℕ → ℝ) (m : ℕ) :
    (score a m)^2 = diagonal a m + distinct a m := by
  unfold score diagonal distinct
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum, ← sum_erase_add _ _ hp, sq, add_comm]

def width (U V : ℝ) (m : ℕ) :=
  clippedLogEndpoint U V (m+1) - clippedLogEndpoint U V m

def mass (U V : ℝ) (m : ℕ) :=
  Real.exp (-clippedLogEndpoint U V m) - Real.exp (-clippedLogEndpoint U V (m+1))

def cells (U V : ℝ) := Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊

theorem clip_bounds {U V : ℝ} (hU : 0 ≤ U) {m : ℕ} (hm : m ∈ cells U V) :
    1 ≤ m ∧ Real.log m ≤ V ∧ Real.log m ≤ clippedLogEndpoint U V m ∧ 0 ≤ width U V m := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hm
  have h : 1 ≤ m := (Nat.le_floor (by simpa using Real.one_le_exp hU)).trans h1
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr h
  have ht : Real.log m ≤ V := (Real.log_le_iff_le_exp hp).mpr (Nat.lt_ceil.mp h2).le
  refine ⟨h, ht, ?_, ?_⟩
  · unfold clippedLogEndpoint
    rw [min_eq_right ht]
    exact le_max_right _ _
  · exact sub_nonneg.mpr (max_le_max_left _ (min_le_min_left _
      (Real.log_le_log hp (Nat.cast_le.mpr (Nat.le_succ m)))))

theorem total_width {U V : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V) :
    ∑ m ∈ cells U V, width U V m = V - U := by
  let M := ⌊Real.exp U⌋₊
  let N := ⌈Real.exp V⌉₊
  let c := clippedLogEndpoint U V
  have hp : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_exp hU)
  have hn : 1 ≤ N := Nat.ceil_pos.mpr (Real.exp_pos V)
  have hf : (M : ℝ) ≤ Real.exp U := Nat.floor_le (Real.exp_nonneg U)
  have hmn : M ≤ N := Nat.cast_le (α := ℝ) |>.mp
    (hf.trans ((Real.exp_le_exp.mpr hUV).trans (Nat.le_ceil (Real.exp V))))
  have lo : c M = U :=
    max_eq_left ((min_le_right _ _).trans ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mpr hf))
  have hi : c N = V := by
    have e := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hn)).mpr (Nat.le_ceil (Real.exp V))
    change max U (min V (Real.log (N : ℝ))) = V
    rw [min_eq_left e, max_eq_right hUV]
  have step (n : ℕ) (h : M ≤ n) :
      (∑ m ∈ Ico M n, (c (m+1) - c m)) = c n - c M := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; ring
  exact (step N hmn).trans (by rw [lo, hi])

/-- The original first moment costs at most half a log width plus the
second moment against the exact common-window weight. -/
theorem cell_young {l r : ℝ} (h : l ≤ r) (s : ℝ) :
    max s 0 / (1/2 : ℝ) * (Real.exp (-(1/2:ℝ)*l) - Real.exp (-(1/2:ℝ)*r)) ≤
    (r-l)/2 + (Real.exp (-l) - Real.exp (-r)) * s^2 := by
  let a := Real.exp (-(1/2:ℝ)*l)
  let b := Real.exp (-(1/2:ℝ)*r)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hab : 0 ≤ a-b := sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have e (x : ℝ) : Real.exp (-x) = (Real.exp (-(1/2:ℝ)*x))^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [e l, e r]
  change max s 0 / (1/2 : ℝ) * (a-b) ≤ (r-l)/2 + (a^2-b^2)*s^2
  have hw : a-b ≤ a*((r-l)/2) := by
    have t := Real.add_one_le_exp (-(1/2:ℝ)*r - (-(1/2:ℝ)*l))
    rw [Real.exp_sub] at t
    have p := (le_div_iff₀ ha).mp t
    change (_ + 1) * a ≤ b at p
    linarith
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs]
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [hw, mul_nonneg hab (sq_nonneg (1-a*s)),
      mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hab) (sq_nonneg s)]
  · rw [max_eq_right hs, zero_div, zero_mul]
    exact add_nonneg (by linarith) (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem mass_le (U V : ℝ) (m : ℕ) :
    mass U V m ≤ Real.exp (-clippedLogEndpoint U V m) * width U V m := by
  let l := clippedLogEndpoint U V m
  let r := clippedLogEndpoint U V (m+1)
  have h := Real.add_one_le_exp (-r - -l)
  rw [Real.exp_sub] at h
  have e := (le_div_iff₀ (Real.exp_pos _)).mp h
  change Real.exp (-l) - Real.exp (-r) ≤ Real.exp (-l) * (r-l)
  linarith

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.degree_score
#print axioms FieldTarget.PrimePairs.split_square
#print axioms FieldTarget.PrimePairs.clip_bounds
#print axioms FieldTarget.PrimePairs.total_width
#print axioms FieldTarget.PrimePairs.cell_young
#print axioms FieldTarget.PrimePairs.mass_le
