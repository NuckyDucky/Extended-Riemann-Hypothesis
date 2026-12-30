import Mathlib

namespace GreenErrorScalar
open Filter Topology
noncomputable section

def s (b e : ℝ) : ℝ :=
  if b = 0 then (if 0 ≤ e then 1 else -1) else if 0 ≤ b then 1 else -1

def rem (b e : ℝ) := max (-(s b e)*(b+e)) 0

private theorem unit (b e : ℝ) : |s b e| = 1 := by
  unfold s
  split_ifs <;> simp

private theorem base (b e : ℝ) : s b e * b = |b| := by
  unfold s
  split_ifs <;> simp_all [abs_of_nonneg, abs_of_neg]

private theorem tie (e : ℝ) : s 0 e * e = |e| := by
  rcases le_total 0 e with h | h
  · simp [s, h, abs_of_nonneg h]
  · by_cases he : 0 ≤ e
    · simp [s, he, abs_of_nonneg he]
    · simp [s, he, abs_of_nonpos h]

theorem zero (e : ℝ) : rem 0 e = 0 := by
  rw [rem, zero_add, neg_mul, tie, max_eq_right (neg_nonpos.mpr (abs_nonneg _))]

theorem exact_abs (b e : ℝ) : |b+e| = |b| + s b e * e + 2 * rem b e := by
  have H (x : ℝ) : |x| = x + 2 * max (-x) 0 := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]; ring
  have he := H (s b e * (b+e))
  rw [abs_mul, unit, one_mul, ← neg_mul, mul_add, base] at he
  exact he

theorem linear (b e : ℝ) : rem b e ≤ max (|e|-|b|) 0 := by
  rw [rem, neg_mul, mul_add, base]
  have h := neg_le_abs (s b e * e)
  rw [abs_mul, unit, one_mul] at h
  exact max_le_max (by linarith) le_rfl

theorem quad (b e : ℝ) : rem b e ≤ e^2 / (4*|b|) := by
  by_cases hb : b = 0
  · subst b
    simp [zero]
  have hp := abs_pos.mpr hb
  refine (linear b e).trans (max_le ((le_div_iff₀ (by positivity : 0 < 4*|b|)).mpr ?_) (by positivity))
  nlinarith [sq_nonneg (|e| - 2*|b|), sq_abs e]

theorem local_abs (b e : ℝ) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), |b+t*e| = |b| + t*(s b e * e) := by
  by_cases hb : b = 0
  · subst b
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, abs_zero, zero_add, abs_mul, abs_of_pos (show 0 < t from ht), tie]
  have hc : Continuous (fun t : ℝ => s b e * (b+t*e)) := by fun_prop
  have hp : 0 < s b e * (b+0*e) := by simpa [base] using abs_pos.mpr hb
  have H := (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (lt_mem_nhds hp)
  filter_upwards [H] with t ht
  have he := abs_of_pos (show 0 < s b e * (b+t*e) from ht)
  rw [abs_mul, unit, one_mul, mul_add, base] at he
  rw [he]
  ring

#print axioms exact_abs
#print axioms zero
#print axioms linear
#print axioms quad
#print axioms local_abs
end
end GreenErrorScalar
