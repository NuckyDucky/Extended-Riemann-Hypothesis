import Mathlib

namespace PrimeOrb.KnotSign
open scoped Classical
variable {ι : Type*}

/-- A negative aggregate jump needs a positive centre or a negative outer
knot. Several contributors can share the same location and cancel there. -/
theorem locate (S : Finset ι) (P a : ι → ℝ) {r b : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (neg : (∑ i ∈ S, ((if b = r * P i then a i / P i else 0) -
      (if b = P i then (1 + r) * (a i / P i) else 0) +
      (if b = P i / r then r * (a i / P i) else 0))) < 0) :
    ∃ i ∈ S, (0 < a i ∧ b = P i) ∨ (a i < 0 ∧ (b = r * P i ∨ b = P i / r)) := by
  by_contra no
  apply neg.not_ge
  refine Finset.sum_nonneg fun i hi => ?_
  have outer (h : b = r * P i ∨ b = P i / r) : 0 ≤ a i / P i :=
    div_nonneg (le_of_not_gt fun ha => no ⟨i, hi, .inr ⟨ha, h⟩⟩) (hp i hi).le
  have centre (h : b = P i) : a i / P i ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt fun ha => no ⟨i, hi, .inl ⟨ha, h⟩⟩) (hp i hi).le
  have width : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr, hr'⟩
  refine add_nonneg (sub_nonneg.mpr (le_trans (b := 0) ?_ ?_)) ?_
  · split
    · next h => exact mul_nonpos_of_nonneg_of_nonpos (add_nonneg zero_le_one width.1.le) (centre h)
    · exact le_rfl
  · split
    · next h => exact outer (.inl h)
    · exact le_rfl
  · split
    · next h => exact mul_nonneg width.1.le (outer (.inr h))
    · exact le_rfl

end PrimeOrb.KnotSign

#print axioms PrimeOrb.KnotSign.locate
