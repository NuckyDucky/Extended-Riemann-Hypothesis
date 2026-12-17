import LiuParseval
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Ring.Finite

/-! Liu, Proposition 35.1. Complex character sums on a cyclic group
with integral multiplicities. The trace bound is an input. -/
noncomputable section
namespace FieldTarget.RingPaint.Probes
open scoped ComplexConjugate
open Finset

variable {m : ℕ} [NeZero m]

theorem cyclic_power (f : ZMod m → ℂ) :
    (∑ j, ZMod.dft f j * ZMod.dft f (-j)) = (m:ℂ) * ∑ i, f i ^ 2 := by
  calc
    _ = ∑ j, ∑ i, ZMod.dft f j * (ZMod.stdAddChar (-(i * -j)) * f i) := by
      apply sum_congr rfl
      intro j _
      rw [← mul_sum, ZMod.dft_apply f (-j)]
      simp only [smul_eq_mul]
    _ = ∑ i, f i * ZMod.dft (ZMod.dft f) (-i) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [ZMod.dft_apply (ZMod.dft f), mul_sum]
      apply sum_congr rfl
      intro j _
      rw [smul_eq_mul, mul_neg, mul_neg, mul_comm i j]
      ring
    _ = _ := by
      rw [mul_sum, ZMod.dft_dft]
      apply sum_congr rfl
      intro i _
      simp only [smul_eq_mul, neg_neg]
      ring

def cyclicTrace (b : ZMod m → ℤ) := ZMod.dft (fun i => (b i:ℂ))

theorem trace_neg (b : ZMod m → ℤ) (j : ZMod m) :
    cyclicTrace b (-j) = conj (cyclicTrace b j) := by
  simp only [cyclicTrace, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    ← AddChar.map_neg_eq_conj, mul_neg, neg_neg]

/-- Parseval with the original (unnormalized) traces. -/
theorem trace_parseval (b : ZMod m → ℤ) :
    (∑ j, ‖cyclicTrace b j‖^2) = (m:ℝ) * ∑ i, (b i:ℝ)^2 := by
  have he := cyclic_power (fun i => (b i:ℂ))
  change (∑ j, cyclicTrace b j * cyclicTrace b (-j)) = _ at he
  simp_rw [trace_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
  exact_mod_cast he

theorem trace_minimum (q : ℤ) (b : ZMod m → ℤ)
    (hs : ∑ i, b i = m * q - 1) :
    ((∑ j, ‖cyclicTrace b j‖^2) ≤ ((m:ℝ)*q-1)^2 + m - 1) ↔
      ∃! k, (fun i => b i-q) = hole k := by
  rw [trace_parseval, ← raw_iff, ZMod.card, and_iff_right hs]
  have hmin : ((m:ℤ)*q-1)^2 + m - 1 ≤ (m:ℤ) * ∑ i, b i^2 := by
    have hq : -(∑ i, (b i-q)) ≤ ∑ i, (b i-q)^2 := by
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro i _
      rcases le_or_gt (0:ℤ) (b i-q) with h|h
      · exact le_trans (neg_nonpos.mpr h) (sq_nonneg _)
      · have ht : b i - q ≤ -1 := by omega
        nlinarith
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul, ZMod.card, hs] at hq
    linear_combination (m:ℤ) * hq
  rw [le_antisymm_iff, and_iff_left hmin]
  norm_cast

theorem trace_at_zero (b : ZMod m → ℤ) :
    cyclicTrace b 0 = ((∑ i, b i : ℤ) : ℂ) := by
  simp [cyclicTrace, ZMod.dft_apply_zero]

theorem trace_unit_of_hole {q : ℤ} {b : ZMod m → ℤ} {k : ZMod m}
    (hk : (fun i => b i-q) = hole k) {j : ZMod m} (hj : j ≠ 0) :
    cyclicTrace b j = -ZMod.stdAddChar (-(k*j)) := by
  have hb (i : ZMod m) : (b i:ℂ) = (q:ℂ) - if i=k then 1 else 0 := by
    have hi := congrFun hk i
    by_cases h : i = k
    · simp only [hole, h, ite_true] at hi ⊢
      exact_mod_cast (show b k = q-1 by omega)
    · simp only [hole, ite_eq_right h, sub_zero] at hi ⊢
      exact_mod_cast (show b i = q by omega)
  have hz : ∑ i, ZMod.stdAddChar (-(i*j)) = 0 := by
    simp only [← mul_neg, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m),
      neg_ne_zero.mpr hj, ite_false, Nat.cast_zero]
  simp only [cyclicTrace, ZMod.dft_apply, smul_eq_mul, hb, mul_sub, sum_sub_distrib,
    ← sum_mul, hz]
  simp

theorem unit_traces_iff (q : ℤ) (b : ZMod m → ℤ) (hs : ∑ i, b i = m*q-1) :
    (∀ j ≠ 0, ‖cyclicTrace b j‖ ≤ 1) ↔ ∃! k, (fun i => b i-q) = hole k := by
  constructor
  · intro h
    apply (trace_minimum q b hs).mp
    calc
      _ ≤ ∑ j : ZMod m, ((if j=0 then ((m:ℝ)*q-1)^2-1 else 0) + 1) := by
        apply sum_le_sum
        intro j _
        by_cases hj : j = 0
        · subst j
          rw [trace_at_zero, hs, ite_eq_left rfl, sub_add_cancel]
          rw [Complex.norm_intCast, sq_abs]
          push_cast
          exact le_rfl
        · simp only [ite_eq_right hj, zero_add]
          nlinarith [norm_nonneg (cyclicTrace b j), h j hj]
      _ = _ := by
        simp [sum_add_distrib, ZMod.card]
        ring
  · rintro ⟨k,hk,_⟩ j hj
    rw [trace_unit_of_hole hk hj, norm_neg, AddChar.norm_apply]

/-- Under the total and energy hypotheses, frequency one identifies the index. -/
theorem trace_locates [NeZero (1 : ZMod m)] (q : ℤ) (b : ZMod m → ℤ)
    (hs : ∑ i, b i = m*q-1)
    (h : (∑ j, ‖cyclicTrace b j‖^2) ≤ ((m:ℝ)*q-1)^2 + m - 1) :
    ∃ k, (∀ i, cyclicTrace b 1 = -ZMod.stdAddChar (-i) ↔ i = k) ∧
      (fun i => b i-q) = hole k := by
  obtain ⟨k,hk,_⟩ := (trace_minimum q b hs).mp h
  refine ⟨k,fun i => ?_,hk⟩
  rw [trace_unit_of_hole hk (NeZero.ne 1), mul_one, neg_inj,
    ZMod.injective_stdAddChar.eq_iff, neg_inj, eq_comm]

/-- The total fixes frequency zero. The remaining energy budget is m−1. -/
theorem off_zero_iff (q : ℤ) (b : ZMod m → ℤ) (hs : ∑ i, b i = m*q-1) :
    (∑ j ∈ univ.erase (0 : ZMod m), ‖cyclicTrace b j‖^2) ≤ (m:ℝ)-1 ↔
      ∃! k, (fun i => b i-q) = hole k := by
  rw [← trace_minimum q b hs, ← add_sum_erase univ (fun j => ‖cyclicTrace b j‖^2)
    (mem_univ 0), trace_at_zero, hs, Complex.norm_intCast, sq_abs]
  push_cast
  constructor <;> intro he <;> linarith

/-- Under the aggregate bound, one observed Fourier coefficient and the original
two-layer cylinder measurement give the same index for every real probe. -/
theorem cylinder_from_one [NeZero (1 : ZMod m)] (q : ℤ) (b : ZMod m → ℤ)
    (hs : ∑ i, b i = m*q-1)
    (h : (∑ j ∈ univ.erase (0 : ZMod m), ‖cyclicTrace b j‖^2) ≤ (m:ℝ)-1) :
    ∃ k, (∀ i, cyclicTrace b 1 = -ZMod.stdAddChar (-i) ↔ i = k) ∧
      ∀ f : ZMod m → ℝ, (q:ℝ)*(∑ i, f i) - crossRead univ f (fun i => (b i : ℝ)) = f k := by
  obtain ⟨k,hread,hk⟩ := trace_locates q b hs
    ((trace_minimum q b hs).mpr ((off_zero_iff q b hs).mp h))
  refine ⟨k,hread,fun f => ?_⟩
  have hb : (fun i => (b i : ℝ)) = (fun i => ((q + hole k i : ℤ) : ℝ)) := by
    funext i
    rw [← hk]
    simp
  rw [hb, missing]
  ring

end FieldTarget.RingPaint.Probes
end

#print axioms FieldTarget.RingPaint.Probes.trace_parseval
#print axioms FieldTarget.RingPaint.Probes.trace_minimum
#print axioms FieldTarget.RingPaint.Probes.unit_traces_iff
#print axioms FieldTarget.RingPaint.Probes.off_zero_iff
#print axioms FieldTarget.RingPaint.Probes.cylinder_from_one
