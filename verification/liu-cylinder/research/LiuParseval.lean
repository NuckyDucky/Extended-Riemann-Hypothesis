import LiuDeficit

/-! Liu, Proposition 35.1. Start from the two raw integer moments and the
dimension, before subtracting the common multiplicity. -/
noncomputable section
namespace FieldTarget.RingPaint.Probes
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- When n = mq − 1, Parseval and the dimension are equivalent to one missing copy. -/
theorem raw_iff (q : ℤ) (b : ι → ℤ) :
    ((∑ i, b i) = (Fintype.card ι:ℤ)*q-1 ∧
     (Fintype.card ι:ℤ) * ∑ i, b i ^ 2 =
       ((Fintype.card ι:ℤ)*q - 1)^2 + Fintype.card ι - 1) ↔
      ∃! j, (fun i => b i-q) = hole j := by
  rw [← deficit_iff]
  have hm : 0 < (Fintype.card ι:ℤ) := by exact_mod_cast Fintype.card_pos
  have h₁ : ∑ i, (b i-q) = (∑ i, b i) - (Fintype.card ι:ℤ)*q := by
    simp [sum_sub_distrib]
  have h₂ : ∑ i, (b i-q)^2 =
      (∑ i, b i^2) - 2*(∑ i, b i)*q + (Fintype.card ι:ℤ)*q^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul]
  rw [h₁,h₂]
  constructor
  · rintro ⟨hs,hq⟩
    refine ⟨by omega, ?_⟩
    apply mul_left_cancel₀ hm.ne'
    rw [hs]
    linear_combination hq
  · rintro ⟨hs,hq⟩
    refine ⟨by omega, ?_⟩
    rw [show (∑ i, b i^2) = 1 + 2*(∑ i, b i)*q - (Fintype.card ι:ℤ)*q^2 by linarith only [hq],
      show (∑ i, b i) = (Fintype.card ι:ℤ)*q-1 by omega]
    ring

/-- A single reading with an injective real label finds the index.
Once found, the same multiplicities extract any data at that index. -/
theorem locate_from_raw (q : ℤ) (b : ι → ℤ)
    (hs : (∑ i, b i) = (Fintype.card ι:ℤ)*q-1)
    (hq : (Fintype.card ι:ℤ) * ∑ i, b i ^ 2 =
       ((Fintype.card ι:ℤ)*q - 1)^2 + Fintype.card ι - 1)
    (label : ι → ℝ) (hl : Function.Injective label) :
    ∃ j, (∀ k, (q:ℝ) * ∑ i, label i - crossRead univ label (fun i => (b i:ℝ)) =
        label k ↔ k = j) ∧
      ∀ f : ι → ℝ, (q:ℝ) * ∑ i, f i - crossRead univ f (fun i => (b i:ℝ)) = f j := by
  obtain ⟨h,e⟩ := (deficit_iff _).mpr ((raw_iff q b).mp ⟨hs,hq⟩)
  obtain ⟨j,hj⟩ := recover_deficit q b h e
  refine ⟨j, fun k => ?_, hj⟩
  rw [hj label, hl.eq_iff, eq_comm]

end FieldTarget.RingPaint.Probes
end

#print axioms FieldTarget.RingPaint.Probes.raw_iff
#print axioms FieldTarget.RingPaint.Probes.locate_from_raw
