import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! Orthogonal projection drops at most two members of an obtuse family.
At equality every member has an antipodal direction. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset Module Submodule
open scoped InnerProductSpace

theorem obtuse {α : Type} (n : ℕ) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : finrank ℝ E = n) (s : Finset α) (v : α → E)
    (nz : ∀ i ∈ s, v i ≠ 0)
    (neg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℝ ≤ 0) :
    s.card ≤ 2*n ∧ (s.card = 2*n → ∀ a ∈ s,
      ∃ i ∈ s, i ≠ a ∧ ∃ c : ℝ, c < 0 ∧ v i = c • v a) := by
  classical
  induction n generalizing E s with
  | zero =>
    have he : s = ∅ := by
      by_contra hne
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hne
      have hdim := (ℝ ∙ v a).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (nz a ha),dim] at hdim
      omega
    simp [he]
  | succ n ih =>
    have step (a : α) (ha : a ∈ s) :
        s.card ≤ 2*(n+1) ∧ (s.card = 2*(n+1) →
          ∃ i ∈ s, i ≠ a ∧ ∃ c : ℝ, c < 0 ∧ v i = c • v a) := by
      let K := (ℝ ∙ v a)ᗮ
      have hd : finrank ℝ K = n := by
        have hdim := (ℝ ∙ v a).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton (nz a ha),dim] at hdim
        unfold K
        omega
      have hp := real_inner_self_pos.mpr (nz a ha)
      let c (i : α) := ⟪v i,v a⟫_ℝ / ⟪v a,v a⟫_ℝ
      let y (i : α) := v i - c i • v a
      have hy (i : α) : ⟪y i,v a⟫_ℝ = 0 := by
        unfold y c
        rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hp.ne',sub_self]
      let u (i : α) : K := ⟨y i,mem_orthogonal_singleton_iff_inner_left.mpr (hy i)⟩
      let t := s.erase a
      have hc (i : α) (hi : i ∈ t) : c i ≤ 0 := by
        obtain ⟨hne,hs⟩ := mem_erase.mp hi
        exact div_nonpos_of_nonpos_of_nonneg (neg i hs a ha hne) hp.le
      have strict (i : α) (hi : i ∈ t) (he : y i = 0) :
          c i < 0 ∧ v i = c i • v a := by
        have hv := sub_eq_zero.mp he
        refine ⟨lt_of_le_of_ne (hc i hi) ?_,hv⟩
        intro hx
        exact nz i (mem_erase.mp hi).2 (by rw [hv,hx,zero_smul])
      have hz : (t.filter fun i => y i = 0).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨hi,ei⟩ := mem_filter.mp hi
        obtain ⟨hj,ej⟩ := mem_filter.mp hj
        obtain ⟨ci,vi⟩ := strict i hi ei
        obtain ⟨cj,vj⟩ := strict j hj ej
        by_contra hne
        have hh := neg i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 hne
        rw [vi,vj,real_inner_smul_left,real_inner_smul_right,← mul_assoc] at hh
        exact (not_lt_of_ge hh) (mul_pos (mul_pos_of_neg_of_neg ci cj) hp)
      have hu : (t.filter fun i => ¬ y i = 0).card ≤ 2*n := by
        refine (ih K hd _ u ?_ ?_).1
        · intro i hi he
          exact (mem_filter.mp hi).2 (congrArg (fun z : K => z.val) he)
        · intro i hi j hj hij
          have hi' := (mem_filter.mp hi).1
          have hj' := (mem_filter.mp hj).1
          have hiS := (mem_erase.mp hi').2
          have hjS := (mem_erase.mp hj').2
          change ⟪y i,v j - c j • v a⟫_ℝ ≤ 0
          rw [inner_sub_right,real_inner_smul_right,hy,mul_zero,sub_zero]
          unfold y
          rw [inner_sub_left,real_inner_smul_left]
          exact sub_nonpos.mpr ((neg i hiS j hjS hij).trans
            (mul_nonneg_of_nonpos_of_nonpos (hc i hi')
              (neg a ha j hjS (mem_erase.mp hj').1.symm)))
      have ht := card_filter_add_card_filter_not (s:=t) (fun i => y i = 0)
      have he : t.card = s.card - 1 := card_erase_of_mem ha
      refine ⟨by omega,fun hs => ?_⟩
      have hpos : 0 < (t.filter fun i => y i = 0).card := by omega
      obtain ⟨i,hi⟩ := card_pos.mp hpos
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      exact ⟨i,(mem_erase.mp hi).2,(mem_erase.mp hi).1,c i,strict i hi ei⟩
    refine ⟨?_,fun eq a ha => (step a ha).2 eq⟩
    rcases s.eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h]
    · exact (step a ha).1

#print axioms obtuse
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
