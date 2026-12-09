import CylinderCrossingBand

namespace OrderedMass
open Finset
open scoped Classical
noncomputable section

def clippedPenalty (c l h s : ℝ) : ℝ := min c (translationDistance l h s)

theorem penalty_left {c l h s : ℝ} (hlh : l ≤ h) (hs : s ≤ l) :
    clippedPenalty c l h s = min c (l-s) := by
  unfold clippedPenalty translationDistance
  rw [max_eq_right (sub_nonneg.mpr hs), max_eq_left (sub_nonpos.mpr (hs.trans hlh)),
    add_zero]

theorem penalty_right {c l h s : ℝ} (hlh : l ≤ h) (hs : h ≤ s) :
    clippedPenalty c l h s = min c (s-h) := by
  unfold clippedPenalty translationDistance
  rw [max_eq_left (sub_nonpos.mpr (hlh.trans hs)), max_eq_right (sub_nonneg.mpr hs),
    zero_add]

theorem penalty_inside {c l h s : ℝ} (hc : 0 ≤ c) (hl : l ≤ s) (hh : s ≤ h) :
    clippedPenalty c l h s = 0 := by
  unfold clippedPenalty translationDistance
  rw [max_eq_left (sub_nonpos.mpr hl), max_eq_left (sub_nonpos.mpr hh),
    zero_add, min_eq_right hc]

theorem clipped_chord (c a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*min c a+(1-t)*min c b ≤ min c (t*a+(1-t)*b) := by
  apply le_min
  · have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left c a) ht)
      (mul_le_mul_of_nonneg_left (min_le_left c b) (sub_nonneg.mpr ht'))
    linarith only [h]
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right c a) ht)
      (mul_le_mul_of_nonneg_left (min_le_right c b) (sub_nonneg.mpr ht'))

/-- Clipping changes the slope downwards away from the crossing interval.
Thus only the crossing endpoints are needed for a minimum. -/
theorem penalty_chord_no_endpoints {c l h x y t : ℝ}
    (hc : 0 ≤ c) (hlh : l ≤ h) (hxy : x ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hnl : ¬ (x < l ∧ l < y)) (hnh : ¬ (x < h ∧ h < y)) :
    t*clippedPenalty c l h x+(1-t)*clippedPenalty c l h y ≤
      clippedPenalty c l h (t*x+(1-t)*y) := by
  have hxz : x ≤ t*x+(1-t)*y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hxy)]
  have hzy : t*x+(1-t)*y ≤ y := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hxy)]
  by_cases hleft : y ≤ l
  · rw [penalty_left hlh (hxy.trans hleft), penalty_left hlh hleft,
      penalty_left hlh (hzy.trans hleft)]
    calc
      _ ≤ min c (t*(l-x)+(1-t)*(l-y)) := clipped_chord c _ _ t ht ht'
      _ = _ := by congr 1; ring
  by_cases hright : h ≤ x
  · rw [penalty_right hlh hright, penalty_right hlh (hright.trans hxy),
      penalty_right hlh (hright.trans hxz)]
    calc
      _ ≤ min c (t*(x-h)+(1-t)*(y-h)) := clipped_chord c _ _ t ht ht'
      _ = _ := by congr 1; ring
  have hlx : l ≤ x := by
    by_contra hn
    exact hnl ⟨lt_of_not_ge hn, lt_of_not_ge hleft⟩
  have hyh : y ≤ h := by
    by_contra hn
    exact hnh ⟨lt_of_not_ge hright, lt_of_not_ge hn⟩
  rw [penalty_inside hc hlx (hxy.trans hyh),
    penalty_inside hc (hlx.trans hxy) hyh,
    penalty_inside hc (hlx.trans hxz) (hzy.trans hyh)]
  ring

variable {ι : Type*}

def shiftCandidates (S : Finset ι) (l h : ι → ℝ) : Finset ℝ :=
  insert 0 (S.image l ∪ S.image h)

def totalPenalty (S : Finset ι) (w c l h : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, w i * clippedPenalty (c i) (l i) (h i) s

theorem left_candidate (S : Finset ι) (l h : ι → ℝ) {i : ι} (hi : i ∈ S) :
    l i ∈ shiftCandidates S l h := by
  unfold shiftCandidates
  exact mem_insert_of_mem (mem_union.mpr (Or.inl (mem_image_of_mem l hi)))

theorem right_candidate (S : Finset ι) (l h : ι → ℝ) {i : ι} (hi : i ∈ S) :
    h i ∈ shiftCandidates S l h := by
  unfold shiftCandidates
  exact mem_insert_of_mem (mem_union.mpr (Or.inr (mem_image_of_mem h hi)))

/-- Every real shift is dominated by a finite endpoint candidate.
The zero candidate handles the empty family. -/
theorem endpoint_candidate_dominates (S : Finset ι) (w c l h : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (ho : ∀ i ∈ S, l i ≤ h i) (s : ℝ) :
    ∃ z ∈ shiftCandidates S l h, totalPenalty S w c l h z ≤ totalPenalty S w c l h s := by
  classical
  let B := shiftCandidates S l h
  let L := B.filter (fun z => z ≤ s)
  let H := B.filter (fun z => s ≤ z)
  have hb : B.Nonempty := ⟨0, by simp [B,shiftCandidates]⟩
  by_cases hL : L.Nonempty
  · let x := L.max' hL
    have hxM := Finset.max'_mem L hL
    have hx : x ∈ B ∧ x ≤ s := mem_filter.mp hxM
    by_cases hH : H.Nonempty
    · let y := H.min' hH
      have hyM := Finset.min'_mem H hH
      have hy : y ∈ B ∧ s ≤ y := mem_filter.mp hyM
      have hxy := hx.2.trans hy.2
      by_cases he : x=y
      · refine ⟨x,hx.1,?_⟩
        have hs : s=x := by linarith [hx.2,hy.2]
        rw [hs]
      · have hlt : x < y := lt_of_le_of_ne hxy he
        let t := (y-s)/(y-x)
        have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hxy)
        have ht' : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith [hx.2])
        have hmul : t*(y-x)=y-s := by
          dsimp [t]
          exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))
        have hz : t*x+(1-t)*y=s := by nlinarith only [hmul]
        have hno (z : ℝ) (hzB : z ∈ B) : ¬(x<z ∧ z<y) := by
          rintro ⟨hxz,hzy⟩
          rcases le_total z s with h|h
          · have h' : z ≤ x := Finset.le_max' L z (mem_filter.mpr ⟨hzB,h⟩)
            exact (not_lt_of_ge h') hxz
          · have h' : y ≤ z := Finset.min'_le H z (mem_filter.mpr ⟨hzB,h⟩)
            exact (not_lt_of_ge h') hzy
        have hsum : t*totalPenalty S w c l h x+(1-t)*totalPenalty S w c l h y ≤
            totalPenalty S w c l h s := by
          unfold totalPenalty
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i hi
          have hp := penalty_chord_no_endpoints (hc i hi) (ho i hi) hxy ht ht'
            (hno (l i) (left_candidate S l h hi)) (hno (h i) (right_candidate S l h hi))
          rw [hz] at hp
          calc
            _ = w i*(t*clippedPenalty (c i) (l i) (h i) x+
                (1-t)*clippedPenalty (c i) (l i) (h i) y) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hp (hw i hi)
        rcases le_total (totalPenalty S w c l h x) (totalPenalty S w c l h y) with hp|hp
        · refine ⟨x,hx.1,?_⟩
          have h' := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hp)
          nlinarith only [hsum,h']
        · refine ⟨y,hy.1,?_⟩
          have h' := mul_nonneg ht (sub_nonneg.mpr hp)
          nlinarith only [hsum,h']
    · refine ⟨x,hx.1,?_⟩
      unfold totalPenalty
      apply Finset.sum_le_sum
      intro i hi
      have hm : h i ∈ B := right_candidate S l h hi
      have hs : h i ≤ s := by
        by_contra hn
        exact hH ⟨h i, mem_filter.mpr ⟨hm,(lt_of_not_ge hn).le⟩⟩
      have hh : h i ≤ x := Finset.le_max' L (h i) (mem_filter.mpr ⟨hm,hs⟩)
      rw [penalty_right (ho i hi) hh, penalty_right (ho i hi) hs]
      exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (by linarith [hx.2])) (hw i hi)
  · let y := B.min' hb
    have hyM : y ∈ B := Finset.min'_mem B hb
    have hs : s ≤ y := by
      by_contra hn
      exact hL ⟨y,mem_filter.mpr ⟨hyM,(lt_of_not_ge hn).le⟩⟩
    refine ⟨y,hyM,?_⟩
    unfold totalPenalty
    apply Finset.sum_le_sum
    intro i hi
    have hl : y ≤ l i := Finset.min'_le B (l i) (left_candidate S l h hi)
    rw [penalty_left (ho i hi) hl, penalty_left (ho i hi) (hs.trans hl)]
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (by linarith)) (hw i hi)

theorem finite_translation_optimum (S : Finset ι) (w c l h : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (ho : ∀ i ∈ S, l i ≤ h i) :
    ∃ z ∈ shiftCandidates S l h, ∀ s : ℝ,
      totalPenalty S w c l h z ≤ totalPenalty S w c l h s := by
  have hb : (shiftCandidates S l h).Nonempty := ⟨0, by simp [shiftCandidates]⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image (shiftCandidates S l h)
    (totalPenalty S w c l h) hb
  refine ⟨z,hz,fun s => ?_⟩
  obtain ⟨q,hq,hqs⟩ := endpoint_candidate_dominates S w c l h hw hc ho s
  exact (hmin q hq).trans hqs

end
end OrderedMass
#print axioms OrderedMass.clipped_chord
#print axioms OrderedMass.penalty_chord_no_endpoints
#print axioms OrderedMass.endpoint_candidate_dominates
#print axioms OrderedMass.finite_translation_optimum
