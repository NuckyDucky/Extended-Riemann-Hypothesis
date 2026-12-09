import Mathlib

/-! Square-root transition error for the original logarithmic prime
cylinder. The finite coefficient function is arbitrary, so the result
applies at every relative field degree. -/
namespace CylinderSmoothing
open Finset
open scoped Classical
noncomputable section

def sharpWeight (x : ℝ) (p : ℕ) : ℝ :=
  if x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x then 1 else 0

def smoothStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else
    Real.exp (-1/t) / (Real.exp (-1/t) + Real.exp (-1/(1-t)))

def smoothWeight (x h : ℝ) (p : ℕ) : ℝ :=
  smoothStep (((p:ℝ)-x/2+h)/(2*h)) * smoothStep ((x-(p:ℝ)+h)/(2*h))

theorem smooth_step_bounds (t : ℝ) : 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := by
  unfold smoothStep
  split_ifs
  · norm_num
  · norm_num
  · exact ⟨by positivity, (div_le_one₀ (by positivity)).2
      (le_add_of_nonneg_right (Real.exp_pos _).le)⟩

private theorem step_zero {t : ℝ} (h : t ≤ 0) : smoothStep t = 0 := by
  rw [smoothStep, ite_eq_left h]

private theorem step_one {t : ℝ} (h : 1 ≤ t) : smoothStep t = 1 := by
  rw [smoothStep, ite_eq_right (by linarith : ¬ t ≤ 0), ite_eq_left h]

theorem smooth_weight_bounds (x h : ℝ) (p : ℕ) :
    0 ≤ smoothWeight x h p ∧ smoothWeight x h p ≤ 1 := by
  unfold smoothWeight
  have ha := smooth_step_bounds (((p:ℝ)-x/2+h)/(2*h))
  have hb := smooth_step_bounds ((x-(p:ℝ)+h)/(2*h))
  exact ⟨mul_nonneg ha.1 hb.1, by
    simpa only [one_mul] using mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ) ≤ 1)⟩

private theorem outside_band {p c h : ℝ} (hn : ¬ |p-c| ≤ h) :
    p < c-h ∨ c+h < p := by
  by_contra! H
  exact hn (abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩)

theorem smooth_weight_agrees {x h : ℝ} (hh : 0 < h) (p : ℕ)
    (hl : ¬ |(p:ℝ)-x/2| ≤ h) (hu : ¬ |(p:ℝ)-x| ≤ h) :
    smoothWeight x h p = sharpWeight x p := by
  have hd : 0 < 2*h := by positivity
  rcases outside_band hl with hlo|hlo
  · have h0 : ((p:ℝ)-x/2+h)/(2*h) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    have hs : ¬ (x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x) := by
      intro H
      linarith [H.1]
    rw [smoothWeight,step_zero h0,zero_mul,sharpWeight,ite_eq_right hs]
  · rcases outside_band hu with hup|hup
    · have h1 : 1 ≤ ((p:ℝ)-x/2+h)/(2*h) :=
        (le_div_iff₀ hd).2 (by linarith)
      have h2 : 1 ≤ (x-(p:ℝ)+h)/(2*h) :=
        (le_div_iff₀ hd).2 (by linarith)
      have hs : x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x := ⟨by linarith,by linarith⟩
      rw [smoothWeight,step_one h1,step_one h2,mul_one,sharpWeight,ite_eq_left hs]
    · have h0 : (x-(p:ℝ)+h)/(2*h) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      have hs : ¬ (x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x) := by
        intro H
        linarith [H.2]
      rw [smoothWeight,step_zero h0,mul_zero,sharpWeight,ite_eq_right hs]

/-- A closed real interval of length 2h contains at most 2h+1
distinct integer indices. This proof also covers empty intervals. -/
theorem band_card_bound (S : Finset ℕ) (c h : ℝ) (hh : 0 ≤ h) :
    ((S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h)).card:ℝ) ≤ 2*h+1 := by
  classical
  let T : Finset ℕ := S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h)
  change (T.card:ℝ) ≤ 2*h+1
  by_cases he : T.Nonempty
  · let a : ℕ := T.min' he
    let b : ℕ := T.max' he
    have ha : a ∈ T := T.min'_mem he
    have hb : b ∈ T := T.max'_mem he
    have hab : a ≤ b := T.min'_le b hb
    have hs : T ⊆ Finset.Icc a b := fun p hp =>
      Finset.mem_Icc.mpr ⟨T.min'_le p hp,T.le_max' p hp⟩
    have hc := Finset.card_le_card hs
    rw [Nat.card_Icc] at hc
    have hR : (T.card:ℝ) ≤ ((b+1-a:ℕ):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one] at hR
    have hal := (abs_le.mp (Finset.mem_filter.mp
      (show a ∈ S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h) from ha)).2).1
    have hbu := (abs_le.mp (Finset.mem_filter.mp
      (show b ∈ S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h) from hb)).2).2
    linarith only [hR,hal,hbu]
  · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [hz,Finset.card_empty,Nat.cast_zero]
    linarith

def sharpScore (S : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ S, a p * sharpWeight x p

def smoothScore (S : Finset ℕ) (a : ℕ → ℝ) (x h : ℝ) : ℝ :=
  ∑ p ∈ S, a p * smoothWeight x h p

/-- The full error is supported on the two boundary bands. The
coefficient bound uses actual logarithmic prime weights. -/
theorem sharp_smooth_error (S : Finset ℕ) (a : ℕ → ℝ) {x h r : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hhx : h ≤ x) (hr : 0 ≤ r)
    (ha : ∀ p ∈ S, |a p| ≤ r*Real.log (p:ℝ)) :
    |sharpScore S a x - smoothScore S a x h| ≤
      4*r*(h+1)*Real.log (2*x) := by
  classical
  let L : Finset ℕ := S.filter (fun (p : ℕ) => |(p:ℝ)-x/2| ≤ h)
  let H : Finset ℕ := S.filter (fun (p : ℕ) => |(p:ℝ)-x| ≤ h)
  let T : Finset ℕ := L ∪ H
  have hsub : T ⊆ S := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact (Finset.mem_filter.mp hp).1
    · exact (Finset.mem_filter.mp hp).1
  have hc : (T.card:ℝ) ≤ 4*h+2 := by
    have hn := Finset.card_union_le L H
    have hR : (T.card:ℝ) ≤ (L.card:ℝ)+(H.card:ℝ) := by exact_mod_cast hn
    have hl : (L.card:ℝ) ≤ 2*h+1 := band_card_bound S (x/2) h hh.le
    have hu : (H.card:ℝ) ≤ 2*h+1 := band_card_bound S x h hh.le
    linarith only [hR,hl,hu]
  have hz : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  unfold sharpScore smoothScore
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, |a p * sharpWeight x p - a p * smoothWeight x h p| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ T, |a p * sharpWeight x p - a p * smoothWeight x h p| := by
      symm
      apply Finset.sum_subset hsub
      intro p hp hn
      have hl : ¬ |(p:ℝ)-x/2| ≤ h := fun hp' =>
        hn (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp,hp'⟩)))
      have hu : ¬ |(p:ℝ)-x| ≤ h := fun hp' =>
        hn (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,hp'⟩)))
      rw [smooth_weight_agrees hh p hl hu,sub_self,abs_zero]
    _ ≤ ∑ _p ∈ T, r*Real.log (2*x) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 : (p:ℝ) ≤ 2*x := by
        rcases Finset.mem_union.mp hp with hp'|hp'
        · have hb := (abs_le.mp (Finset.mem_filter.mp hp').2).2
          linarith
        · have hb := (abs_le.mp (Finset.mem_filter.mp hp').2).2
          linarith
      have hlog : Real.log (p:ℝ) ≤ Real.log (2*x) := by
        by_cases hp0 : p=0
        · simpa only [hp0,Nat.cast_zero,Real.log_zero] using hz
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)) hp2
      have hs : 0 ≤ sharpWeight x p ∧ sharpWeight x p ≤ 1 := by
        unfold sharpWeight
        split_ifs <;> norm_num
      have hw := smooth_weight_bounds x h p
      have hd : |sharpWeight x p - smoothWeight x h p| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hs.1,hw.2],by linarith [hs.2,hw.1]⟩
      rw [← mul_sub,abs_mul]
      calc
        _ ≤ |a p| * 1 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = |a p| := mul_one _
        _ ≤ r*Real.log (p:ℝ) := ha p (hsub hp)
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog hr
    _ = (T.card:ℝ)*(r*Real.log (2*x)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (4*h+2)*(r*Real.log (2*x)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hr hz)
    _ ≤ (4*h+4)*(r*Real.log (2*x)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr hz)
    _ = _ := by ring

theorem square_root_smoothing_error (S : Finset ℕ) (a : ℕ → ℝ) {x r : ℝ}
    (hx : 1 ≤ x) (hr : 0 ≤ r)
    (ha : ∀ p ∈ S, |a p| ≤ r*Real.log (p:ℝ)) :
    |sharpScore S a x - smoothScore S a x (Real.sqrt x)| ≤
      4*r*(Real.sqrt x+1)*Real.log (2*x) :=
  sharp_smooth_error S a hx (Real.sqrt_pos.2 (by linarith))
    (Real.sqrt_le_self_iff.2 (Or.inr hx)) hr ha

/-- The positive part cannot amplify the smoothing error. -/
theorem square_root_positive_transfer (S : Finset ℕ) (a : ℕ → ℝ) {x r : ℝ}
    (hx : 1 ≤ x) (hr : 0 ≤ r)
    (ha : ∀ p ∈ S, |a p| ≤ r*Real.log (p:ℝ)) :
    max (sharpScore S a x) 0 ≤ max (smoothScore S a x (Real.sqrt x)) 0 +
      4*r*(Real.sqrt x+1)*Real.log (2*x) := by
  have he := square_root_smoothing_error S a hx hr ha
  have hp := (abs_le.mp he).2
  have hn : 0 ≤ 4*r*(Real.sqrt x+1)*Real.log (2*x) :=
    (abs_nonneg _).trans he
  exact max_le (by linarith [le_max_left (smoothScore S a x (Real.sqrt x)) (0:ℝ)])
    (add_nonneg (le_max_right _ _) hn)

end
end CylinderSmoothing

#print axioms CylinderSmoothing.smooth_step_bounds
#print axioms CylinderSmoothing.smooth_weight_bounds
#print axioms CylinderSmoothing.smooth_weight_agrees
#print axioms CylinderSmoothing.band_card_bound
#print axioms CylinderSmoothing.sharp_smooth_error
#print axioms CylinderSmoothing.square_root_smoothing_error
#print axioms CylinderSmoothing.square_root_positive_transfer
