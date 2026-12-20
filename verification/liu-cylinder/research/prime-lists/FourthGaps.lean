import Mathlib

/-!
Between two passing fourth powers, convexity of the positive hinge sum
bounds the positive excess. All variables in the chord calculation are real.
-/
noncomputable section
namespace FieldTarget.ShortWindow

def hinge {ι : Type*} (s : Finset ι) (p w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, max (x - p i) 0 * w i

theorem hinge_chord {ι : Type*} {s : Finset ι} {p w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {u x v : ℝ} (hu : u ≤ x) (hv : x ≤ v) :
    (v-u) * hinge s p w x ≤
    (v-x) * hinge s p w u + (x-u) * hinge s p w v := by
  unfold hinge
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw i hi)
  rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr (hu.trans hv)), mul_zero]
  refine max_le ?_ (add_nonneg (mul_nonneg (sub_nonneg.mpr hv) (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr hu) (le_max_right _ _)))
  calc
    _ = (v-x) * (u-p i) + (x-u) * (v-p i) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hv))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu))

theorem chord_excess {A : ℝ → ℝ} {u x v : ℝ} (hu : u ≤ x) (hv : x ≤ v) (huv : u < v)
    (h : (v-u) * A x ≤ (v-x) * A u + (x-u) * A v)
    (ha : A u ≤ u^2/12) (hb : A v ≤ v^2/12) :
    A x - x^2/12 ≤ (v-u)^2/48 := by
  have hc : A x - x^2/12 ≤ (x-u)*(v-x)/12 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr huv)
    have H := h.trans (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv))
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu)))
    linarith only [H]
  exact hc.trans (by nlinarith only [sq_nonneg (2*x-u-v)])

theorem fourth_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*a) :
    b^4-a^4 ≤ 15 * a^3 * (b-a) := by
  have h0 : 0 < b := ha.trans hab
  calc
    _ = (b^3+b^2*a+b*a^2+a^3)*(b-a) := by ring
    _ ≤ ((2*a)^3+(2*a)^2*a+2*a*a^2+a^3)*(b-a) := by
      have : 0 ≤ b-a := sub_nonneg.mpr hab.le
      gcongr
    _ = _ := by ring

/-- A sample passes at root t when the normalized reading is at most -1/6. -/
def excess (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  (A (t^4) - (t^4)^2/12) / t^6 + 1/6

theorem gap_height {ι : Type*} {s : Finset ι} {p w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {a t b : ℝ} (ha : 0 < a)
    (hat : a ≤ t) (htb : t ≤ b) (hlen : 1 ≤ b-a) (hb : b ≤ 2*a)
    (hpa : excess (hinge s p w) a ≤ 0) (hpb : excess (hinge s p w) b ≤ 0) :
    max (excess (hinge s p w) t) 0 ≤ 5*(b-a)^2 := by
  have hab : a < b := by linarith only [hlen]
  have ht := ha.trans_le hat
  have hb' := ha.trans hab
  have endpt : ∀ y : ℝ, 0 < y → excess (hinge s p w) y ≤ 0 →
      hinge s p w (y^4) ≤ (y^4)^2/12 := by
    intro y hy hp
    unfold excess at hp
    have h : (hinge s p w (y^4) - (y^4)^2/12) / y^6 ≤ 0 := by linarith
    have h' := (div_le_iff₀ (by positivity : 0 < y^6)).mp h
    rw [zero_mul] at h'
    exact sub_nonpos.mp h'
  have hu : a^4 ≤ t^4 := by gcongr
  have hv : t^4 ≤ b^4 := by gcongr
  have huv : a^4 < b^4 := by gcongr
  have hc := chord_excess hu hv huv (hinge_chord (p := p) hw hu hv)
    (endpt a ha hpa) (endpt b hb' hpb)
  have hsq : (b^4-a^4)^2 ≤ (15 * t^3 * (b-a))^2 := by
    have : 0 ≤ b-a := sub_nonneg.mpr hab.le
    have hgap := fourth_gap ha hab hb
    have hd := sub_nonneg.mpr huv.le
    exact pow_le_pow_left₀ hd (hgap.trans (by gcongr)) _
  apply max_le _ (by positivity)
  unfold excess
  have hq : (hinge s p w (t^4) - (t^4)^2/12) / t^6 ≤ 225/48*(b-a)^2 := by
    apply (div_le_iff₀ (by positivity : 0 < t^6)).mpr
    linarith only [hc, hsq]
  nlinarith only [hq, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hlen 2]

theorem gap_area_budget {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    5*(b-a)^2 * (4*Real.log b - 4*Real.log a) ≤ 20*(b-a)^3/a := by
  have hb := ha.trans hab
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hl
  calc
    _ ≤ 5*(b-a)^2*(4*(b/a-1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hl]
    _ = _ := by field_simp; ring

end FieldTarget.ShortWindow
