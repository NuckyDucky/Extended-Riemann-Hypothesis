import SuperZeta.MellinCylinderRotation
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace SuperZeta.FejerSpacing31
open Real MellinRootPeeling QuartetShiftContinuation MellinCylinderRotation
set_option maxHeartbeats 1000000

def R (N : ℕ) : ℝ := π * N + 1
def θ (δ : ℝ) (i : ℕ) : ℝ := 2 * δ * logRadius i
def Δ (δ : ℝ) (N : ℕ) : ℝ := δ * (π - 2) / R N

variable {N i j : ℕ} {δ : ℝ}

theorem gap_pos (hd : 0 < δ) (N : ℕ) : 0 < Δ δ N := by
  have hp : 0 < π - 2 := by linarith [pi_gt_three]
  unfold Δ R
  positivity

theorem strip (hi : i < N) :
    1 < ‖upper i‖ ∧ ‖upper i‖ ≤ R N ∧
    π * (i:ℝ) + π/2 ≤ ‖upper i‖ ∧ ‖upper i‖ ≤ π * ((i:ℝ)+1) + 1 := by
  have h := recovered_radius_strip i
  rw [recover_from_mellin_alone] at h
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  refine ⟨?_,h.2.trans (by unfold R; gcongr),?_,h.2⟩
  · nlinarith [pi_gt_three,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) i)]
  · linarith [h.1]

private theorem log_gap {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y) (h : y ≤ r) :
    (y-x)/r ≤ log y - log x := by
  have hy := hx.trans_le hxy
  have ht := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at ht
  calc
    _ ≤ (y-x)/y := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy h
    _ = 1 - x/y := by rw [sub_div,div_self hy.ne']
    _ ≤ _ := by linarith

private theorem scaled {x y k : ℝ} (hd : 0 < δ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ R N) (hk : k * (π-2) ≤ 2*(y-x)) :
    k * Δ δ N ≤ 2 * δ * log y - 2 * δ * log x := by
  have hr := (hx.trans_le hxy).trans_le hy
  calc
    _ = δ * (k * (π-2)) / R N := by unfold Δ; ring
    _ ≤ δ * (2*(y-x)) / R N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hd.le) hr.le
    _ = 2 * δ * ((y-x)/R N) := by ring
    _ ≤ 2 * δ * (log y - log x) := mul_le_mul_of_nonneg_left (log_gap hx hxy hy) (by positivity)
    _ = _ := by ring

theorem lower (hd : 0 < δ) (hi : i < N) :
    ((i:ℝ)+1/2) * Δ δ N ≤ θ δ i := by
  obtain ⟨ha,hb,hc,_⟩ := strip hi
  have hk : ((i:ℝ)+1/2) * (π-2) ≤ 2*(‖upper i‖-1) := by
    nlinarith [pi_gt_three,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) i),
      Nat.cast_nonneg (α := ℝ) i]
  rw [θ,logRadius,recover_from_mellin_alone]
  simpa using scaled hd zero_lt_one ha.le hb hk

theorem half_gap (hd : 0 < δ) (hi : i < N) : Δ δ N / 2 ≤ θ δ i := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (gap_pos hd N).le
  linarith [lower hd hi]

theorem spacing (hd : 0 < δ) (hi : i < N) (hj : j < N) (hij : i ≤ j) :
    ((j:ℝ)-i) * Δ δ N ≤ θ δ j - θ δ i := by
  rcases hij.eq_or_lt with rfl|hij
  · simp
  obtain ⟨ha,_,_,hb⟩ := strip hi
  obtain ⟨_,hc,he,_⟩ := strip hj
  have hg : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hk : ((j:ℝ)-i)*(π-2) ≤ 2*(‖upper j‖-‖upper i‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hg pi_pos.le]
  have hxy : ‖upper i‖ ≤ ‖upper j‖ := by
    linarith [mul_nonneg (show 0 ≤ (j:ℝ)-i by linarith) (show 0 ≤ π-2 by linarith [pi_gt_three])]
  simp only [θ,logRadius,recover_from_mellin_alone]
  exact scaled hd (zero_lt_one.trans ha) hxy hc hk

theorem reflected (hd : 0 < δ) (hi : i < N) (hj : j < N) :
    ((i:ℝ)+j+1) * Δ δ N ≤ θ δ i + θ δ j := by
  linarith [lower hd hi,lower hd hj]

theorem upper_angle (hd : 0 < δ) (hi : i < N) (h : 2*δ*log (R N) ≤ π/2) :
    θ δ i ≤ π/2 := by
  obtain ⟨ha,hb,_⟩ := strip hi
  rw [θ,logRadius,recover_from_mellin_alone]
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans ha) hb) (by positivity)) h

#print axioms gap_pos
#print axioms strip
#print axioms lower
#print axioms half_gap
#print axioms spacing
#print axioms reflected
#print axioms upper_angle
end SuperZeta.FejerSpacing31
end
