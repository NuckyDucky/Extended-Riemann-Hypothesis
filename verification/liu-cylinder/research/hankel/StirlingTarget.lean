import MemeStirling
import SuperZeta.StirlingExpansion

/-!
A π-free sequence of targets from the first Stirling correction.
The input bound is a sufficient one, chosen to fit inside the certified
gap at the original point of the quartic.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta SuperZeta.Meme Set Filter Topology Real

def lowerPi (n : ℕ) := binomialPi n * exp (-(1/(4*(n:ℝ))))
def remainder (n : ℕ) := log (Barnes.D n) + 1/(4*(n:ℝ))

theorem lowerPi_eq {n : ℕ} (hn : 0 < n) : lowerPi n = π * exp (-remainder n) := by
  rw [lowerPi,binomialPi_eq,remainder,neg_add,exp_add,exp_neg (log (Barnes.D n)),exp_log (StirlingCorrection.D_pos hn)]
  ring

theorem lowerPi_bounds {n : ℕ} (hn : 0 < n) :
    lowerPi n ≤ π ∧ π - lowerPi n ≤ π/(96*(n:ℝ)^3) := by
  have h : 0 ≤ remainder n ∧ remainder n ≤ 1/(96*(n:ℝ)^3) :=
    StirlingCorrection.first_remainder_nat hn
  rw [lowerPi_eq hn]
  constructor
  · exact mul_le_of_le_one_right pi_pos.le (exp_le_one_iff.mpr (neg_nonpos.mpr h.1))
  · rw [← mul_one_div]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-remainder n)) pi_pos.le,
      mul_le_mul_of_nonneg_left h.2 pi_pos.le]

theorem remainder_step {n : ℕ} (hn : 0 < n) : remainder (n+1) < remainder n := by
  have hd := StirlingCorrection.D_pos hn
  have he := StirlingCorrection.D_pos (Nat.succ_pos n)
  have h₁ : Barnes.D n < Barnes.D (n+1) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 4*(n:ℝ)*(n+1) by positivity) (sub_nonpos.mpr h)
    linarith only [Barnes.D_increment n, h', hd]
  have h₂ := Real.log_lt_sub_one_of_pos (div_pos he hd) ((one_lt_div hd).mpr h₁).ne'
  rw [Real.log_div he.ne' hd.ne'] at h₂
  have hstep : Barnes.D (n+1)/Barnes.D n - 1 =
      1/(4*(n:ℝ)) - 1/(4*((n:ℝ)+1)) := by
    have hpos : 0 < (n:ℝ) := by positivity
    field_simp
    linarith only [Barnes.D_increment n]
  rw [hstep] at h₂
  unfold remainder
  rw [Nat.cast_succ]
  linarith

theorem lowerPi_step {n : ℕ} (hn : 0 < n) : lowerPi n < lowerPi (n+1) := by
  rw [lowerPi_eq hn, lowerPi_eq (Nat.succ_pos _)]
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg (remainder_step hn))) pi_pos

theorem lowerPi_increasing : StrictMono (fun n : ℕ => lowerPi (n+1)) :=
  strictMono_nat_of_lt_succ (fun n => lowerPi_step (Nat.succ_pos n))

theorem lowerPi_lt {n : ℕ} (hn : 0 < n) : lowerPi n < π :=
  (lowerPi_step hn).trans_le (lowerPi_bounds (Nat.succ_pos _)).1

theorem lowerPi_tendsto : Tendsto lowerPi atTop (𝓝 π) := by
  have hz : Tendsto (fun n : ℕ => 1/(4*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<4 by norm_num))
  unfold lowerPi
  simpa only [neg_zero,exp_zero,mul_one] using binomialPi_tendsto.mul hz.neg.rexp

theorem lowerPi_inner {n : ℕ} (hn : 1000000 ≤ n) :
    piHat < lowerPi n ∧ lowerPi n < π := by
  have hp : 0 < n := by omega
  refine ⟨?_,lowerPi_lt hp⟩
  have h : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hcube := pow_le_pow_left₀ (by norm_num) h 3
  have hd : π/(96*(n:ℝ)^3) < 4/10^20 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_bounds.2,hcube]
  linarith only [piHat_gap_precise.1,(lowerPi_bounds hp).2,hd]

/-- The portion of the quartic between the nearby crossing and e. -/
def arc := Icc (rightInput π) (exp 1)
def band := Icc piHat π

theorem upper_in_band {x : ℝ} (hx : x ∈ arc) : upper x ∈ band := by
  have h := (right_branch pi_right).1.le
  have hx' := h.trans hx.1
  have he := hx'.trans hx.2
  constructor
  · rw [← upper_e]
    exact upper_decreasing.antitoneOn hx' he hx.2
  · exact (upper_decreasing.antitoneOn h hx' hx.1).trans_eq right_pi.1

theorem band_small {y : ℝ} (h : y ∈ band) : 3.14 ≤ y ∧ y ≤ 3.142 := by
  constructor <;> linarith only [h.1,h.2,piHat_bounds.1,pi_bounds.2]

theorem on_arc {y : ℝ} (h : y ∈ band) :
    rightInput y ∈ arc ∧ upper (rightInput y) = y := by
  have h' := band_small h
  have hr := right_branch (y := y) (by constructor <;> linarith)
  have hl := right_branch pi_right
  have he : 5/2 ≤ exp 1 := by linarith only [exp_one_bounds.1]
  refine ⟨⟨?_,?_⟩,hr.2⟩
  · by_contra! hlt
    have H := upper_decreasing hr.1.le hl.1.le hlt
    linarith only [H,hl.2,hr.2,h.2]
  · by_contra! hlt
    have H := upper_decreasing he hr.1.le hlt
    linarith only [H,upper_e,hr.2,h.1]

theorem arc_small {x : ℝ} (h : x ∈ arc) : 2.718 ≤ x ∧ x ≤ 2.719 := by
  constructor <;> linarith only [h.1,h.2,exp_one_bounds.1,exp_one_bounds.2,right_pi.2.2]

theorem right_decreasing : StrictAntiOn rightInput band := by
  intro x hx y hy h
  obtain ⟨h₁,hx'⟩ := on_arc hx
  obtain ⟨h₂,hy'⟩ := on_arc hy
  have hlo := (right_branch pi_right).1.le
  by_contra! ht
  have hle := upper_decreasing.antitoneOn (hlo.trans h₁.1) (hlo.trans h₂.1) ht
  linarith only [hle,hx',hy',h]

end FieldTarget.CylinderThesis.MemeFrame
