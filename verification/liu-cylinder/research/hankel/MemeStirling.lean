import MemeLimit
import SuperZeta.StirlingCorrection
import SuperZeta.QuartetRadius

/-!
Two occurrences of π in the original quartet normalization and a sequence
on the older quartic. The binomial inputs contain no π or exp 1.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta SuperZeta.Meme SuperZeta.QuartetRadius Set Filter Topology Real

def binomialPi (n : ℕ) : ℝ := 1 / (n * Barnes.B n ^ 2)

theorem binomialPi_eq (n : ℕ) : binomialPi n = π / Barnes.D n := by
  unfold binomialPi Barnes.D
  rw [mul_assoc, ← div_div π π, div_self pi_ne_zero]

theorem binomialPi_tendsto : Tendsto binomialPi atTop (𝓝 π) := by
  simpa only [div_one] using
    ((tendsto_const_nhds (x := π)).div Barnes.D_tendsto one_ne_zero).congr
      (fun n => (binomialPi_eq n).symm)

theorem binomialPi_gt {n : ℕ} (hn : 0 < n) : π < binomialPi n := by
  have hd := StirlingCorrection.D_pos hn
  have h : Barnes.D n < 1 := by
    by_contra! he
    have h' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
      (sub_nonpos.mpr he)
    linarith only [(Barnes.quarter_bounds n).1, hd, h']
  rw [binomialPi_eq, lt_div_iff₀ hd]
  nlinarith only [mul_pos pi_pos (sub_pos.mpr h)]

/-- The exact correction already available in the Stirling result. -/
theorem binomialPi_corrected {n : ℕ} (hn : 0 < n) :
    binomialPi n * exp (-StirlingCorrection.laplace n) = π := by
  rw [binomialPi_eq, ← StirlingCorrection.log_D_eq_neg_laplace hn,
    Real.exp_log (StirlingCorrection.D_pos hn), div_mul_cancel₀ _ (StirlingCorrection.D_pos hn).ne']

theorem binomialPi_error :
    Tendsto (fun n : ℕ => n * (binomialPi n - π)) atTop (𝓝 (π/4)) := by
  have ht := (Barnes.quarter_limit.const_mul π).div Barnes.D_tendsto one_ne_zero
  apply (show Tendsto (fun n : ℕ => π*(n*(1-Barnes.D n))/Barnes.D n)
    atTop (𝓝 (π/4)) by simpa only [Pi.div_def,div_one,mul_one_div] using ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [binomialPi_eq]
  have hd := StirlingCorrection.D_pos hn
  field_simp

theorem using_piHat :
    Tendsto (fun n : ℕ => piHat * n * Barnes.B n ^ 2) atTop (𝓝 (piHat/π)) ∧ piHat/π < 1 := by
  constructor
  · apply (show Tendsto (fun n => piHat / π * Barnes.D n) atTop (𝓝 (piHat/π)) by
      simpa using Barnes.D_tendsto.const_mul (piHat/π)).congr
    intro n
    unfold Barnes.D
    field_simp [pi_ne_zero]
  · rw [div_lt_iff₀ pi_pos]
    linarith only [piHat_gap_precise.1]

theorem radiusPi_tendsto {t : ℕ → ℝ}
    (roots : ∀ n, 0<n → 0<t n ∧ level (t n)=2*π*n) :
    Tendsto (fun n : ℕ => radius (t n)/(2*n)) atTop (𝓝 π) := by
  have ht := ((radial_error roots).div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<2 by norm_num))).add
      (tendsto_const_nhds (x := π))
  apply (show Tendsto (fun n : ℕ => (radius (t n)-2*π*n)/(2*n)+π)
    atTop (𝓝 π) by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  field_simp [show (n:ℝ) ≠ 0 by positivity]
  ring

theorem quartet_exists :
    ∃ t : ℕ → ℝ, (∀ n, 0<n → Quartet.characteristic (polarPhase (t n))) ∧
      Tendsto (fun n : ℕ => radius (t n)/(2*n)) atTop (𝓝 π) ∧
      Tendsto (fun n : ℕ => n*(1-radius (t n)*Barnes.B n^2/2)) atTop (𝓝 (1/4:ℝ)) := by
  obtain ⟨t,h,_⟩ := exists_characteristic_quarter
  have roots : ∀ n, 0<n → 0<t n ∧ level (t n)=2*π*n :=
    fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩
  exact ⟨t,fun n hn => (h n hn).2.2,radiusPi_tendsto roots,quartet_quarter_limit roots⟩

theorem lift_pi_sequence {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 π)) :
    Tendsto (fun n => rightInput (s n)) atTop (𝓝 (rightInput π)) ∧
    (∀ᶠ n in atTop, upper (rightInput (s n)) = s n) ∧
    Tendsto (fun n => upper (rightInput (s n))) atTop (𝓝 π) := by
  have ht := (continuousAt_right pi_right.1).tendsto.comp hs
  have hmem := hs.eventually (Icc_mem_nhds (show (3:ℝ)<π by linarith only [pi_bounds.1])
    (show π < 16/5 by linarith only [pi_bounds.2]))
  have he : ∀ᶠ n in atTop, upper (rightInput (s n)) = s n := by
    filter_upwards [hmem] with n hn using (right_branch hn).2
  exact ⟨ht,he,hs.congr' (he.mono (fun _ h => h.symm))⟩

theorem binomial_on_quartic :
    Tendsto (fun n => rightInput (binomialPi n)) atTop (𝓝 (rightInput π)) ∧
    Tendsto (fun n => upper (rightInput (binomialPi n))) atTop (𝓝 π) ∧
    (∀ᶠ n in atTop, upper (rightInput (binomialPi n)) = binomialPi n ∧
      π < upper (rightInput (binomialPi n))) := by
  obtain ⟨hx,he,hy⟩ := lift_pi_sequence binomialPi_tendsto
  refine ⟨hx,hy,?_⟩
  filter_upwards [he, eventually_gt_atTop (0:ℕ)] with n h hn
  exact ⟨h,by rw [h]; exact binomialPi_gt hn⟩

#print axioms binomialPi_corrected
#print axioms quartet_exists
#print axioms binomial_on_quartic
end FieldTarget.CylinderThesis.MemeFrame
