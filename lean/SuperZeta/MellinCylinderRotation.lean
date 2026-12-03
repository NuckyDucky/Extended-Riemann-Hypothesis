import SuperZeta.CylinderPhase
import SuperZeta.MellinRootPeeling
import SuperZeta.PrimeCylinderMellin

namespace SuperZeta.MellinCylinderRotation
noncomputable section
open Complex Filter CylinderPhase MellinRootPeeling QuartetShiftContinuation
open scoped ComplexConjugate Topology

/-- Read the phase reference from the Mellin function after n successive subtractions. -/
def logRadius (n : ℕ) : ℝ := Real.log ‖readRoot (successiveReadings n)‖

theorem root_multiplier (n : ℕ) (h : ℝ) :
    Complex.exp (shiftRate n * (h:ℂ)) =
      (Real.exp (2*h*(upper n).arg) : ℂ) * turn (logRadius n) h := by
  rw [logRadius, recover_from_mellin_alone, turn, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;>
    simp [shiftRate, Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im] <;> ring

/-- The limiting ratio is measured from two readings of the actual Mellin residual. -/
theorem measured_shift (n : ℕ) (h : ℝ) :
    Tendsto (fun T : ℝ => successiveReadings n (T+h) / successiveReadings n T) atTop
      (𝓝 ((Real.exp (2*h*(upper n).arg) : ℂ) * turn (logRadius n) h)) := by
  rw [successive_eq_residual, ← root_multiplier]
  exact residual_shift_limit n h

/-- The slice of the finite prime-cylinder integral at any log cutoff v. -/
theorem cylinder_slice_shift (v T h : ℝ) :
    Complex.exp (-PrimeCylinderMellin.spectral (T+h)*(v:ℂ)) =
      Complex.exp (-PrimeCylinderMellin.spectral T*(v:ℂ)) * turn v h := by
  rw [turn, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [PrimeCylinderMellin.spectral, Complex.mul_re, Complex.mul_im]
  ring

/-- Compare the cylinder's height ratio with the conjugate of the root's unit turn. -/
theorem cylinder_root_projection (n : ℕ) (v T h : ℝ) :
    ((Complex.exp (-PrimeCylinderMellin.spectral (T+h)*(v:ℂ)) /
      Complex.exp (-PrimeCylinderMellin.spectral T*(v:ℂ))) *
      conj (turn (logRadius n) h)).re = projection (logRadius n) h v := by
  rw [cylinder_slice_shift, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), relative_turn_re]

/-- The horizontal quartet strip and the vertical root bound locate the
actual modulus within a bounded distance of its nominal real location. -/
theorem recovered_radius_strip (n : ℕ) :
    Real.pi*((n:ℝ)+1)-Real.pi/2 ≤ ‖readRoot (successiveReadings n)‖ ∧
    ‖readRoot (successiveReadings n)‖ ≤ Real.pi*((n:ℝ)+1)+1 := by
  rw [recover_from_mellin_alone]
  let t := UnitSpectrum.levelHeight n
  have ht : 0 < t := (UnitSpectrum.levelHeight_spec n).1
  have he : QuartetRadius.level t = 2*Real.pi*((n+1:ℕ):ℝ) := by
    simpa [t] using (UnitSpectrum.levelHeight_spec n).2
  have strip := QuartetShiftBounds.horizontal_strip ht he
  push_cast at strip
  have re : (upper n).re = RootBounds.x t := rfl
  have im : (upper n).im = t := rfl
  have hsq := Complex.sq_norm (upper n)
  rw [Complex.normSq_apply, re, im] at hsq
  have hr := upper_re_pos n
  rw [re] at hr
  have hr' : ‖upper n‖ ≤ RootBounds.x t + 1 := by
    nlinarith only [hsq, RootBounds.height_bound ht, hr, norm_nonneg (upper n)]
  exact ⟨strip.1.trans (re ▸ Complex.re_le_norm _), by linarith [strip.2]⟩

/-- The nearest positive quartet rank, expressed as a zero-based index for x > pi. -/
def nearestRank (x : ℝ) : ℕ := ⌊x / Real.pi + 1/2⌋₊ - 1

theorem nearest_root_bound (x : ℝ) (hx : Real.pi < x) :
    |logRadius (nearestRank x) - Real.log x| ≤ Real.pi/(x-Real.pi) := by
  let k : ℕ := ⌊x / Real.pi + 1/2⌋₊
  have hπ := Real.pi_pos
  have hx0 := hπ.trans hx
  have hhalf : 1 < x / Real.pi := (one_lt_div hπ).mpr hx
  have hfloor : (k:ℝ) ≤ x/Real.pi+1/2 := Nat.floor_le (by linarith)
  have hceil : x/Real.pi+1/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 0 < k := by
    by_contra! h
    have hz : k=0 := by omega
    rw [hz] at hceil
    norm_num at hceil
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hn] at hfloor hceil
  push_cast at hfloor hceil
  have hlow : ((n:ℝ)+1-1/2)*Real.pi ≤ x := (le_div_iff₀ hπ).mp (by linarith)
  have hhigh : x ≤ ((n:ℝ)+1+1/2)*Real.pi := (div_le_iff₀ hπ).mp (by linarith)
  let ρ := ‖readRoot (successiveReadings n)‖
  have hs := recovered_radius_strip n
  change _ ≤ ρ ∧ ρ ≤ _ at hs
  have lower : x-Real.pi ≤ ρ := by linarith [hs.1]
  have upper : ρ ≤ x+Real.pi := by linarith [hs.2,Real.pi_gt_three]
  have hbase : 0 < x-Real.pi := sub_pos.mpr hx
  have hρ := hbase.trans_le lower
  change |logRadius (k-1) - Real.log x| ≤ _
  rw [hn, Nat.succ_sub_one]
  refine abs_le.mpr ⟨?_,?_⟩
  · change _ ≤ Real.log ρ - Real.log x
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hρ)
    rw [Real.log_div hx0.ne' hρ.ne'] at hlog
    have hrat : (x-ρ)/ρ ≤ Real.pi/(x-Real.pi) :=
      (div_le_div_of_nonneg_right (by linarith) hρ.le).trans
        (div_le_div_of_nonneg_left hπ.le hbase lower)
    rw [sub_div, div_self hρ.ne'] at hrat
    linarith
  · change Real.log ρ - Real.log x ≤ _
    have hlog := Real.log_le_sub_one_of_pos (div_pos hρ hx0)
    rw [Real.log_div hρ.ne' hx0.ne'] at hlog
    have hrat : (ρ-x)/x ≤ Real.pi/(x-Real.pi) :=
      (div_le_div_of_nonneg_right (by linarith) hx0.le).trans
        (div_le_div_of_nonneg_left hπ.le hbase (by linarith))
    rw [sub_div, div_self hx0.ne'] at hrat
    linarith

theorem root_near_cutoff (x : ℝ) (hx : Real.pi < x) :
    ∃ n : ℕ, |logRadius n - Real.log x| ≤ Real.pi/(x-Real.pi) :=
  ⟨nearestRank x, nearest_root_bound x hx⟩

end
end SuperZeta.MellinCylinderRotation
#print axioms SuperZeta.MellinCylinderRotation.measured_shift
#print axioms SuperZeta.MellinCylinderRotation.cylinder_slice_shift
#print axioms SuperZeta.MellinCylinderRotation.cylinder_root_projection
#print axioms SuperZeta.MellinCylinderRotation.nearest_root_bound
#print axioms SuperZeta.MellinCylinderRotation.root_near_cutoff
