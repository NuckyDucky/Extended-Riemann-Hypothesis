import DottieShell

/-! The scalar height extends to a sphere if the original vertical reference
is held fixed. Its pure imaginary equator has actual fixed circles after an
axis change. Their period is one, so a marked return does not follow. -/
noncomputable section
namespace FieldTarget.Spire
open Real Set SuperZeta.StirlingCorrection

def turn (u x : H) := u*x*u⁻¹
def move (u : H) (z : H × H) := (turn u z.1,turn u z.2)

theorem turn_injective {u : H} (hu : u ≠ 0) : Function.Injective (turn u) := by
  intro x y h
  exact mul_left_cancel₀ hu (mul_right_cancel₀ (inv_ne_zero hu) h)

theorem turn_step {u L M : H} (hu : u ≠ 0) (he : u*L = M*u) (x : H) :
    turn u (NormedSpace.exp (L*x)) = NormedSpace.exp (M * turn u x) := by
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  have hs : SemiconjBy u (L*x) (M * turn u x) := by
    change u*(L*x) = M * (u*x*u⁻¹) * u
    rw [← mul_assoc,he,mul_assoc,mul_assoc M,mul_assoc (u*x),inv_mul_cancel₀ hu,mul_one]
  rw [turn,hs.exp_right.eq,mul_assoc,mul_inv_cancel₀ hu,mul_one]

theorem move_step {u L M : H} (hu : u ≠ 0) (he : u*L = M*u) (z : H × H) :
    move u (step L z) = step M (move u z) := by
  exact Prod.ext (turn_step hu he _) (turn_step hu (show u*(-L) = -M*u by
    rw [mul_neg,neg_mul,he]) _)

theorem tilted (j k : ℝ) (h : j^2+k^2 = archivedDottieFlank^2) :
    let L := radial 0 archivedDottieMidIm j k
    2*π/log (‖L‖^320 / archivedDottieMidIm^320) = dottieHeight ∧
    ∃ r ∈ Ioo (π/4) (π/2), ∃ u : H, u ≠ 0 ∧
      (∀ b c : ℝ, b^2+c^2 = r^2 - (rise r)^2 →
        let z := move u (point (level r) (rise r) b c)
        step L z = z) ∧
      Function.Injective (fun t : ℝ × ℝ =>
        move u (point (level r) (rise r) t.1 t.2)) := by
  intro L
  refine ⟨sphere_height _ _ _ (by simpa using h),?_⟩
  let y := archivedDottieMidIm
  let Y := √(y^2+archivedDottieFlank^2)
  have hy : 0 < y := by norm_num [y,archivedDottieMidIm]
  have hY : Y^2 = y^2+archivedDottieFlank^2 := Real.sq_sqrt (by positivity)
  have hlo : y ≤ Y := by
    exact (Real.le_sqrt hy.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hhi : Y < π/2 := by
    apply lt_trans _ (show (1:ℝ) < π/2 by linarith [Real.pi_gt_three])
    unfold Y
    rw [Real.sqrt_lt (by positivity) (by norm_num)]
    norm_num [y,archivedDottieMidIm,archivedDottieFlank]
  obtain ⟨r,hr,hlev⟩ := ring_from_mid hlo hhi
  let u := param Y + L
  have hu : u ≠ 0 := by
    intro hz
    have hg := congrArg (fun q : H => q.imI) hz
    change Y + y = 0 at hg
    linarith
  have ha : u * param (level r) = L*u := by
    rw [hlev]
    change (param Y + radial 0 y j k)*param Y = radial 0 y j k*(param Y + radial 0 y j k)
    apply Quaternion.ext <;> simp [param,radial] <;> nlinarith
  refine ⟨r,hr,u,hu,?_,?_⟩
  · intro b c hbc
    dsimp only
    rw [← move_step hu ha,fixed hr b c hbc]
  · intro v w e
    apply point_injective (level r) (rise r) (by rw [hlev]; linarith)
    apply Prod.ext
    · exact turn_injective hu (congrArg Prod.fst e)
    · exact turn_injective hu (congrArg Prod.snd e)

theorem fixed_clock {L : H} {z : H × H} (hz : step L z = z) :
    Function.minimalPeriod (step L) z = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hz

/-- If the new axis supplies its own reference length, its relative
increment on the pure imaginary equator is zero. -/
theorem moving_reference (y j k : ℝ) (hy : 0 < y) (n : ℕ) :
    log (‖radial 0 y j k‖^n / (√(y^2+j^2+k^2))^n) = 0 := by
  have he : ‖radial 0 y j k‖ = √(y^2+j^2+k^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),sq,← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def',radial,pow_two]
  rw [he,div_self (by positivity),Real.log_one]

end FieldTarget.Spire
end
#print axioms FieldTarget.Spire.move_step
#print axioms FieldTarget.Spire.tilted
#print axioms FieldTarget.Spire.moving_reference
#print axioms FieldTarget.Spire.fixed_clock
