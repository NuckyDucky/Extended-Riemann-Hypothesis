import DottieShadow
import CylinderDualPlanimeter

/-!
One physical reference axis reads both signed transverse coordinates of the
explicit pair. A finite experiment uses changes of log lengths, and an exact
dual-number computation gives the same result from the unperturbed state.
These probes require the state before loss of its transverse components.
-/
noncomputable section
namespace FieldTarget.Spire
open Real
open scoped DualNumber

def axisJ : H := ⟨0,0,1,0⟩

def signedFrame (z : H × H) := (z.1.re,z.1.imJ,z.2.imJ)

theorem one_axis (y a b c : ℝ) :
    fromFrame (signedFrame (point y a b c)) = point y a b c :=
  recover_frame y a b c

/-- Both evaluations start from the same state. The second slot has
the opposite sign because the common parameter changes sign there. -/
def reading (L : H) (z : H × H) : ℝ × ℝ :=
  (Real.log ‖(step L z).1‖, Real.log ‖(step L z).2‖)

theorem log_norm (x : H) : Real.log ‖NormedSpace.exp x‖ = x.re := by
  rw [Quaternion.norm_exp,← Real.exp_eq_exp_ℝ,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.log_exp]

theorem response (L : H) (z : H × H) (t : ℝ) :
    reading (L + t • axisJ) z - reading L z = (-(t*z.2.imJ),t*z.1.imJ) := by
  simp only [reading,step,log_norm]
  apply Prod.ext <;> simp [axisJ] <;> ring

def probe (L : H) (z : H × H) (t : ℝ) : ℝ × ℝ × ℝ :=
  let Δ := reading (L + t • axisJ) z - reading L z
  (z.1.re,Δ.2/t,-Δ.1/t)

theorem probe_reads (L : H) (z : H × H) {t : ℝ} (ht : t ≠ 0) :
    probe L z t = signedFrame z := by
  simp [probe,response,signedFrame,ht]

theorem probe_recovers (L : H) (y a b c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    fromFrame (probe L (point y a b c) t) = point y a b c := by
  rw [probe_reads _ _ ht,one_axis]

def liftJ (L : H) : DualNumber H := ⟨L,axisJ⟩
def plain (x : H) : DualNumber H := ⟨x,0⟩

theorem actual_mark (L : H) :
    liftJ L = plain L + ε * plain axisJ := by
  apply TrivSqZeroExt.ext
  · change L = L + 0 * axisJ
    simp
  · rw [TrivSqZeroExt.snd_add,DualNumber.snd_mul]
    change axisJ = 0 + (0*0 + 1*axisJ)
    simp

theorem nonzero_mark : liftJ 0 ≠ 0 := by
  intro h
  have e := congrArg (fun z : DualNumber H => z.snd.imJ) h
  exact one_ne_zero (show (1 : ℝ) = 0 from e)

theorem j_nilpotent : (liftJ 0)^2 = 0 := by
  rw [pow_two]
  apply TrivSqZeroExt.ext
  · exact zero_mul _
  · rw [DualNumber.snd_mul]
    change (0:H)*axisJ + axisJ*0 = 0
    simp

/-- Apply log_norm first. Only the real components of the two ordered
exponents remain, so the square-zero calculation involves multiplication. -/
def tagged (L : H) (z : H × H) : DualNumber H × DualNumber H :=
  (liftJ L * plain z.2, -(liftJ L * plain z.1))

theorem base_unchanged (L : H) (z : H × H) :
    ((tagged L z).1.fst.re,(tagged L z).2.fst.re) = reading L z := by
  simp only [reading,step,log_norm,tagged]
  rw [neg_mul]
  rfl

theorem tag_signed (L : H) (z : H × H) :
    ((tagged L z).1.snd.re,(tagged L z).2.snd.re) = (-z.2.imJ,z.1.imJ) := by
  have s (x : H) : (liftJ L * plain x).snd = axisJ*x := by
    rw [DualNumber.snd_mul]
    change L*0 + axisJ*x = axisJ*x
    simp
  simp only [tagged,TrivSqZeroExt.snd_neg,s]
  simp [axisJ]

theorem tag_recovers (L : H) (y a b c : ℝ) :
    let z := point y a b c
    let t := tagged L z
    fromFrame (z.1.re,t.2.snd.re,-t.1.snd.re) = z := by
  intro z t
  obtain ⟨hu,hv⟩ := Prod.mk.inj (tag_signed L z)
  dsimp only [t]
  rw [hv,hu,neg_neg]
  exact one_axis _ _ _ _

/-- A single right multiplication by −j can also retain both signed
components of an arbitrary quaternion before projection. -/
theorem mark_right (x : H) : flat (x * (-axisJ)) = normal x := by
  apply Complex.ext <;> simp [flat,normal,axisJ]

end FieldTarget.Spire
end
#print axioms FieldTarget.Spire.one_axis
#print axioms FieldTarget.Spire.response
#print axioms FieldTarget.Spire.probe_recovers
#print axioms FieldTarget.Spire.actual_mark
#print axioms FieldTarget.Spire.nonzero_mark
#print axioms FieldTarget.Spire.j_nilpotent
#print axioms FieldTarget.Spire.base_unchanged
#print axioms FieldTarget.Spire.tag_recovers
#print axioms FieldTarget.Spire.mark_right
