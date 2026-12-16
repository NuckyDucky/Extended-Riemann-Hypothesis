import DottieWords

/-!
Coordinates for the explicit Hamilton family. On this surface P has equal
real and i components. Q is recovered by a left quarter turn. Retaining the
two signed components, rather than just their length, recovers the pair.
-/
noncomputable section
namespace FieldTarget.Spire
open SuperZeta.Dottie Real

def readFrame (z : H × H) : ℝ × ℝ × ℝ := (z.1.re,z.1.imJ,z.1.imK)
def fromFrame (v : ℝ × ℝ × ℝ) : H × H :=
  (first v.1 v.2.1 v.2.2,second v.1 v.2.1 v.2.2)

theorem recover_frame (y a b c : ℝ) :
    fromFrame (readFrame (point y a b c)) = point y a b c := by
  apply Prod.ext <;> apply Quaternion.ext <;> simp [readFrame,fromFrame,point,first,second]

theorem quarter_turn (y a b c : ℝ) :
    (point y a b c).2 = -param 1 * (point y a b c).1 := by
  apply Quaternion.ext <;> simp [param,point,first,second]

theorem signed_turn (y a b c : ℝ) :
    normal (point y a b c).2 = -Complex.I * normal (point y a b c).1 := by
  rw [quarter_turn,show -param 1 = put (-Complex.I) by
    apply Quaternion.ext <;> simp [param,put],normal_left]

/-- Metric for the state-space rendering, with a factor √2 on the axial coordinate. -/
theorem frame_distance (x j k u v w : ℝ) :
    Quaternion.normSq (first x j k - first u v w) =
      2*(x-u)^2 + (j-v)^2 + (k-w)^2 := by
  simp [Quaternion.normSq_def',first]
  ring

def flat (x : H) : ℂ := ⟨x.re,x.imI⟩

theorem hidden_angle (y a b c v w : ℝ) :
    flat (point y a b c).1 = flat (point y a v w).1 ∧
    flat (point y a b c).2 = flat (point y a v w).2 := by
  constructor <;> rfl

theorem missing_radius (y a b c : ℝ) :
    Quaternion.normSq ((point y a b c).1 - put (flat (point y a b c).1)) =
      (b^2+c^2)/y^2 := by
  simp [Quaternion.normSq_def',point,first,put,flat]
  ring

/-- At the fold the planar fixed state is distinct from the projection of
every point of the new family. -/
theorem separate_center {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (y a b c : ℝ) : (phasePair d).1 ≠ flat (point y a b c).1 := by
  have h := before_quarter hd he
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hd.1.le
    (show π/4 ≤ π/2 by linarith [pi_pos]) h
  have h₂ := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ d by linarith [pi_pos,hd.1]) (by linarith [pi_pos]) h
  rw [Real.cos_pi_div_four] at h₁
  rw [Real.sin_pi_div_four] at h₂
  have h₃ : (phasePair d).1.im < (phasePair d).1.re := by
    simp [phasePair,upperLog,Complex.exp_re,Complex.exp_im]
    exact mul_lt_mul_of_pos_left (h₂.trans h₁) (Real.exp_pos _)
  intro e
  rw [e] at h₃
  exact lt_irrefl _ h₃

end FieldTarget.Spire
end

#print axioms FieldTarget.Spire.recover_frame
#print axioms FieldTarget.Spire.signed_turn
#print axioms FieldTarget.Spire.frame_distance
#print axioms FieldTarget.Spire.hidden_angle
#print axioms FieldTarget.Spire.missing_radius
#print axioms FieldTarget.Spire.separate_center
