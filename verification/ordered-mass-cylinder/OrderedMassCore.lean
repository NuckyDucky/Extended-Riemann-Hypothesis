import Mathlib
namespace OrderedMass
noncomputable section

def mass (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)
def clamp (a b x : ℝ) : ℝ := max a (min b x)
def gap (a b c d : ℝ) : ℝ := max 0 (max a c - min b d)

theorem mass_nonneg (a b c d : ℝ) : 0 ≤ mass a b c d := le_max_left _ _
theorem mass_comm (a b c d : ℝ) : mass a b c d = mass c d a b := by
  simp only [mass, min_comm b d, max_comm a c]

theorem clamp_bounds {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    a ≤ clamp a b x ∧ clamp a b x ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem mass_eq_clamp_sub {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    mass a b c d = clamp a b d - clamp a b c := by
  simp only [mass, clamp, min_def, max_def]
  split_ifs <;> linarith

theorem endpoint_identity {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (b-a)+(d-c)-2*mass a b c d = |a-c|+|b-d|-2*gap a b c d := by
  by_cases hac : a ≤ c
  · rw [abs_of_nonpos (sub_nonpos.mpr hac)]
    by_cases hbd : b ≤ d
    · rw [abs_of_nonpos (sub_nonpos.mpr hbd)]
      simp only [mass, gap, max_eq_right hac, min_eq_left hbd, max_def]
      split_ifs <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hbd))]
      simp only [mass, gap, max_eq_right hac, min_eq_right (le_of_not_ge hbd), max_def]
      split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hac))]
    by_cases hbd : b ≤ d
    · rw [abs_of_nonpos (sub_nonpos.mpr hbd)]
      simp only [mass, gap, max_eq_left (le_of_not_ge hac), min_eq_left hbd, max_def]
      split_ifs <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hbd))]
      simp only [mass, gap, max_eq_left (le_of_not_ge hac), min_eq_right (le_of_not_ge hbd), max_def]
      split_ifs <;> linarith

theorem endpoint_bound {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (b-a)+(d-c)-2*mass a b c d ≤ |a-c|+|b-d| := by
  rw [endpoint_identity hab hcd]
  have hg : 0 ≤ gap a b c d := le_max_left _ _
  linarith

theorem residual_identity (P N M : ℝ) :
    min P N - M = (P+N-2*M-|P-N|)/2 := by
  rcases le_total P N with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
end
end OrderedMass
#print axioms OrderedMass.mass_eq_clamp_sub
#print axioms OrderedMass.endpoint_identity
#print axioms OrderedMass.endpoint_bound
#print axioms OrderedMass.residual_identity
