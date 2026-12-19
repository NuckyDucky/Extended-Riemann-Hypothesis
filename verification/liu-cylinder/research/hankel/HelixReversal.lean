import HelixStart

/-! The starting and recovered populations reverse their strict majority
in every positive dimension along the entire family of half-heights 2·3^k. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {d k : ℕ}

theorem start_options {r : Mark d} (hr : r ∈ marks d (2*3^k))
    (hne : atStart r ≠ 0) : atStart r = 4*3^k ∨ atStart r = -(2*3^k) := by
  obtain ⟨u,c,h,hr⟩ := hr
  rw [start_color r hr] at hne ⊢
  have he : weight r.1*c*u = 2*3^k := by rwa [mul_right_comm]
  have hd : weight r.1*c ∣ 2*3^k := ⟨u,he.symm⟩
  have hc : chi (weight r.1*c) ≠ 0 := by intro h0;rw [h0,mul_zero] at hne;contradiction
  rcases color_options hd hc with h1|h2
  · rw [h1,one_mul] at he
    left
    rw [h1,he,show chi 1 = 1 by decide]
    push_cast
    ring
  · rw [h2] at he
    have hu : u = 3^k := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
    right
    rw [h2,hu,show chi 2 = -1 by decide]
    push_cast
    ring

theorem first_positive {ps : List ℕ} (hi : independent ps) (k : ℕ) :
    (firstSet ps (2*3^k) (0 < ·)).ncard = 1 := by
  rw [first_count hi (by positivity)]
  have he : rawMarks ps.length (2*3^k) (0 < ·) =
      rawMarks ps.length (2*3^k) (· = 2*((2*3^k:ℕ):ℤ)*chi 1) := by
    ext r
    simp only [rawMarks,Set.mem_ofPred_eq,show chi 1 = 1 by decide]
    push_cast
    apply and_congr_right
    intro hr
    have h0 : (0:ℤ) < 3^k := by positivity
    constructor
    · intro hp
      have := start_options hr (ne_of_gt hp)
      omega
    · intro hp
      omega
  have hs := start_amplitude (d:=ps.length) (show 0 < 2*3^k by positivity) (by decide : chi 1 ≠ 0)
  rw [mul_one] at hs
  rw [he,hs,
    start_class_count _ _ (by decide),show (3:ℕ)*1 = 3^1 by decide,quiet_three]
  simp [lag,bin]

theorem first_negative {ps : List ℕ} (hi : independent ps) (k : ℕ) :
    (firstSet ps (2*3^k) (· < 0)).ncard = ps.length + 1 := by
  rw [first_count hi (by positivity)]
  have he : rawMarks ps.length (2*3^k) (· < 0) =
      rawMarks ps.length (2*3^k) (· = 2*((3^k:ℕ):ℤ)*chi 2) := by
    ext r
    simp only [rawMarks,Set.mem_ofPred_eq,show chi 2 = -1 by decide]
    push_cast
    apply and_congr_right
    intro hr
    have h0 : (0:ℤ) < 3^k := by positivity
    constructor
    · intro hp
      have := start_options hr (ne_of_lt hp)
      omega
    · intro hp
      omega
  rw [he,mul_comm (2:ℕ) (3^k),start_amplitude (by positivity) (by decide : chi 2 ≠ 0),
    start_class_count _ _ (by decide),show (3:ℕ)*2 = 2*3^1 by decide,quiet_six]
  simp [lag,bin]

theorem reversal {ps : List ℕ} (hi : independent ps) (k : ℕ) :
    (shade ps (2*3^k) (0 < ·)).ncard =
        bin ps.length k * (firstSet ps (2*3^k) (· < 0)).ncard ∧
    (shade ps (2*3^k) (· < 0)).ncard =
        bin ps.length k * (firstSet ps (2*3^k) (0 < ·)).ncard := by
  rw [positive_count hi,negative_count hi,first_negative hi,first_positive hi,mul_one,mul_comm]
  exact ⟨rfl,rfl⟩

#print axioms start_options
#print axioms first_positive
#print axioms first_negative
#print axioms reversal
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
