import EllipseMixed

/-!
The mixed difference is a nonnegative count. At all positive levels it
vanishes exactly when both original shells are empty.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse

theorem mass_nonneg (n : ℤ) : 0 ≤ mass n := by unfold mass reps;positivity

theorem rise_good {q : ℕ} (hq : 2 ≤ q) (h : Balance q) (n : ℕ) (hn : 0 < n) :
    0 ≤ rise q n ∧ (rise q n = 0 ↔ mass n = 0) := by
  have hq' : (q:ℤ) ≠ 0 := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : q ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have lt : m < q*m := by nlinarith
      have hb := ih m lt hm
      have ha := mass_nonneg m
      rw [Nat.cast_mul,mass_step hq' h]
      unfold rise at hb ⊢
      omega
    · have h' : ¬(q:ℤ) ∣ n := by exact_mod_cast hd
      rw [mass_away hq' h h']
      exact ⟨mass_nonneg _,Iff.rfl⟩

theorem zero_step {q : ℕ} (hq : 2 ≤ q) (h : Balance q) (n : ℕ) (hn : 0 < n) :
    mass ((q:ℤ)*n) = 0 ↔ mass n = 0 := by
  have h₁ := rise_good hq h n hn
  have h₂ := mass_nonneg n
  unfold rise at h₁
  omega

theorem mixed_good (n : ℕ) (hn : 0 < n) :
    0 ≤ mixedRise n ∧ (mixedRise n = 0 ↔ mass n = 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₂ : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h₂
      have hm := ih m (by omega) (by omega)
      have hj := zero_step (q:=2) (by decide) two_balance m (by omega)
      rw [Nat.cast_mul,Nat.cast_ofNat,mixed_two]
      norm_num at hj
      exact ⟨hm.1,hm.2.trans hj.symm⟩
    by_cases h₃ : 3 ∣ n
    · obtain ⟨m,rfl⟩ := h₃
      have hm := ih m (by omega) (by omega)
      have hj := zero_step (q:=3) (by decide) three_balance m (by omega)
      rw [Nat.cast_mul,Nat.cast_ofNat,mixed_three]
      norm_num at hj
      exact ⟨hm.1,hm.2.trans hj.symm⟩
    have h₂' : ¬(2:ℤ) ∣ n := by exact_mod_cast h₂
    have h₃' : ¬(3:ℤ) ∣ n := by exact_mod_cast h₃
    rw [(mixed_away h₂' h₃').1]
    exact ⟨mass_nonneg _,Iff.rfl⟩

#print axioms rise_good
#print axioms zero_step
#print axioms mixed_good
end FieldTarget.CylinderThesis.Ellipse
