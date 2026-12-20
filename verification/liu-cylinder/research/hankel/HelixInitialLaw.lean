import HelixRedistribution
import HelixOriginStep

/-! The initial majority depends only on the part of the half-height
prime to three. The size of its margin equals a reduced residual count. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
variable {N m : ℕ} {ps : List ℕ} {e : ℤ}

theorem initial_reduced (hi : independent ps) (k : ℕ)
    (hm : 0 < m) (h3 : ¬3 ∣ m) (he : e = 1 ∨ e = -1) :
    (firstSet ps (3^k*m) (tone (chi m * e))).ncard =
      (shade ps m (tone e)).ncard := by
  have hx : chi m * e = 1 ∨ chi m * e = -1 := by
    rcases chi_unit h3 with h|h <;> rw [h] <;> omega
  have h2 : chi m * (chi m * e) = e := by
    rcases chi_unit h3 with h|h <;> rw [h] <;> ring
  have h0 := redistribute hi 0 hm h3 hx
  simp only [h2,pow_zero,one_mul,bin,zero_add,Nat.choose_self] at h0
  rw [h0,first_count hi (by positivity),first_count hi hm,
    origin_sum _ (by positivity) hx,origin_sum _ hm hx,sign_without_three k hm hx]

theorem reduced_majority (hi : independent ps) (hd : 0 < ps.length) (k : ℕ)
    (hm : 0 < m) (h3 : ¬3 ∣ m) :
    (firstSet ps (3^k*m) (tone (-chi m))).ncard <
      (firstSet ps (3^k*m) (tone (chi m))).ncard := by
  have ha := initial_reduced hi k hm h3 (show (1:ℤ) = 1 ∨ (1:ℤ) = -1 from Or.inl rfl)
  have hb := initial_reduced hi k hm h3 (show (-1:ℤ) = 1 ∨ (-1:ℤ) = -1 from Or.inr rfl)
  have hp : tone 1 = (0 < ·) := by funext z;simp [tone]
  have hn : tone (-1) = (· < 0) := by funext z;simp [tone]
  rw [mul_one,hp] at ha
  rw [mul_neg_one,hn] at hb
  rw [ha,hb]
  exact positive_wins hi hd hm

theorem initial_law (hi : independent ps) (hd : 0 < ps.length) (hN : 0 < N) :
    ∃ k m : ℕ, 0 < m ∧ ¬3 ∣ m ∧ N = 3^k*m ∧
      (firstSet ps N (tone (-chi m))).ncard < (firstSet ps N (tone (chi m))).ncard ∧
      ∀ e : ℤ, e = 1 ∨ e = -1 →
      (shade ps N (tone (chi m * e))).ncard = bin ps.length k * (firstSet ps N (tone e)).ncard := by
  obtain ⟨k,m,h3,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' 3 (by decide)
  have hm : 0 < m := Nat.pos_of_mul_pos_left hN
  exact ⟨k,m,hm,h3,rfl,reduced_majority hi hd k hm h3,fun _ he => redistribute hi k hm h3 he⟩

#print axioms initial_reduced
#print axioms reduced_majority
#print axioms initial_law
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
