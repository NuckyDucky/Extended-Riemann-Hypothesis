import EllipseCurvature

/-!
Combine two full turns. The signed difference returns on each axis.
The common rise varies linearly along the other axis. These identities
apply even when the base level is divisible by 2 or 3.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse

def mixedRise (n : ℤ) := rise 2 (3*n) - rise 2 n
def sumRise (n : ℤ) := rise 2 n + rise 3 n

theorem mixed' (n : ℤ) : mixedRise n = rise 3 (2*n) - rise 3 n := by
  unfold mixedRise rise
  rw [show 2*(3*n) = 3*(2*n) by ring]
  ring

theorem mixed_two (n : ℤ) : mixedRise (2*n) = mixedRise n := by
  rw [mixedRise,mixedRise,show 3*(2*n) = 2*(3*n) by ring,
    mass_step (by decide) two_balance,mass_step (by decide) two_balance]

theorem mixed_three (n : ℤ) : mixedRise (3*n) = mixedRise n := by
  rw [mixed',mixed',show 2*(3*n) = 3*(2*n) by ring,
    mass_step (by decide) three_balance,mass_step (by decide) three_balance]

theorem mixed_away {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) :
    mixedRise n = mass n ∧ sumRise n = 2*mass n := by
  have h := mass_away (by decide) two_balance (show ¬2 ∣ 3*n by omega)
  have ha := mass_away (by decide) two_balance h₂
  have hb := mass_away (by decide) three_balance h₃
  unfold mixedRise sumRise
  rw [h,ha,hb]
  unfold rise at hb
  omega

theorem mixed_grid (n : ℤ) (i j : ℕ) :
    mass (2^i*(3^j*n)) = mass n + (i:ℤ)*rise 2 n + (j:ℤ)*rise 3 n +
      (i:ℤ)*(j:ℤ)*mixedRise n := by
  have h : rise 2 (3^j*n) = rise 2 n + (j:ℤ)*mixedRise n := by
    rw [mixed']
    unfold rise
    rw [show 2*(3^j*n) = 3^j*(2*n) by ring,
      (mass_iter (by decide) three_balance _ _).1,(mass_iter (by decide) three_balance _ _).1]
    unfold rise
    ring
  rw [(mass_iter (by decide) two_balance _ _).1,h,(mass_iter (by decide) three_balance _ _).1]
  ring

theorem returns_iter {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) (i : ℕ) :
    diff ((q^3)^i*n) = diff n := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,returns hq h,ih]

theorem turn_grid (n : ℤ) (i j : ℕ) :
    diff (8^i*(27^j*n)) = diff n ∧
    reps A (8^i*(27^j*n)) = reps A n + (i:ℤ)*rise 2 n + (j:ℤ)*rise 3 n +
      3*(i:ℤ)*(j:ℤ)*mixedRise n ∧
    reps B (8^i*(27^j*n)) = reps B n + (i:ℤ)*rise 2 n + (j:ℤ)*rise 3 n +
      3*(i:ℤ)*(j:ℤ)*mixedRise n := by
  have hd : diff (8^i*(27^j*n)) = diff n :=
    (returns_iter (by decide) two_balance _ i).trans (returns_iter (by decide) three_balance _ j)
  refine ⟨hd,?_⟩
  have hm := mixed_grid n (3*i) (3*j)
  rw [pow_mul,pow_mul] at hm
  norm_num at hm
  unfold diff at hd
  unfold mass at hm
  constructor <;> linarith only [hd,hm]

theorem diagonal (n : ℤ) (k : ℕ) :
    reps A (216^k*n) = reps A n + (k:ℤ)*sumRise n + 3*(k:ℤ)^2*mixedRise n := by
  rw [show (216:ℤ) = 8*27 by decide,mul_pow,mul_assoc,(turn_grid n k k).2.1,sumRise]
  ring

theorem step216 (n : ℤ) :
    mixedRise (216*n) = mixedRise n ∧ sumRise (216*n) = sumRise n + 6*mixedRise n ∧
    reps A (216*n) = reps A n + sumRise n + 3*mixedRise n := by
  have he : mixedRise (216*n) = mixedRise n := by
    rw [show 216*n = 2*(2*(2*(3*(3*(3*n))))) by ring]
    simp only [mixed_two,mixed_three]
  have h₁ := diagonal n 1
  have h₂ := diagonal n 2
  have h₃ := diagonal (216*n) 1
  rw [he] at h₃
  rw [pow_two,mul_assoc] at h₂
  push_cast at h₁ h₂ h₃
  exact ⟨he,by linarith,by linarith⟩

theorem diagonal_second (n : ℤ) :
    reps A (216*(216*n)) - 2 * reps A (216*n) + reps A n = 6 * mixedRise n := by
  obtain ⟨h₁,h₂,h₃⟩ := step216 n
  rw [(step216 (216*n)).2.2,h₁,h₂,h₃]
  ring

theorem diagonal_third (n : ℤ) :
    reps A (216*(216*(216*n))) - 3 * reps A (216*(216*n)) +
      3 * reps A (216*n) - reps A n = 0 := by
  have h := diagonal_second (216*n)
  rw [(step216 n).1] at h
  linarith only [h,diagonal_second n]

#print axioms mixed_grid
#print axioms turn_grid
#print axioms diagonal
#print axioms step216
#print axioms diagonal_second
#print axioms diagonal_third
end FieldTarget.CylinderThesis.Ellipse
