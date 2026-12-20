import HelixTorus

/-!
Each individual circular reading has a signed cubic invariant. For a
nonzero orbit, equality of both readings is exactly congruence of the two
exponents modulo three. The negative of a point is never sampled.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Spin
open FieldTarget.Spire
open Triad (s ss s_pos omega omega_coords)

theorem clockwise_sq : clockwise^2 = omega := by
  rw [omega_coords]
  apply Complex.ext <;> simp [pow_two,clockwise]
  · linarith only [ss]
  · ring

theorem clockwise_cube : clockwise^3 = 1 := by
  rw [show (3:ℕ) = 2+1 by rfl,pow_succ',clockwise_sq,reverse_turn]

theorem omega_cube : omega^3 = 1 := by
  rw [←clockwise_sq,←pow_mul,mul_comm,pow_mul,clockwise_cube,one_pow]

theorem phase_grid (n : ℤ) (i j : ℕ) :
    u (read (2^i*(3^j*n))) = clockwise^(i+2*j)*u (read n) ∧
    v (read (2^i*(3^j*n))) = clockwise^(i+j)*v (read n) := by
  induction i with
  | zero =>
    simp only [pow_zero,one_mul,zero_add]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,three,(right_spin _).1,(right_spin _).2,ih.1,ih.2,
        show 2*(j+1) = 2+2*j by omega,pow_add,clockwise_sq,pow_succ',mul_assoc,mul_assoc]
      exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [pow_succ',mul_assoc,two,(left_spin _).1,(left_spin _).2,ih.1,ih.2,
      Nat.succ_add,Nat.succ_add,pow_succ' clockwise,pow_succ' clockwise,mul_assoc,mul_assoc]
    exact ⟨rfl,rfl⟩

theorem cube_grid (n : ℤ) (i j : ℕ) :
    u (read (2^i*(3^j*n)))^3 = u (read n)^3 ∧
    v (read (2^i*(3^j*n)))^3 = v (read n)^3 := by
  rw [(phase_grid n i j).1,(phase_grid n i j).2,mul_pow,mul_pow]
  have e (k : ℕ) : (clockwise^k)^3 = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,clockwise_cube,one_pow]
  simp only [e,one_mul,and_self]

theorem first_frame {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) :
    u (read n) = 4*(d n:ℂ) ∧ v (read n) = -omega*(4*(d n:ℂ)) := by
  have h₂' : ¬ (2:ℤ) ∣ 3*n := by omega
  have h : diff (6*n) = diff n := by
    rw [show 6*n = 2*(3*n) by ring,negate_away (by decide) two_balance h₂',
      negate_away (by decide) three_balance h₃,neg_neg]
  rw [omega_coords]
  constructor <;> apply Complex.ext <;>
    simp [read,encode,u,v,d,h,negate_away (by decide) two_balance h₂,
      negate_away (by decide) three_balance h₃] <;> ring

/-- Either circle on its own retains the signed value at the level with
the factors 2 and 3 stripped off, even when both original traces vanish. -/
theorem signed_cube {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) (i j : ℕ) :
    u (read (2^i*(3^j*n)))^3 = (4*(d n:ℂ))^3 ∧
    v (read (2^i*(3^j*n)))^3 = -(4*(d n:ℂ))^3 := by
  rw [(cube_grid n i j).1,(cube_grid n i j).2,(first_frame h₂ h₃).1,
    (first_frame h₂ h₃).2,mul_pow (-omega),Odd.neg_pow (by norm_num : Odd 3),omega_cube]
  simp

theorem reduce_phase (k : ℕ) : clockwise^k = clockwise^(k%3) := by
  calc
    _ = clockwise^(k%3 + 3*(k/3)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,clockwise_cube,one_pow,mul_one]

theorem phase_eq {i j : ℕ} : clockwise^i = clockwise^j ↔ i%3 = j%3 := by
  rw [reduce_phase i,reduce_phase j]
  have ha := Nat.mod_lt i (by decide : 0 < 3)
  have hb := Nat.mod_lt j (by decide : 0 < 3)
  generalize i%3 = a at *
  generalize j%3 = b at *
  have e₁ : clockwise ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [clockwise] at he
  have e₂ : omega ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    rw [omega_coords] at he
    norm_num at he
  have e₃ : clockwise ≠ omega := by
    intro h
    have he := congrArg Complex.im h
    rw [omega_coords] at he
    simp only [clockwise] at he
    linarith only [he,s_pos]
  interval_cases a <;> interval_cases b <;>
    simp [clockwise_sq,e₁,e₂,e₃,Ne.symm e₁,Ne.symm e₂,Ne.symm e₃]

theorem both_ne_zero {n : ℤ} (hn : read n ≠ 0) :
    u (read n) ≠ 0 ∧ v (read n) ≠ 0 := by
  have he : u (read n) = 0 ↔ v (read n) = 0 := by
    rw [←Complex.normSq_eq_zero,←Complex.normSq_eq_zero,equal_radii]
  have hu : u (read n) ≠ 0 := by
    intro hu
    apply hn
    apply projections
    simp only [hu,he.mp hu]
    simp [u,v]
    rfl
  exact ⟨hu,fun hv => hu (he.mpr hv)⟩

theorem same_position {n : ℤ} (hn : read n ≠ 0) (i j a b : ℕ) :
    read (2^i*(3^j*n)) = read (2^a*(3^b*n)) ↔ i%3 = a%3 ∧ j%3 = b%3 := by
  obtain ⟨hu,hv⟩ := both_ne_zero hn
  rw [← projections.eq_iff]
  simp only [Prod.mk.injEq,(phase_grid _ _ _).1,(phase_grid _ _ _).2,
    mul_left_inj' hu,mul_left_inj' hv,phase_eq]
  omega

theorem opposite_missing {n : ℤ} (hn : read n ≠ 0) (i j : ℕ) :
    read (2^i*(3^j*n)) ≠ -read n := by
  intro hh
  have he := (cube_grid n i j).1
  have hneg (w : H) : u (-w) = -u w := by
    apply Complex.ext <;> simp [u] <;> ring
  rw [hh,hneg,Odd.neg_pow (by norm_num : Odd 3)] at he
  apply pow_ne_zero 3 (both_ne_zero hn).1
  linear_combination -he / 2

#print axioms phase_grid
#print axioms signed_cube
#print axioms same_position
#print axioms opposite_missing
end FieldTarget.CylinderThesis.Ellipse.Spin
