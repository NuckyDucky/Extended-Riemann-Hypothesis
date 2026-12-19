import HelixAllTraces

/-! A single phase always determines the mass profile. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {a b u v : ℤ} {x y : Fin d → ℕ} {f g : Trace d}

/-- At a fixed height, every coordinate is determined by its rise. -/
theorem level_rise (h : a * (weight x : ℤ) = 2 * (N:ℤ)) (u : ℤ) (i : Fin d) :
    (x i : ℤ) * (level a x u (turns (nudge i 0)) - level a x u 0) = 6 * N := by
  have e := weight_on_line x 0 i 0
  rw [show Function.update (0 : Fin d → ℕ) i 0 = 0 by simp,turns_zero,add_zero] at e
  rw [level,level,nudge,weight_on_line,add_zero,e]
  rw [e] at h
  simp only [Pi.zero_apply,mul_zero,add_zero,Nat.cast_mul] at h
  simp only [Pi.zero_apply,mul_zero,add_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linear_combination 3*h

theorem level_unique (hn : 0 < N) (hf : model N x a u f) (hg : model N y b v g)
    {p q : ℤ} (he : level a x p = level b y q) :
    x = y ∧ p = q ∧ ∀ j, a * (weight (x+j) : ℤ) = b * (weight (y+j) : ℤ) := by
  have ht := congrFun he 0
  rw [level,level,add_zero,add_zero,hf.2.2.1,hg.2.2.1] at ht
  have eq := add_left_cancel ht
  refine ⟨?_,eq,?_⟩
  · funext i
    have ha := level_rise hf.2.2.1 p i
    have hb := level_rise hg.2.2.1 q i
    rw [he] at ha
    have nz : level b y q (turns (nudge i 0)) - level b y q 0 ≠ 0 := by
      intro h
      rw [h,mul_zero] at hb
      omega
    exact_mod_cast mul_right_cancel₀ nz (ha.trans hb.symm)
  · intro j
    have h := congrFun he j
    rw [level,level,eq] at h
    exact add_right_cancel h

/-- The only information lost by following one phase is the coefficient
of the signed color, precisely when that phase vanishes. -/
theorem phase_information (hn : 0 < N) (hf : model N x a u f) (hg : model N y b v g)
    {e : Fin d → ℕ} (he : phase e f = phase e g) :
    x = y ∧ chi (weight (x+e)) * u = chi (weight (y+e)) * v ∧
    ∀ j, a * (weight (x+j) : ℤ) = b * (weight (y+j) : ℤ) := by
  apply level_unique hn hf hg
  apply extend_phase (level_two _ _ _ _ _ _) e
  intro z
  rw [← phase_model hf,← phase_model hg,he]

theorem phase_recovers (hn : 0 < N) (hf : model N x a u f) (hg : model N y b v g)
    {e : Fin d → ℕ} (he : phase e f = phase e g)
    (h : chi (weight (x+e)) ≠ 0) : f = g := by
  obtain ⟨rfl,eq,hj⟩ := phase_information hn hf hg he
  have hu := mul_left_cancel₀ h eq
  funext j
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  rw [hf.2.2.2,hg.2.2.2,level,level,hj,hu]

#print axioms level_rise
#print axioms level_unique
#print axioms phase_information
#print axioms phase_recovers
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
