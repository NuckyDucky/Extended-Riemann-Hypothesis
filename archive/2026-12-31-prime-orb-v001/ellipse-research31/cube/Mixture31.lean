import CubeBase31

/-! Cubes supply the optimal number of signed copies in a product majorant. -/
noncomputable section
namespace E31.CubeData
open Finset ArithmeticFunction

def Dom (f g : ArithmeticFunction ℝ) : Prop := ∀ n, 0 ≤ f n ∧ f n ≤ g n

theorem Dom.mul {f g k l : ArithmeticFunction ℝ} (h : Dom f g) (t : Dom k l) :
    Dom (f*k) (g*l) := by
  intro n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (h i.1).1 (t i.2).1,
    sum_le_sum fun i _ => mul_le_mul (h i.1).2 (t i.2).2 (t i.2).1
      ((h i.1).1.trans (h i.1).2)⟩

theorem Dom.pow {f g : ArithmeticFunction ℝ} (h : Dom f g) (j : ℕ) :
    Dom (f^j) (g^j) := by
  induction j with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, ArithmeticFunction.one_apply]
    split <;> norm_num
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem at_prime_mul {f g : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) {p : ℕ} (hp : p.Prime) :
    (f*g) p = f p + g p := by
  have h := eval_pow hp 1 f g
  simpa [sum_range_succ, hf.1, hg.1, add_comm] using h

theorem at_prime_pow {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) (j : ℕ) : (f^j) p = j * f p := by
  induction j with
  | zero => simp [one_apply_ne hp.ne_one]
  | succ j ih =>
    rw [pow_succ, at_prime_mul hf.pow hf hp, ih]
    push_cast
    ring

variable (D : CubeData)

theorem admissible (v w : ℕ) (hv : 2*w ≤ v) :
    Dom (D.u^(v+w)) (D.coeff false ^ v * D.coeff true ^ w) := by
  have hu : Dom D.u (D.coeff false) := fun n => ⟨D.u_nonneg n, D.u_mass n⟩
  have hc : Dom (D.u^3) (D.coeff false^2 * D.coeff true) := by
    intro n
    refine ⟨(hu.pow 3 n).1, ?_⟩
    simpa only [pow_succ, pow_zero, one_mul] using D.cube n
  have h := (hu.pow (v-2*w)).mul (hc.pow w)
  rw [← pow_mul, ← pow_add, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
    show v - 2*w + 3*w = v+w by omega, Nat.sub_add_cancel hv] at h
  exact h

theorem optimal {p : ℕ} (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (v w : ℕ) :
    (∀ n, (D.u^(v+w)) n ≤ (D.coeff false ^ v * D.coeff true ^ w) n) ↔ 2*w ≤ v := by
  constructor
  · intro h
    have t := h p
    have hu : D.u p = 1 := by
      have h1 := D.inv_at_power true hp 1
      rw [D.u_apply]
      simp [localInv, ha] at h1
      rw [h1, abs_one]
    rw [at_prime_mul (D.multiplicative false).pow (D.multiplicative true).pow hp,
      at_prime_pow D.u_mul hp, at_prime_pow (D.multiplicative false) hp,
      at_prime_pow (D.multiplicative true) hp, hm, ha, hu] at t
    push_cast at t
    have h' : 2 * (w:ℝ) ≤ v := by linarith
    exact_mod_cast h'
  · exact fun hv n => (D.admissible v w hv n).2

/-- Degree two of the geometric interpolation of a rotation and two unit slots. -/
theorem rotation_second (t x : ℝ) (h : 2/3 ≤ t) (ht : t ≤ 1) :
    1 ≤ 2*t - 1 + 2*(1-t)*x^2 + 2*(t+(1-t)*x)^2 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2-t)
  have hsq : 0 ≤ 2*(1-t)*((2-t)*x+t)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith only [h, hsq]

theorem rotation_first (t r : ℝ) (hr : 0 ≤ r) :
    2*r ≤ 2*(t+(1-t)*(-r)) ↔ 2*r/(1+r) ≤ t := by
  rw [div_le_iff₀ (by linarith : 0 < 1+r)]
  constructor <;> intro h <;> linarith

#print axioms rotation_first
#print axioms rotation_second
#print axioms Dom.mul
#print axioms Dom.pow
#print axioms at_prime_pow
#print axioms admissible
#print axioms optimal
end E31.CubeData

