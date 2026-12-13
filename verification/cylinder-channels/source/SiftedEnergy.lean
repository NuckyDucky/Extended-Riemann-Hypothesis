import OrderEscape

namespace CylinderBand.Sieve
open Real Filter Finset
open scoped Asymptotics
noncomputable section

/-- Euler derivative coefficients carry log p at p^k. -/
def coeff (p k : ℕ) : ℝ :=
  ((p:ℝ)^k-1)/((p:ℝ)^k)^2 * log p

theorem first_coeff (p : ℕ) : coeff p 1 = primeFactor p := by
  simp [coeff,primeFactor]

def bases (T : ℝ) := Finset.Icc 1 ⌊exp (11/50*T)⌋₊
def exps (T : ℝ) (p : ℕ) := Finset.Icc 1 ⌊(11/10*T) / log p⌋₊

theorem contains {p k : ℕ} {T : ℝ} (hp : 1 < p) (hk : 5 ≤ k)
    (hi : k * log p ≤ 11/10*T) : p ∈ bases T ∧ k ∈ exps T p := by
  have hlog := log_pos (show 1 < (p:ℝ) by exact_mod_cast hp)
  have h5 : (5:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ k := by omega
  have hx : log p ≤ 11/50*T := by
    linarith only [hi,mul_le_mul_of_nonneg_right h5 hlog.le]
  have hpos : 0 < (p:ℝ) := by positivity
  exact ⟨mem_Icc.mpr ⟨hp.le,Nat.le_floor ((log_le_iff_le_exp hpos).mp hx)⟩,
    mem_Icc.mpr ⟨h1,Nat.le_floor ((le_div_iff₀ hlog).mpr hi)⟩⟩

theorem coeff_le {p k : ℕ} {T : ℝ} (hp : 1 ≤ p) (lo : 9/10*T ≤ k*log p) :
    |coeff p k| ≤ exp (-(9/10*T)) * log p := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have hlog := log_natCast_nonneg p
  have hu := one_le_pow₀ h1 (n:=k)
  have hx : exp (9/10*T) ≤ (p:ℝ)^k := by
    rw [← exp_log (pow_pos hpos k),exp_le_exp,log_pow]
    exact lo
  unfold coeff
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)) hlog)]
  refine mul_le_mul_of_nonneg_right ?_ hlog
  rw [exp_neg]
  refine le_trans ?_ (one_div_le_one_div_of_le (exp_pos _) hx |>.trans_eq (one_div _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hu]

def budget (T : ℝ) (f : ℕ → ℕ → ℝ) := ∑ p ∈ bases T, ∑ k ∈ exps T p, f p k

/-- Charge at most 11T/10 per base before the weight. The factor log p
cancels the denominator in the count of exponents. -/
theorem budget_le {T : ℝ} (ht : 0 ≤ T) (f : ℕ → ℕ → ℝ)
    (h : ∀ p ∈ bases T, ∀ k ∈ exps T p, |f p k| ≤ exp (-(9/10*T))*log p) :
    |budget T f| ≤ 2*T*exp (-(17/25*T)) := by
  have hp (p : ℕ) : ((exps T p).card:ℝ) * log p ≤ 11/10*T := by
    rw [exps,Nat.card_Icc,Nat.add_sub_cancel]
    have hl := log_natCast_nonneg p
    rcases hl.eq_or_lt with he|he
    · rw [← he,mul_zero]; positivity
    exact (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
  have hc : ((bases T).card:ℝ) ≤ exp (11/50*T) := by
    rw [bases,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (exp_pos _).le
  unfold budget
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _p ∈ bases T, exp (-(9/10*T)) * (2*T) := by
      refine sum_le_sum fun p hmem => (abs_sum_le_sum_abs ..).trans ?_
      refine (sum_le_sum (h p hmem)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hp p,ht]) (exp_pos _).le
    _ ≤ exp (11/50*T) * (exp (-(9/10*T)) * (2*T)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_assoc,← exp_add,show 11/50*T+ -(9/10*T)= -(17/25*T) by ring,mul_comm]

theorem tail_square {T x z : ℝ} (hx : x ≤ 11/10*T)
    (hz : |z| ≤ 2*T*exp (-(17/25*T))) :
    exp x * z^2 ≤ 4*T^2*exp (-(13/50*T)) := by
  have hh := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at hh
  refine (mul_le_mul (exp_le_exp.mpr hx) hh (sq_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [mul_pow,← exp_nat_mul,← mul_assoc,mul_comm (exp (11/10*T)),mul_assoc,← exp_add]
  push_cast
  rw [show 11/10*T+2* -(17/25*T) = -(13/50*T) by ring]
  ring

theorem eventual_unit : ∀ᶠ T : ℝ in atTop, 4*T^2*exp (-(13/50*T)) ≤ 1 := by
  have lil : (fun t : ℝ => 4*t^2) =o[atTop] fun t => exp (13/50*t) := by
    simpa only [rpow_natCast] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(2:ℕ)) (by norm_num : (0:ℝ)<13/50)).const_mul_left 4
  filter_upwards [lil.bound (by norm_num : (0:ℝ) < 1)] with T h
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using h)

end
end CylinderBand.Sieve
#print axioms CylinderBand.Sieve.first_coeff
#print axioms CylinderBand.Sieve.contains
#print axioms CylinderBand.Sieve.coeff_le
#print axioms CylinderBand.Sieve.budget_le
#print axioms CylinderBand.Sieve.tail_square
#print axioms CylinderBand.Sieve.eventual_unit
