import SeriesData

/-!
# Exponentially accurate readings from growing finite prefixes

Only the rows n ≥ 8 matter. The samples tend to one at inverse linear
speed, while the cutoff 4^n makes each comparison tail decay geometrically.
-/
noncomputable section
namespace FieldTarget.Prefix

open Filter Topology Asymptotics

def point (n : ℕ) : ℝ := 1 - (n:ℝ)⁻¹
def x (n : ℕ) : ℂ := point n
def width (n : ℕ) : ℕ := 4 ^ n
def rate (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem rate_zero : Tendsto rate atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem x_one : Tendsto x atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have g : Tendsto point atTop (𝓝 1) := by
    unfold point
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  unfold x
  simpa only [Complex.ofReal_one,Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp g

theorem strip {n : ℕ} (hn : 8 ≤ n) : 7/8 ≤ (x n).re ∧ (x n).re < 1 := by
  change 7/8 ≤ 1 - (n:ℝ)⁻¹ ∧ 1 - (n:ℝ)⁻¹ < 1
  have h : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) h
  rw [one_div (n:ℝ)] at hi
  constructor
  · linarith
  · exact sub_lt_self _ (inv_pos.mpr hp)

/-- The finite value a is compared with the full series b. -/
structure Approx (a b : ℕ → ℂ) (v : ℂ) : Prop where
  limit : Tendsto b atTop (𝓝 v)
  error : (fun n => a n - b n) =O[atTop] rate

namespace Approx
variable {a b c d : ℕ → ℂ} {v w : ℂ}

theorem exact_values (h : Tendsto b atTop (𝓝 v)) : Approx b b v := by
  refine ⟨h, IsBigO.of_bound 0 ?_⟩
  simp

theorem finite_limit (h : Approx a b v) : Tendsto a atTop (𝓝 v) := by
  simpa only [sub_add_cancel,zero_add] using (h.error.trans_tendsto rate_zero).add h.limit

theorem mul (h : Approx a b v) (g : Approx c d w) :
    Approx (fun n => a n * c n) (fun n => b n * d n) (v*w) := by
  refine ⟨h.limit.mul g.limit, ?_⟩
  have L := h.error.mul (g.finite_limit.isBigO_one ℝ)
  have R := (h.limit.isBigO_one ℝ).mul g.error
  have eq : (fun n => a n*c n-b n*d n) =
      (fun n => (a n-b n)*c n + b n*(c n-d n)) := funext fun n => by ring
  rw [eq]
  simp only [mul_one,one_mul] at L R
  exact L.add R

theorem pow (h : Approx a b v) (k : ℕ) :
    Approx (fun n => a n ^ k) (fun n => b n ^ k) (v ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact exact_values tendsto_const_nhds
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem inv (h : Approx a b v) (hv : v ≠ 0) :
    Approx (fun n => (a n)⁻¹) (fun n => (b n)⁻¹) v⁻¹ := by
  refine ⟨h.limit.inv₀ hv, ?_⟩
  have e := h.error.neg_left.mul
    (((h.finite_limit.inv₀ hv).mul (h.limit.inv₀ hv)).isBigO_one ℝ)
  simp only [mul_one] at e
  obtain ⟨C,he⟩ := e.bound
  apply IsBigO.of_bound C
  filter_upwards [he,h.finite_limit.eventually (eventually_ne_nhds hv),
    h.limit.eventually (eventually_ne_nhds hv)] with n hn ha hb
  have eq : (a n)⁻¹ - (b n)⁻¹ = -(a n-b n)*((a n)⁻¹*(b n)⁻¹) := by
    field_simp
    ring
  rwa [eq]

end Approx

theorem tail {f : ℕ → ℂ} {g : ℕ → ℝ} {n : ℕ}
    (hf : Summable f) (hg : Summable g) (hn : ∀ i, 0 ≤ g i)
    (bound : ∀ i, width n ≤ i → ‖f i‖ ≤ rate n * g i) :
    ‖(∑ i ∈ Finset.range (width n), f i) - ∑' i, f i‖ ≤ (∑' i, g i) * rate n := by
  have hi : Function.Injective (fun j : ℕ => j + width n) :=
    fun _ _ he => Nat.add_right_cancel he
  rw [← hf.sum_add_tsum_nat_add (width n), show ∀ a b : ℂ, a - (a + b) = -b from fun a b => by ring, norm_neg, mul_comm,
    ← tsum_mul_left]
  have ht := (hf.comp_injective hi).norm
  exact (norm_tsum_le_tsum_norm ht).trans (Summable.tsum_le_tsum_of_inj
    (fun j => j + width n) hi (fun j _ => mul_nonneg (rate_pos n).le (hn j))
    (fun j => bound _ (Nat.le_add_left _ _)) ht (hg.mul_left _))

/-- The same gain applies to a norm ≥ i squared and to an ideal norm ≥ i. -/
theorem discount {n : ℕ} {z σ τ : ℝ} (hz : (width n:ℝ) ≤ z)
    (hs : σ + 1/2 ≤ τ) :
    z ^ (-τ) ≤ rate n * z ^ (-σ) := by
  have h1 : 1 ≤ (width n : ℝ) := by
    rw [width,Nat.cast_pow,Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hp : 0 < (width n:ℝ) := by linarith
  have eq : (width n:ℝ)^(-(1/2:ℝ)) = rate n := by
    rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    have hw : (width n : ℝ) = ((2:ℝ)^n)^2 := by
      rw [width,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm n 2, pow_mul]
      norm_num
    rw [hw,Real.sqrt_sq (by positivity),rate,one_div,inv_pow]
  refine (Real.rpow_le_rpow_of_exponent_le (h1.trans hz)
    (show -τ ≤ -(1/2:ℝ) + -σ by linarith)).trans ?_
  rw [Real.rpow_add (hp.trans_le hz), ← eq]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hp hz (by norm_num))
    (Real.rpow_nonneg (hp.le.trans hz) _)

end FieldTarget.Prefix
end

#print axioms FieldTarget.Prefix.rate_pos
#print axioms FieldTarget.Prefix.rate_zero
#print axioms FieldTarget.Prefix.x_one
#print axioms FieldTarget.Prefix.strip
#print axioms FieldTarget.Prefix.Approx.exact_values
#print axioms FieldTarget.Prefix.Approx.finite_limit
#print axioms FieldTarget.Prefix.Approx.mul
#print axioms FieldTarget.Prefix.Approx.pow
#print axioms FieldTarget.Prefix.Approx.inv
#print axioms FieldTarget.Prefix.tail
#print axioms FieldTarget.Prefix.discount
