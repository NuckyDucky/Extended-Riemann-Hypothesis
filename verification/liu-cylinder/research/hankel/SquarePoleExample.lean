import SquareVanishing

/-! Algebraic frequency factors and a diagnostic two-atom example. The
example is a model, with no assertion of a zero of any number field. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PoleExample
open Filter Topology SpectralReview

def multiplier (z : ℂ) := 2 / (9/4+z^2)

theorem pole_fixed : multiplier (Complex.I/2) = 1 ∧ multiplier (-Complex.I/2) = 1 := by
  norm_num [multiplier,div_pow,Complex.I_sq]

theorem contraction (t : ℝ) :
    ∃ r : ℝ, multiplier t = r ∧ 0 < r ∧ r ≤ 8/9 := by
  refine ⟨2/(9/4+t^2),by simp [multiplier],by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg t]

def oddFactor (N : ℕ) (p : ℕ → ℝ) (z : ℂ) :=
  Complex.I*z/(9/4+z^2) * (1-multiplier z) * read N p (9/4+z^2)⁻¹

theorem frequency_product (N : ℕ) (p : ℕ → ℝ) (z : ℂ) (hz : 9/4+z^2 ≠ 0) :
    oddFactor N p z * oddFactor N p (-z) =
      freshTerm 0 (-z^2) * read N p (9/4+z^2)⁻¹ ^ 2 := by
  simp only [oddFactor,multiplier,neg_sq,freshTerm,neg_neg,sub_neg_eq_add,Nat.zero_add]
  generalize read N p (9/4+z^2)⁻¹ = a
  rw [show (1/4:ℂ)+z^2 = 9/4+z^2-2 by ring]
  generalize 9/4+z^2 = y at hz ⊢
  field_simp
  linear_combination -z^2 * (y-2)^2 * a^2 * Complex.I_sq

theorem example_node :
    let t := node (9/4) ((3/4-1/2)^2)
    t = 16/35 ∧ weight (9/4) t = -16/1225 := by
  norm_num [node,weight]

/-- The pole and the one squared-coordinate atom x = (3/4 - 1/2)^2
on p = (2X)^k. The ratio is invariant under nonzero scalar rescaling. -/
def model (k m : ℕ) : ℝ :=
  (1/2)^m/16 - (16/1225)*(32/35)^(2*k)*(16/35)^m

def deficit (k : ℕ) : ℝ :=
  (model k 1 ^ 2 - model k 0 * model k 2)/(model k 0 - 2*model k 1)^2

theorem model_ratio (k : ℕ) :
    deficit k = 1225/1024 * (35/32)^(2*k) := by
  unfold deficit model
  rw [show (35/32:ℝ) = (32/35)⁻¹ by norm_num, inv_pow]
  generalize hx : (32/35:ℝ)^(2*k) = x
  have hp : 0 < x := hx ▸ (by positivity : (0:ℝ) < (32/35:ℝ)^(2*k))
  have hn : (1/2:ℝ)^0/16 - 16/1225*x*(16/35)^0 -
      2*((1/2)^1/16 - 16/1225*x*(16/35)^1) ≠ 0 := by linarith only [hp]
  rw [div_eq_iff (pow_ne_zero 2 hn)]
  field_simp
  ring

theorem diverges : Tendsto deficit atTop atTop := by
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  simp_rw [funext model_ratio]
  exact Tendsto.const_mul_atTop (by norm_num)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 35/32)).comp ht)

theorem model_limits (m : ℕ) :
    Tendsto (fun k => model k m) atTop (𝓝 ((1/2)^m/16)) := by
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 32/35) (by norm_num)).comp ht
  simpa only [model,Function.comp_def,mul_zero,zero_mul,sub_zero] using
    (((hp.const_mul (16/1225)).mul_const ((16/35)^m)).const_sub ((1/2)^m/16))

theorem eventual_failure (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ¬ PoleShift.localTest M ε (model k 0) (model k 1) (model k 2) := by
  have h₀ := model_limits 0
  have h₁ := ((model_limits 0).sub ((model_limits 1).const_mul 2)).abs
  have h₂ := ((model_limits 0).sub ((model_limits 2).const_mul 4)).abs
  have e₀ := h₀.eventually_const_lt (by norm_num : (0:ℝ) < (1/2)^0/16)
  have e₁ := h₁.eventually_lt (h₀.const_mul ε) (by norm_num; linarith)
  have e₂ := h₂.eventually_lt (h₀.const_mul ε) (by norm_num; linarith)
  filter_upwards [e₀,e₁,e₂,diverges.eventually (eventually_gt_atTop (max 0 M))]
    with k ha hb hc hd
  intro h
  have hm := h ha hb hc
  obtain ⟨hpos,hlt⟩ := max_lt_iff.mp hd
  have hp : 0 < (model k 0 - 2*model k 1)^2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro hh
    simp [deficit,← hh] at hpos
  exact (not_le.mpr hlt) ((div_le_iff₀ hp).mpr hm)

#print axioms eventual_failure
#print axioms frequency_product
#print axioms diverges
end FieldTarget.NewtonReview.SquareTest.PoleExample
end
