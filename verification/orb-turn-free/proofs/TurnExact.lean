import TurnRays

/-!
# The strict positive-part test with the actual reciprocal integral

The equality case in Cauchy's inequality would force a countable-valued
positive part to agree with a nonconstant exponential almost everywhere.
We give the argument first for an arbitrary atomless measure.
-/
noncomputable section
namespace PrimeOrb.TurnExact
open Real MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnRaw PrimeOrb.TurnRays
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

lemma young_strict {A W t x : ℝ} (a : 0 < A) (w : 0 < W)
    (avoid : t ≠ log (A / (W * max x 0))) :
    2*A*W*x < W^2 * (exp t * (max x 0)^2) + A^2 * exp (-t) := by
  have nz : W * max x 0 * exp t - A ≠ 0 := by
    intro eq
    have key := sub_eq_zero.mp eq
    have pw : W * max x 0 ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at key
      exact a.ne key
    apply avoid
    rw [show A / (W * max x 0) = exp t by
      exact (div_eq_iff pw).mpr (by rw [mul_comm]; exact key.symm),log_exp]
  have sx := sq_pos_of_ne_zero nz
  have cap := mul_le_mul_of_nonneg_left (le_max_left x 0)
    (show 0 ≤ 2*A*W*exp t by positivity)
  apply (mul_lt_mul_iff_left₀ (exp_pos t)).mp
  rw [add_mul, mul_assoc (A^2), ← exp_add,neg_add_cancel,exp_zero]
  linarith only [sx,cap]

/-- A countable set of positive values admits equality at only countably many points. -/
theorem exact_test {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → ℝ}
    (values : (Set.range (fun t => max (f t) 0)).Countable)
    (hf : Integrable f μ)
    (hi : Integrable (fun t => exp t * (max (f t) 0)^2) μ)
    (hw : Integrable (fun t => exp (-t)) μ)
    {A : ℝ} (ha : 0 < A)
    (small : (∫ t, exp t * (max (f t) 0)^2 ∂μ) * (∫ t, exp (-t) ∂μ) ≤ A^2) :
    (∫ t, f t ∂μ) < A := by
  by_cases zero : μ = 0
  · simpa [zero] using ha
  let _ : NeZero μ := ⟨zero⟩
  let W := ∫ t, exp (-t) ∂μ
  have w : 0 < W := integral_exp_pos hw
  have esc := (values.image (fun y => log (A / (W*y)))).ae_notMem μ
  let L := fun t => 2*A*W*f t
  let R := fun t => W^2 * (exp t * (max (f t) 0)^2) + A^2 * exp (-t)
  have li : Integrable L μ := hf.const_mul _
  have ri : Integrable R μ := (hi.const_mul _).add (hw.const_mul _)
  have lt : ∀ᵐ t ∂μ, L t < R t := by
    filter_upwards [esc] with t ht
    apply young_strict ha w
    intro bad
    exact ht ⟨max (f t) 0, ⟨t,rfl⟩,bad.symm⟩
  have le : L ≤ᵐ[μ] R := lt.mono fun _ h => h.le
  have cmp : (∫ t, L t ∂μ) < ∫ t, R t ∂μ := by
    refine lt_of_le_of_ne (integral_mono_ae li ri le) ?_
    intro he
    have e := (integral_eq_iff_of_ae_le li ri le).mp he
    obtain ⟨t,lt',eq'⟩ := (lt.and e).exists
    exact lt'.ne eq'
  unfold L R at cmp
  rw [integral_add (hi.const_mul _) (hw.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at cmp
  have h := mul_le_mul_of_nonneg_right small w.le
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*A*W)).mp
  unfold W at *
  linarith only [cmp,h]

variable {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r : ℝ}

theorem countable_values (l r : ℝ) :
    (Set.range (fun t => max (E s l r t) 0)).Countable := by
  refine (Set.countable_range (fun S : Finset Nat.Primes =>
    max ((∑ p ∈ S, turn p) - (r-l)) 0)).mono ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨OrbArithmetic.Sharp.betweenPrimes
    (exp (t-(r-log s.X))) (exp (t-(l-log s.X))),rfl⟩

theorem reciprocal_integrable : IntegrableOn (fun t => exp (-t)) (logs s.core) := by
  have c : Continuous (fun t : ℝ => exp (-t)) := by fun_prop
  exact c.integrableOn_Icc.mono_set (core_subset s)

theorem exact_discrepancy (l r : ℝ) {A : ℝ} (ha : 0 < A)
    (small : rawEnergy s l r * reciprocal s ≤ A^2) : discrepancy s l r < A :=
  exact_test (countable_values s l r) (E_integrable s l r)
    (raw_integrable s l r) (reciprocal_integrable s) ha small

theorem exact_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (small : rawEnergy s l r * reciprocal s ≤ (allowance s l r)^2) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m :=
  signed_dip s lr inside (exact_discrepancy s l r (allowance_pos s lr) small)

#print axioms young_strict
#print axioms exact_test
#print axioms countable_values
#print axioms reciprocal_integrable
#print axioms exact_discrepancy
#print axioms exact_dip
end PrimeOrb.TurnExact
end
