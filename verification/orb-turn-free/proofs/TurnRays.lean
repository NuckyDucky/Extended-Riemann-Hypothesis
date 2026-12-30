import TurnRaw

/-!
# Location of the core in the positive-part estimate

The reciprocal integral is the one in DOTS.Midpoint.reciprocal_bounds.
TurnRaw.weight_ray lets us keep the actual lower endpoint of L.
The interval of integration and the scale b in the price remain unchanged.
OpenAI math scale and band interfaces, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

noncomputable section
namespace PrimeOrb.TurnRays
open Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnRaw
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r a : ℝ}

def reciprocal : ℝ := ∫ v in logs s.core, exp (-v)

theorem density_eq (r : ℝ) :
    (∫ v in logs s.core, density s r v) = exp r / s.X * reciprocal s := by
  have form : density s r = fun v => exp r / s.X * exp (-v) := by
    funext v
    unfold density
    rw [show -(log s.X+v-r) = (r-log s.X)+(-v) by ring,exp_add,exp_sub,exp_log s.X_pos]
  rw [form,integral_const_mul,reciprocal]

/-- The loss in replacing the actual reciprocal integral by 1/a depends
only on the logarithmic length of the core. -/
theorem reciprocal_le (ha : 0 < a) (ray : ∀ x ∈ s.core.carrier, a ≤ x) :
    reciprocal s ≤ (1-exp (-s.core.logLength))/a := by
  have h := weight_ray s (log s.X) (log a) s.core.logLength
    (fun v hv => (log_le_iff_le_exp ha).mpr (ray (exp v) hv)) le_rfl
  rw [density_eq,exp_log s.X_pos,div_self s.X_pos.ne',one_mul,sub_self,zero_sub,
    exp_neg (log a),exp_log ha,inv_mul_eq_div] at h
  exact h

/-- With a lower bound on L, the regularity buffer gives strictness. -/
theorem reciprocal_lt (ha : 0 < a) (ray : ∀ x ∈ s.L.carrier, a ≤ x) :
    reciprocal s < (1-1/(q:ℝ))/a := by
  let d := 1/(s.m:ℝ)^100
  have mp := s.m_pos
  have dp : 0 < d := by unfold d; positivity
  have ra (x : ℝ) (hx : x ∈ s.core.carrier) : a+d ≤ x := by
    have deep := s.regL.buffer x hx (x-d) (by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos dp])
    linarith only [ray (x-d) (interior_subset deep)]
  have h := reciprocal_le s (add_pos ha dp) ra
  have e := exp_le_exp.mpr (neg_le_neg (core_le s))
  rw [exp_neg (log q),exp_log (zero_lt_one.trans (q_gt s)),← one_div] at e
  refine (h.trans (div_le_div_of_nonneg_right (sub_le_sub_left e 1)
    (add_pos ha dp).le)).trans_lt ?_
  exact div_lt_div_of_pos_left (factor_pos s) ha (lt_add_of_pos_right _ dp)

theorem discrepancy_lt_of_reciprocal (l r : ℝ) {A w : ℝ} (hA : 0 < A) (hw : 0 < w)
    (weight : reciprocal s < w) (small : rawEnergy s l r * w ≤ A^2) :
    discrepancy s l r < A := by
  have h := div_pos (exp_pos r) s.X_pos
  apply discrepancy_lt_of_weight_lt s l r hA (mul_pos h hw)
  · rw [density_eq]
    exact mul_lt_mul_of_pos_left weight h
  · rw [le_div_iff₀ (mul_pos h hw),energy_eq]
    refine le_trans (le_of_eq ?_) small
    have x := s.X_pos
    field_simp

def allowance (l r : ℝ) := (r-l)*(log q + 6*(s.b:ℝ)/s.m - s.core.logLength)

theorem allowance_pos (lr : l < r) : 0 < allowance s l r := by
  have hb := s.b_pos
  have hm := s.m_pos
  apply mul_pos (sub_pos.mpr lr)
  exact sub_pos.mpr ((core_le s).trans_lt (lt_add_of_pos_right _ (by positivity)))

theorem ray_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (ha : 0 < a) (ray : ∀ x ∈ s.L.carrier, a ≤ x)
    (small : rawEnergy s l r * (1-1/(q:ℝ)) ≤ a * (allowance s l r)^2) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  apply signed_dip s lr inside
  refine discrepancy_lt_of_reciprocal s l r (allowance_pos s lr)
    (div_pos (factor_pos s) ha) (reciprocal_lt s ha ray) ?_
  rw [← mul_div_assoc,div_le_iff₀ ha,mul_comm _ a]
  exact small

/-- The core at the upper end of the band replaces the global reciprocal
factor b*(1-1/q) by (q-1)/b. -/
theorem upper_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (ray : ∀ x ∈ s.L.carrier, (s.b:ℝ)/q ≤ x)
    (small : rawEnergy s l r * ((q:ℝ)-1) ≤ (s.b:ℝ) * (allowance s l r)^2) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  have b := s.b_pos
  have hq := zero_lt_one.trans (q_gt s)
  apply ray_dip s lr inside (by positivity) ray
  rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_assoc, sub_mul,one_mul,one_div,
    inv_mul_cancel₀ hq.ne']
  exact small

theorem gain {q b : ℝ} (hq : 1 < q) (hb : 0 < b) :
    b*(1-1/q) / ((q-1)/b) = b^2/q := by
  have m := sub_pos.mpr hq
  have p : 0 < q := zero_lt_one.trans hq
  field_simp

#print axioms density_eq
#print axioms reciprocal_le
#print axioms reciprocal_lt
#print axioms discrepancy_lt_of_reciprocal
#print axioms allowance_pos
#print axioms ray_dip
#print axioms upper_dip
#print axioms gain
end PrimeOrb.TurnRays
end
