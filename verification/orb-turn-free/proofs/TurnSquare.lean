import TurnMean

/-!
Weighted positive-part estimate for the signed log-slice discrepancy.
This uses TurnMean and its clean interchange module TurnIntegral. The scale and
prime interfaces are from OpenAI math, Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
run_cmd do
  let env ← Lean.getEnv
  let blocked := env.header.moduleNames.filter fun n =>
    let s := n.toString
    s.startsWith "OAI." && (s.contains "Tensor" || s.contains "Price")
  unless blocked.isEmpty do
    throwError "Forbidden imports {blocked}"
  Lean.logInfo m!"Checked {env.header.moduleNames.size} imported modules for OAI Tensor and Price paths."

noncomputable section
namespace PrimeOrb.TurnSquare
open Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def E (l r v : ℝ) : ℝ :=
  Peak.slice turn (l-log s.X) (r-log s.X) v - (r-l)

def D (l r v : ℝ) : ℝ := exp ((log s.X + v - r) / 2) * E s l r v

def density (r v : ℝ) : ℝ := exp (-(log s.X + v - r))

def energy (l r : ℝ) : ℝ :=
  ∫ v in logs s.core, (max (D s l r v) 0)^2

theorem core_subset : logs s.core ⊆ Set.Icc (-log s.b) (log s.b) := by
  intro v hv
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  obtain ⟨lo,hi⟩ := s.regL.subset (s.regL.core_subset (show exp v ∈ s.core.carrier from hv))
  rw [one_div,← exp_log bp,← exp_neg] at lo
  exact ⟨exp_le_exp.mp lo,(le_log_iff_exp_le bp).mpr hi⟩

theorem E_integrable (l r : ℝ) : IntegrableOn (E s l r) (logs s.core) := by
  have h := (interchange (s.regL.core_subset.trans s.regL.subset)
    (l-log s.X) (r-log s.X) turn).2.1
  exact h.sub (integrableOn_const (finite_logs s.core))

theorem density_integrable (r : ℝ) : IntegrableOn (density s r) (logs s.core) :=
  (show Continuous (density s r) by unfold density; fun_prop).integrableOn_Icc.mono_set
    (core_subset s)

/-- The finite prime support supplies a genuine square integral at every scale. -/
theorem energy_integrable (l r : ℝ) :
    IntegrableOn (fun v => (max (D s l r v) 0)^2) (logs s.core) := by
  let U := upTo (log s.b - (l-log s.X))
  let C := (∑ p ∈ U, turn p) + |r-l|
  let g := fun v : ℝ => exp ((log s.X + v - r)/2)
  have cg : Continuous g := by unfold g; fun_prop
  have dom : IntegrableOn (fun v => (g v * C)^2) (logs s.core) :=
    ((cg.mul continuous_const).pow 2).integrableOn_Icc.mono_set (core_subset s)
  have m : AEMeasurable (D s l r) (volume.restrict (logs s.core)) :=
    cg.aemeasurable.mul (E_integrable s l r).aemeasurable
  apply Integrable.mono' dom ((m.max aemeasurable_const).pow_const (2 : ℕ)).aestronglyMeasurable
  refine (ae_restrict_iff' (logs_measurable _)).2 (ae_of_all _ fun v hv => ?_)
  have cap : E s l r v ≤ C := by
    rw [E,← read_back (s.regL.core_subset.trans s.regL.subset) turn hv,read_eq]
    rw [sub_eq_add_neg]
    unfold C U
    refine add_le_add ?_ (neg_le_abs (r-l))
    apply sum_le_sum_of_subset_of_nonneg
    · exact @Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) _
    · exact fun p _ _ => positive_turn p
  have c0 : 0 ≤ C := add_nonneg (sum_nonneg fun p _ => positive_turn p) (abs_nonneg _)
  have gp : 0 ≤ g v := (exp_pos _).le
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le
    (mul_le_mul_of_nonneg_left cap gp) (mul_nonneg gp c0)) 2

/-- Integrating over the full enclosing interval retains the right-end saving. -/
theorem weight_strict (r : ℝ) :
    (∫ v in logs s.core, density s r v) < exp r * s.b / s.X := by
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have bl : 0 ≤ log s.b := log_nonneg (by exact_mod_cast s.b_pos)
  have c : Continuous (density s r) := by unfold density; fun_prop
  have top := setIntegral_mono_set (μ := volume) (s := logs s.core)
    (t := Set.Icc (-log s.b) (log s.b)) c.integrableOn_Icc
    (ae_of_all _ (fun v => (show 0 ≤ density s r v from (exp_pos _).le)))
    (Filter.Eventually.of_forall fun _ hv => core_subset s hv)
  refine top.trans_lt ?_
  have form : density s r = fun v => exp ((r-log s.X)-v) := by
    funext v
    unfold density
    ring_nf
  rw [form,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (neg_le_self bl),
    intervalIntegral.integral_comp_sub_left,integral_exp]
  rw [sub_neg_eq_add,exp_add,exp_sub,exp_log bp,exp_log s.X_pos]
  rw [div_mul_eq_mul_div]
  exact sub_lt_self _ (exp_pos _)

theorem weight_bound (r : ℝ) :
    (∫ v in logs s.core, density s r v) ≤ exp r * s.b / s.X :=
  (weight_strict s r).le

#print axioms energy_integrable
#print axioms weight_bound

/-- The negative part of the slice discrepancy costs nothing. -/
lemma young_point (l r v : ℝ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    2*A*R*E s l r v ≤ R^2 * (max (D s l r v) 0)^2 + A^2 * density s r v := by
  let z := (log s.X + v - r)/2
  let f := exp (-z)
  have hf : 0 < f := exp_pos _
  have df : D s l r v * f = E s l r v := by
    change exp z * E s l r v * exp (-z) = _
    rw [mul_right_comm,← exp_add,add_neg_cancel,exp_zero,one_mul]
  have fd : density s r v = f^2 := by
    unfold density f z
    rw [sq,← exp_add]
    congr 1
    ring
  have cap : E s l r v ≤ max (D s l r v) 0 * f :=
    df.symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le)
  refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 2*A*R)).trans ?_
  rw [fd]
  linarith only [sq_nonneg (R * max (D s l r v) 0 - A * f)]

theorem young (l r : ℝ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    2*A*R*discrepancy s l r ≤
      R^2 * energy s l r + A^2 * (∫ v in logs s.core, density s r v) := by
  have e := (E_integrable s l r).const_mul (2*A*R)
  have f := (energy_integrable s l r).const_mul (R^2)
  have g := (density_integrable s r).const_mul (A^2)
  have avg := setIntegral_mono_on e (f.add g) (logs_measurable _)
    (fun v _ => young_point s l r v hA hR)
  simp only [Pi.add_apply] at avg
  rw [integral_add f g,integral_const_mul,integral_const_mul,integral_const_mul] at avg
  exact avg

theorem discrepancy_lt (l r : ℝ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    (weight : (∫ v in logs s.core, density s r v) ≤ R)
    (small : energy s l r < A^2/R) : discrepancy s l r < A := by
  have e := mul_lt_mul_of_pos_right ((lt_div_iff₀ hR).mp small) hR
  have d := mul_le_mul_of_nonneg_left weight (sq_nonneg A)
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*A*R)).mp
  linarith only [young s l r hA hR,e,d]

theorem discrepancy_lt_of_weight_lt (l r : ℝ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R)
    (weight : (∫ v in logs s.core, density s r v) < R)
    (small : energy s l r ≤ A^2/R) : discrepancy s l r < A := by
  have e := mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mp small) hR.le
  have d := mul_lt_mul_of_pos_left weight (pow_pos hA 2)
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*A*R)).mp
  linarith only [young s l r hA hR,e,d]

variable {l r : ℝ}

theorem dip_of_discrepancy (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (h : discrepancy s l r < 6*(r-l)*s.b/s.m) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  apply signed_dip s lr inside
  refine h.trans_le ?_
  calc
    _ = (r-l)*(6*(s.b:ℝ)/s.m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [core_le s]) (sub_nonneg.mpr lr.le)

theorem dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    {R : ℝ} (hR : 0 < R) (weight : (∫ v in logs s.core, density s r v) ≤ R)
    (small : energy s l r < (6*(r-l)*s.b/s.m)^2/R) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  have b := s.b_pos
  have m := s.m_pos
  have h := sub_pos.mpr lr
  exact dip_of_discrepancy s lr inside (discrepancy_lt s l r (by positivity) hR weight small)

/-- Equality in the energy threshold still gives a strict interior dip. -/
theorem natural_dip_le (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (small : energy s l r ≤ (6*(r-l)*s.b/s.m)^2/(exp r * s.b / s.X)) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  have b := s.b_pos
  have m := s.m_pos
  have x := s.X_pos
  have h := sub_pos.mpr lr
  exact dip_of_discrepancy s lr inside
    (discrepancy_lt_of_weight_lt s l r (by positivity) (by positivity) (weight_strict s r) small)

theorem natural_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (small : energy s l r < (6*(r-l)*s.b/s.m)^2/(exp r * s.b / s.X)) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m :=
  natural_dip_le s lr inside small.le

#print axioms young
#print axioms discrepancy_lt
#print axioms dip
#print axioms natural_dip_le
#print axioms natural_dip

/-- Cancel the scale M in the natural threshold using X = M² b^100. -/
theorem natural_threshold (l r : ℝ) :
    (6*(r-l)*s.b/s.m)^2/(exp r * s.b / s.X) =
      36*(r-l)^2*(s.b:ℝ)^101/exp r := by
  have b : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have m : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  rw [s.X_eq]
  field_simp
  ring

theorem scaled_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (small : energy s l r ≤ 36*(r-l)^2*(s.b:ℝ)^101/exp r) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  apply natural_dip_le s lr inside
  rwa [natural_threshold]

#print axioms scaled_dip

end PrimeOrb.TurnSquare
