import TurnSquare

/-!
Raw positive slice energy and a one-sided rearrangement bound.
Scale and band interfaces from OpenAI math, Apache-2.0, revision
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
namespace PrimeOrb.TurnRaw
open Real MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r : ℝ}

def rawEnergy (l r : ℝ) : ℝ :=
  ∫ v in logs s.core, exp v * (max (E s l r v) 0)^2

theorem square_eq (l r v : ℝ) :
    (max (D s l r v) 0)^2 = s.X / exp r * (exp v * (max (E s l r v) 0)^2) := by
  let z := (log s.X + v - r)/2
  have hz : max (D s l r v) 0 = exp z * max (E s l r v) 0 := by
    rw [mul_max_of_nonneg _ _ (exp_pos z).le,mul_zero]
    rfl
  have zz : z+z = log s.X + v - r := by unfold z; ring
  rw [hz,mul_pow,sq (exp z),← exp_add,zz,exp_sub,exp_add,exp_log s.X_pos]
  ring

theorem raw_integrable (l r : ℝ) :
    IntegrableOn (fun v => exp v * (max (E s l r v) 0)^2) (logs s.core) := by
  have h := (energy_integrable s l r).const_mul (s.X / exp r)⁻¹
  have nz := (div_pos s.X_pos (exp_pos r)).ne'
  refine IntegrableOn.congr_fun h ?_ (logs_measurable _)
  intro v _
  dsimp only
  rw [square_eq,inv_mul_cancel_left₀ nz]

theorem energy_eq (l r : ℝ) : energy s l r = s.X / exp r * rawEnergy s l r := by
  rw [energy,rawEnergy,← integral_const_mul]
  exact setIntegral_congr_fun (logs_measurable _) (fun v _ => square_eq s l r v)

theorem raw_threshold (l r : ℝ) :
    s.X / exp r * (36*(r-l)^2*s.b/(s.m:ℝ)^2) =
      36*(r-l)^2*(s.b:ℝ)^101 / exp r := by
  have mp : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  rw [s.X_eq]
  field_simp

theorem raw_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (small : rawEnergy s l r ≤ 36*(r-l)^2*s.b/(s.m:ℝ)^2) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  apply scaled_dip s lr inside
  rw [energy_eq,← raw_threshold]
  exact mul_le_mul_of_nonneg_left small (div_pos s.X_pos (exp_pos r)).le

/-- An antitone nonnegative function is largest on an initial interval
among measurable subsets of a ray with the prescribed length bound. -/
theorem initial_interval {T : Set ℝ} {a t : ℝ} {f : ℝ → ℝ}
    (ht : MeasurableSet T) (fin : volume T ≠ ⊤)
    (ray : ∀ v ∈ T, a ≤ v) (len : volume.real T ≤ t-a)
    (anti : Antitone f) (pos : 0 ≤ f t)
    (intT : IntegrableOn f T) (intI : IntegrableOn f (Set.Icc a t)) :
    (∫ v in T, f v) ≤ ∫ v in Set.Icc a t, f v := by
  let I := Set.Icc a t
  let g := fun v => f v - f t
  have hi : MeasurableSet I := measurableSet_Icc
  have cT := integrableOn_const (C := f t) fin
  have cI := integrableOn_const (C := f t) (by simp : volume (Set.Icc a t) ≠ ⊤)
  have tG : IntegrableOn g T := intT.sub cT
  have iG : IntegrableOn g I := intI.sub cI
  have cmp : T.indicator g ≤ I.indicator g := by
    intro v
    by_cases hv : v ∈ I
    · rw [Set.indicator_of_mem hv]
      by_cases hv' : v ∈ T
      · rw [Set.indicator_of_mem hv']
      · rw [Set.indicator_of_notMem hv']
        exact sub_nonneg.mpr (anti hv.2)
    · rw [Set.indicator_of_notMem hv]
      by_cases hv' : v ∈ T
      · rw [Set.indicator_of_mem hv']
        have htv : t ≤ v := le_of_not_ge fun h => hv ⟨ray v hv',h⟩
        exact sub_nonpos.mpr (anti htv)
      · rw [Set.indicator_of_notMem hv']
  have bound := integral_mono ((integrable_indicator_iff ht).mpr tG)
    ((integrable_indicator_iff hi).mpr iG) cmp
  rw [integral_indicator ht,integral_indicator hi] at bound
  have le : a ≤ t := sub_nonneg.mp (measureReal_nonneg.trans len)
  unfold g I at bound
  rw [integral_sub intT cT,integral_sub intI cI,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,Real.volume_real_Icc_of_le le] at bound
  linarith only [bound,mul_le_mul_of_nonneg_right len pos]

#print axioms energy_eq
#print axioms raw_integrable
#print axioms raw_dip
#print axioms initial_interval

/-- Integral version of the upper packing estimate in
DOTS.Midpoint.reciprocal_bounds (DotsExposureBound29.lean 68–91).
The ray and the length bound may both be sharpened. -/
theorem weight_ray (r a t : ℝ) (ray : ∀ v ∈ logs s.core, a ≤ v)
    (len : s.core.logLength ≤ t) :
    (∫ v in logs s.core, density s r v) ≤
      exp (r-log s.X-a) * (1-exp (-t)) := by
  have zero := (logLength_nonneg s.core).trans len
  have anti : Antitone (density s r) := by
    intro x y xy
    unfold density
    exact exp_le_exp.mpr (by linarith only [xy])
  have cg : Continuous (density s r) := by unfold density; fun_prop
  have cmp := initial_interval (a := a) (t := a+t) (logs_measurable s.core)
    (finite_logs s.core) ray (by rw [real_logs]; linarith only [len]) anti
    (exp_pos _).le (density_integrable s r) cg.integrableOn_Icc
  refine cmp.trans_eq ?_
  have form : density s r = fun v => exp ((r-log s.X)-v) := by
    funext v
    unfold density
    ring_nf
  rw [form,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right zero),
    intervalIntegral.integral_comp_sub_left,integral_exp,
    show r-log s.X-(a+t) = (r-log s.X-a)+(-t) by ring,exp_add]
  ring

theorem weight_length (r : ℝ) :
    (∫ v in logs s.core, density s r v) ≤
      exp r * s.b / s.X * (1-exp (-s.core.logLength)) := by
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  refine (weight_ray s r (-log s.b) _ (fun _ hv => (core_subset s hv).1) le_rfl).trans_eq ?_
  rw [sub_neg_eq_add,exp_add,exp_sub,exp_log bp,exp_log s.X_pos,div_mul_eq_mul_div]

include s in
lemma q_gt : 1 < (q:ℝ) := by
  have qn : 1 < q := by
    have h := s.m_ge
    rw [s.m_pow] at h
    by_contra! le
    have x := Nat.pow_le_pow_left le s.u
    rw [one_pow] at x
    omega
  exact_mod_cast qn

include s in
lemma factor_pos : 0 < 1 - 1/(q:ℝ) := by
  have gt := q_gt s
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans gt)).mpr gt)

/-- The regularity buffer at the lower endpoint buys a strict inequality. -/
theorem weight_q_strict (r : ℝ) :
    (∫ v in logs s.core, density s r v) <
      exp r * s.b / s.X * (1-1/(q:ℝ)) := by
  have bp : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have qp := zero_lt_one.trans (q_gt s)
  have mp : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  let d := 1/(s.m:ℝ)^100
  have dp : 0 < d := by unfold d; positivity
  let a := log (1/(s.b:ℝ)+d)
  have lo : -log s.b < a := by
    unfold a
    rw [← log_inv,← one_div]
    exact log_lt_log (by positivity) (lt_add_of_pos_right _ dp)
  have ray (v : ℝ) (hv : v ∈ logs s.core) : a ≤ v := by
    have deep := s.regL.buffer (exp v) hv (exp v-d) (by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos dp])
    have side := (s.regL.subset (interior_subset deep)).1
    exact (log_le_iff_le_exp (by positivity : 0 < 1/(s.b:ℝ)+d)).mpr
      (by linarith only [side])
  have upper := weight_ray s r a (log q) ray (core_le s)
  rw [exp_neg,exp_log qp,← one_div] at upper
  refine upper.trans_lt (mul_lt_mul_of_pos_right ?_ (factor_pos s))
  calc
    _ < exp (r-log s.X-(-log s.b)) := exp_lt_exp.mpr (by linarith only [lo])
    _ = _ := by rw [sub_neg_eq_add,exp_add,exp_sub,exp_log bp,exp_log s.X_pos,div_mul_eq_mul_div]

theorem weight_q (r : ℝ) :
    (∫ v in logs s.core, density s r v) ≤
      exp r * s.b / s.X * (1-1/(q:ℝ)) := (weight_q_strict s r).le

#print axioms weight_length
#print axioms weight_q_strict

/-- Exact cancellation between the raw rescaling and the reciprocal upper bound. -/
theorem product_eq (l r : ℝ) :
    energy s l r * (exp r * s.b / s.X * (1-1/(q:ℝ))) =
      rawEnergy s l r * (s.b:ℝ) * (1-1/(q:ℝ)) := by
  rw [energy_eq]
  have x := s.X_pos
  field_simp

theorem raw_discrepancy_lt (l r : ℝ) {A : ℝ} (hA : 0 < A)
    (small : rawEnergy s l r * (s.b:ℝ) * (1-1/(q:ℝ)) ≤ A^2) :
    discrepancy s l r < A := by
  have b := s.b_pos
  have x := s.X_pos
  have pos := factor_pos s
  refine discrepancy_lt_of_weight_lt s l r hA (by positivity) (weight_q_strict s r) ?_
  rw [le_div_iff₀ (by positivity),product_eq]
  exact small

theorem improved_dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (small : rawEnergy s l r ≤ (36*(r-l)^2*s.b/(s.m:ℝ)^2)/(1-1/(q:ℝ))) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  have b := s.b_pos
  have m := s.m_pos
  have hp := sub_pos.mpr lr
  refine dip_of_discrepancy s lr inside (raw_discrepancy_lt s l r (by positivity) ?_)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right ((le_div_iff₀ (factor_pos s)).mp small)
    (Nat.cast_nonneg s.b : (0:ℝ) ≤ s.b)).trans_eq ?_
  rw [div_pow]
  ring

#print axioms raw_discrepancy_lt
#print axioms improved_dip

end PrimeOrb.TurnRaw
