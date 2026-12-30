import TurnRays

/-!
# An unweighted square for a sharp prime interval

The regularity buffer gives a strict inequality for the logarithmic
length of the core. We use the same logarithmic measure for the
discrepancy and its positive square. For q = 2 its mass is below one
regardless of the position and fragmentation of the core.
-/

noncomputable section
namespace PrimeOrb.TurnFlat
open Real MeasureTheory Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnRaw PrimeOrb.TurnRays
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r : ℝ}

theorem core_gap (ne : s.core.carrier.Nonempty) :
    s.core.logLength + (1/(s.m:ℝ)^100)/s.b ≤ log q := by
  let d : ℝ := 1/(s.m:ℝ)^100
  have mp := s.m_pos
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨x,hx,hmin⟩ := s.core.isCompact.exists_isLeast ne
  have xp := s.core.pos_of_mem hx
  have xb := (s.regL.subset (s.regL.core_subset hx)).2
  have band : Set.Icc (x-d) x ⊆ s.L.carrier := by
    intro y hy
    apply interior_subset (s.regL.buffer x hx y _)
    change |y-x| ≤ d
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith only [hy.1]
  have pos := s.L.pos_of_mem (band (Set.left_mem_Icc.mpr (sub_le_self x dp.le)))
  let J := Set.Ico (log (x-d)) (log x)
  have inside : J ⊆ logs s.L := by
    intro v hv
    exact band ⟨(log_le_iff_le_exp pos).mp hv.1, ((lt_log_iff_exp_lt xp).mp hv.2).le⟩
  have dis : Disjoint (logs s.core) J := by
    refine Set.disjoint_left.mpr ?_
    intro v hv hj
    exact (not_lt_of_ge (hmin hv)) ((lt_log_iff_exp_lt xp).mp hj.2)
  have sub : logs s.core ∪ J ⊆ logs s.L := Set.union_subset
    (Set.preimage_mono s.regL.core_subset) inside
  have le := measureReal_mono sub (finite_logs s.L)
  have ord := log_le_log pos (sub_le_self x dp.le)
  rw [measureReal_union dis measurableSet_Ico (finite_logs s.core) (by simp [J]),
    real_logs,real_logs,s.regL.fundamental.length, Real.volume_real_Ico_of_le ord] at le
  have t := log_le_sub_one_of_pos (div_pos pos xp)
  rw [log_div pos.ne' xp.ne',sub_div,div_self xp.ne'] at t
  have h : d/(s.b:ℝ) ≤ d/x := div_le_div_of_nonneg_left dp.le xp xb
  change s.core.logLength + d/(s.b:ℝ) ≤ log q
  linarith only [h,t,le]

theorem core_lt : s.core.logLength < log q := by
  by_cases ne : s.core.carrier.Nonempty
  · have mp := s.m_pos
    have bp := s.b_pos
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (core_gap s ne)
  have z : logs s.core = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hv => ne ⟨_,hv⟩)
  rw [← real_logs,z,measureReal_empty]
  exact log_pos (q_gt s)

def square (l r : ℝ) : ℝ := ∫ v in logs s.core, (max (E s l r v) 0)^2

theorem integrable (l r : ℝ) :
    IntegrableOn (fun v => (max (E s l r v) 0)^2) (logs s.core) := by
  have ae : AEMeasurable (fun v => (max (E s l r v) 0)^2) (volume.restrict (logs s.core)) :=
    ((E_integrable s l r).aemeasurable.max aemeasurable_const).pow_const (2:ℕ)
  refine Integrable.mono' ((raw_integrable s l r).const_mul (s.b:ℝ))
    ae.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (logs_measurable _)).2 (ae_of_all _ fun v hv => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have pos : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have h := exp_le_exp.mpr (core_subset s hv).1
  rw [exp_neg,exp_log pos,← one_div,div_le_iff₀ pos,mul_comm] at h
  exact h

theorem compare (l r : ℝ) {A W : ℝ} (ha : 0 < A) (hw : 0 < W) :
    2*A*W*discrepancy s l r ≤ W^2 * square s l r + A^2 * s.core.logLength := by
  let f := E s l r
  have cmp : (∫ v in logs s.core, 2*A*W*f v) ≤
      ∫ v in logs s.core, W^2 * (max (f v) 0)^2 + A^2 := by
    apply integral_mono ((E_integrable s l r).const_mul _)
      (((integrable s l r).const_mul _).add (integrableOn_const (finite_logs s.core)))
    intro v
    change 2*A*W*f v ≤ W^2 * (max (f v) 0)^2 + A^2
    have h := mul_le_mul_of_nonneg_left (le_max_left (f v) 0)
      (show 0 ≤ 2*A*W by positivity)
    linarith only [h,sq_nonneg (W*max (f v) 0-A)]
  rw [integral_const_mul, integral_add ((integrable s l r).const_mul _)
      (integrableOn_const (finite_logs s.core)), integral_const_mul, setIntegral_const,
      smul_eq_mul, real_logs, mul_comm s.core.logLength] at cmp
  exact cmp

theorem strict (l r : ℝ) {A W : ℝ} (ha : 0 < A) (hw : 0 < W)
    (length : s.core.logLength < W) (small : square s l r * W ≤ A^2) :
    discrepancy s l r < A := by
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*A*W)).mp
  linarith only [compare s l r ha hw, mul_lt_mul_of_pos_left length (pow_pos ha 2),
    mul_le_mul_of_nonneg_left small hw.le]

theorem dip (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (small : square s l r * log q ≤ (allowance s l r)^2) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m :=
  signed_dip s lr inside (strict s l r (allowance_pos s lr)
    (log_pos (q_gt s)) (core_lt s) small)

theorem two (t : Scale 2 P) (lr : l < r) (inside : Set.Ioc l r ⊆ logs t.H)
    (small : square t l r ≤ (6*(r-l)*t.b/t.m)^2) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass t (exp y) < log (2:ℕ) + 6*(t.b:ℝ)/t.m := by
  have hl : t.core.logLength < 1 := by
    have h := core_le t
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have b := t.b_pos
  have m := t.m_pos
  have p := sub_pos.mpr lr
  apply dip_of_discrepancy t lr inside
  exact strict t l r (by positivity) zero_lt_one hl (by rwa [mul_one])

#print axioms core_gap
#print axioms core_lt
#print axioms integrable
#print axioms compare
#print axioms strict
#print axioms dip
#print axioms two
end PrimeOrb.TurnFlat
end
