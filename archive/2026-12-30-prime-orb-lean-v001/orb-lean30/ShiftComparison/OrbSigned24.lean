import TurnExact
import TurnLocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Signed and shifted integrals for actual turn scales

I reuse TurnShift and TurnFlat from the companion proof sources with fresh namespaces,
and prove the missing identities and the comparison on the exact threshold.
-/

/-!
# Recovery of the signed test from shifted positive parts

The shift is chosen after the scale and the interval. Its size is not uniform.
We integrate two elementary inequalities. Their difference is bounded
independently of the shift.
-/
noncomputable section
namespace PrimeOrb.Signed24
open Real MeasureTheory Filter Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnRaw PrimeOrb.TurnRays
open PrimeOrb.TurnExact
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

/-- Exact when x is nonnegative. -/
lemma between {x a h : ℝ} (ha : 0 ≤ a) (hx : -h ≤ x) :
    (max x 0)^2 + 2*a*x + a^2 ≤ (max (x+a) 0)^2 ∧
    (max (x+a) 0)^2 ≤ (max x 0)^2 + 2*a*x + a^2 + h^2 := by
  rcases le_total 0 x with xp|xn
  · rw [max_eq_left xp,max_eq_left (add_nonneg xp ha)]
    constructor <;> linarith only [sq_nonneg h]
  rw [max_eq_right xn]
  have cap := pow_le_pow_left₀ (neg_nonneg.mpr xn) (show -x ≤ h by linarith only [hx]) 2
  rcases le_total 0 (x+a) with xap|xam
  · rw [max_eq_left xap]
    constructor <;> linarith only [cap,sq_nonneg x]
  · rw [max_eq_right xam]
    constructor
    · linarith only [mul_nonpos_of_nonneg_of_nonpos ha xam,sq_nonneg a]
    · linarith only [cap,sq_nonneg (x+a)]

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def moved (l r n v : ℝ) := exp v * (max (E s l r v+n*exp (-v)) 0)^2
def shifted (l r n : ℝ) := ∫ v in logs s.core, moved s l r n v
def poly (l r n v : ℝ) :=
  exp v * (max (E s l r v) 0)^2 + 2*n*E s l r v + n^2*exp (-v)
def cost (l r : ℝ) := ∫ v in logs s.core, exp v * (r-l)^2

theorem bounds (l r v : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    poly s l r n v ≤ moved s l r n v ∧
    moved s l r n v ≤ poly s l r n v + exp v * (r-l)^2 := by
  have low : -(r-l) ≤ E s l r v := by
    unfold E Peak.slice
    rw [← zero_sub]
    exact sub_le_sub (sum_nonneg fun p _ => positive_turn p) le_rfl
  obtain ⟨a,b⟩ := between (mul_nonneg hn (exp_pos (-v)).le) low
  have eq : poly s l r n v =
      exp v * ((max (E s l r v) 0)^2 + 2*(n*exp (-v))*E s l r v + (n*exp (-v))^2) := by
    unfold poly
    rw [exp_neg]
    field_simp
  rw [eq, moved, ← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left a (exp_pos _).le,mul_le_mul_of_nonneg_left b (exp_pos _).le⟩

theorem poly_int (l r n : ℝ) : IntegrableOn (poly s l r n) (logs s.core) :=
  ((raw_integrable s l r).add ((E_integrable s l r).const_mul (2*n))).add
    ((reciprocal_integrable s).const_mul (n^2))

theorem cost_int (l r : ℝ) : IntegrableOn (fun v => exp v * (r-l)^2) (logs s.core) :=
  (show Continuous (fun v : ℝ => exp v * (r-l)^2) by fun_prop).integrableOn_Icc.mono_set
    (core_subset s)

theorem moved_int (l r : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    IntegrableOn (moved s l r n) (logs s.core) := by
  have m := (E_integrable s l r).aemeasurable.add
    ((reciprocal_integrable s).const_mul n).aemeasurable
  have ae : AEMeasurable (moved s l r n) (volume.restrict (logs s.core)) :=
    continuous_exp.aemeasurable.mul ((m.max aemeasurable_const).pow_const (2:ℕ))
  apply Integrable.mono' ((poly_int s l r n).add (cost_int s l r)) ae.aestronglyMeasurable
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ moved s l r n v by unfold moved; positivity)]
  exact (bounds s l r v hn).2

theorem poly_sum (l r n : ℝ) :
    (∫ v in logs s.core, poly s l r n v) =
      rawEnergy s l r + 2*n*discrepancy s l r + n^2*reciprocal s := by
  unfold poly
  have u := (E_integrable s l r).const_mul (2*n)
  have w := (reciprocal_integrable s).const_mul (n^2)
  have g : IntegrableOn (fun v => exp v * (max (E s l r v) 0)^2 + 2*n*E s l r v) (logs s.core) :=
    (raw_integrable s l r).add u
  rw [integral_add g w,integral_add (raw_integrable s l r) u,
    integral_const_mul,integral_const_mul]
  rfl

theorem compare (l r : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    rawEnergy s l r + 2*n*discrepancy s l r + n^2*reciprocal s ≤ shifted s l r n ∧
    shifted s l r n ≤
      rawEnergy s l r + 2*n*discrepancy s l r + n^2*reciprocal s + cost s l r := by
  rw [← poly_sum,shifted,cost,← integral_add (poly_int s l r n) (cost_int s l r)]
  have m := moved_int s l r hn
  exact ⟨integral_mono (poly_int s l r n) m (fun v => (bounds s l r v hn).1),
    integral_mono m ((poly_int s l r n).add (cost_int s l r)) (fun v => (bounds s l r v hn).2)⟩

def Test (l r A n : ℝ) :=
  shifted s l r n * reciprocal s ≤ (A + n*reciprocal s)^2

theorem test_implies (l r : ℝ) {n A : ℝ} (hn : 0 ≤ n) (ha : 0 < A)
    (small : Test s l r A n) : discrepancy s l r < A := by
  have hw : 0 ≤ reciprocal s := integral_nonneg fun v => (exp_pos _).le
  by_contra! high
  have prior := mul_le_mul_of_nonneg_right (compare s l r hn).1 hw
  have plus := mul_le_mul_of_nonneg_right high (show 0 ≤ 2*n*reciprocal s by positivity)
  have base : rawEnergy s l r * reciprocal s ≤ A^2 := by
    unfold Test at small
    linarith only [prior,plus,small]
  exact (exact_discrepancy s l r ha base).not_ge high

theorem eventually_test (l r A : ℝ) (good : discrepancy s l r < A) :
    ∀ᶠ n : ℕ in atTop, Test s l r A n := by
  have hw : 0 ≤ reciprocal s := integral_nonneg fun v => (exp_pos _).le
  rcases hw.eq_or_lt with zero|pos
  · exact Eventually.of_forall fun n => by
      rw [Test,← zero,mul_zero]
      exact sq_nonneg _
  let d := 2*reciprocal s*(A-discrepancy s l r)
  have dp : 0 < d := mul_pos (by positivity) (sub_pos.mpr good)
  let t := ((rawEnergy s l r + cost s l r)*reciprocal s - A^2)/d
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop t)]
    with n hi
  have cap := (div_le_iff₀ dp).mp hi
  have up := mul_le_mul_of_nonneg_right
    (compare s l r (show 0 ≤ (n:ℝ) by positivity)).2 pos.le
  unfold Test
  unfold d at cap
  linarith only [up,cap]

theorem shifted_iff (l r : ℝ) {A : ℝ} (ha : 0 < A) :
    discrepancy s l r < A ↔ ∃ n : ℕ, Test s l r A n := by
  refine ⟨fun m => (eventually_test s l r A m).exists, ?_⟩
  rintro ⟨n,hn⟩
  exact test_implies s l r (Nat.cast_nonneg n) ha hn

theorem shifted_eventually_iff (l r : ℝ) {A : ℝ} (ha : 0 < A) :
    discrepancy s l r < A ↔ ∀ᶠ n : ℕ in atTop, Test s l r A n :=
  ⟨eventually_test s l r A, fun h => (shifted_iff s l r ha).2 h.exists⟩

theorem zero_test (l r A : ℝ) :
    Test s l r A 0 ↔ rawEnergy s l r * reciprocal s ≤ A^2 := by
  simp [Test,shifted,moved,rawEnergy]

#print axioms between
#print axioms moved_int
#print axioms compare
#print axioms test_implies
#print axioms eventually_test
#print axioms shifted_iff
#print axioms shifted_eventually_iff
#print axioms zero_test

/-- Theorem 24.1, fixed interval. The weak inequality at any one integer
already forces strictness of the signed comparison. -/
theorem fixed {l r : ℝ} (lr : l < r) :
    (discrepancy s l r < allowance s l r ↔ ∃ n : ℕ,
      reciprocal s * shifted s l r n ≤ (allowance s l r + n*reciprocal s)^2) ∧
    (discrepancy s l r < allowance s l r ↔ ∀ᶠ n : ℕ in atTop,
      reciprocal s * shifted s l r n ≤ (allowance s l r + n*reciprocal s)^2) := by
  simpa only [Test, mul_comm (reciprocal s)] using
    And.intro (shifted_iff s l r (allowance_pos s lr))
      (shifted_eventually_iff s l r (allowance_pos s lr))

/-- Above the threshold the positive part disappears on the whole core. -/
theorem unclipped {l r n v : ℝ} (lr : l < r) (hn : (s.b:ℝ)*(r-l) ≤ n)
    (hv : v ∈ logs s.core) :
    moved s l r n v = exp v * E s l r v ^ 2 + 2*n*E s l r v + n^2*exp (-v) := by
  have bp := (s.regL.subset (s.regL.core_subset (show exp v ∈ s.core.carrier from hv))).2
  have low : -(r-l) ≤ E s l r v := by
    unfold E Peak.slice
    rw [← zero_sub]
    exact sub_le_sub (sum_nonneg fun p _ => positive_turn p) le_rfl
  have cap : r-l ≤ n * exp (-v) := by
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos v), mul_comm]
    exact (mul_le_mul_of_nonneg_right bp (sub_pos.mpr lr).le).trans hn
  unfold moved
  rw [max_eq_left (by linarith only [low,cap] : 0 ≤ E s l r v + n * exp (-v)),exp_neg]
  field_simp
  ring

def full (l r : ℝ) := ∫ v in logs s.core, exp v * E s l r v ^ 2

theorem shifted_polynomial {l r n : ℝ} (lr : l < r) (hn : (s.b:ℝ)*(r-l) ≤ n) :
    shifted s l r n = full s l r + 2*n*discrepancy s l r + n^2*reciprocal s := by
  have hp := sub_pos.mpr lr
  have nn : 0 ≤ n := le_trans (by positivity) hn
  have eq : (fun v => exp v * E s l r v ^ 2) =ᵐ[volume.restrict (logs s.core)]
      (fun v => moved s l r n v - 2*n*E s l r v - n^2*exp (-v)) := by
    refine (ae_restrict_iff' (logs_measurable _)).2 (ae_of_all _ fun v hv => ?_)
    dsimp only
    rw [unclipped s lr hn hv]
    ring
  have mv := moved_int s l r nn
  have u := (E_integrable s l r).const_mul (2*n)
  have w := (reciprocal_integrable s).const_mul (n^2)
  have j : IntegrableOn (fun v => moved s l r n v - 2*n*E s l r v) (logs s.core) := mv.sub u
  rw [full, integral_congr_ae eq, integral_sub j w,
    integral_sub mv u,integral_const_mul,integral_const_mul]
  change shifted s l r n = shifted s l r n - 2*n*discrepancy s l r -
    n^2*reciprocal s + 2*n*discrepancy s l r + n^2*reciprocal s
  ring

theorem difference {l r n : ℝ} (lr : l < r) (hn : (s.b:ℝ)*(r-l) ≤ n) :
    shifted s l r (n+1) - shifted s l r n =
      (2*n+1)*reciprocal s + 2*discrepancy s l r := by
  rw [shifted_polynomial s lr (by linarith only [hn] : (s.b:ℝ)*(r-l) ≤ n+1),
    shifted_polynomial s lr hn]
  ring

theorem two_readings {l r : ℝ} (lr : l < r) (short : r-l < 1/(s.b:ℝ)) :
    discrepancy s l r < allowance s l r ↔
      shifted s l r 2 - shifted s l r 1 < 3*reciprocal s + 2*allowance s l r := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hn : (s.b:ℝ)*(r-l) ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ bp).mp short).le
  have h := difference s lr hn
  norm_num at h
  constructor <;> intro j <;> linarith only [h,j]

theorem two_iff :
    (∃ u ∈ s.H.carrier, Paper.turnMass s u < log q + 6*(s.b:ℝ)/s.m) ↔
    ∃ l r : ℝ, Set.Icc l r ⊆ logs s.H ∧ 0 < r-l ∧ r-l < 1/(s.b:ℝ) ∧
      shifted s l r 2 - shifted s l r 1 < 3*reciprocal s + 2*allowance s l r := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [TurnLocal.signed_iff s _ (one_div_pos.mpr bp)]
  constructor
  · rintro ⟨l,r,short,lr,hi,small⟩
    exact ⟨l,r,hi,sub_pos.mpr lr,short,(two_readings s lr short).mp small⟩
  · rintro ⟨l,r,hi,lr,short,small⟩
    exact ⟨l,r,short,sub_pos.mp lr,hi,(two_readings s (sub_pos.mp lr) short).mpr small⟩

#print axioms fixed
#print axioms shifted_polynomial
#print axioms difference
#print axioms two_readings
#print axioms two_iff

/-- Example 24.2. The two endpoints have measure zero. -/
def model (n : ℝ) :=
  ∫ v in Set.Ioc 0 (log 2), exp v * (max (1 + n*exp (-v)) 0)^2

theorem example_values :
    (∫ v in Set.Ioc 0 (log 2), exp (-v)) = 1/2 ∧
    (∫ _v in Set.Ioc 0 (log 2), (1:ℝ)) = log 2 ∧
    (∫ v in Set.Ioc 0 (log 2), exp v) = 1 := by
  have h := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  constructor
  · rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_comp_neg,
      integral_exp, neg_zero,exp_zero,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  constructor
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le h,sub_zero,mul_one]
  · rw [← intervalIntegral.integral_of_le h, integral_exp,exp_zero,
      exp_log (by norm_num : (0:ℝ)<2)]
    norm_num

theorem example_energy {n : ℝ} (hn : 0 ≤ n) :
    model n = 1 + 2*n*log 2 + n^2/2 := by
  have e : (fun v => exp v * (max (1 + n*exp (-v)) 0)^2) =
      (fun v => exp v + 2*n*1 + n^2*exp (-v)) := by
    funext v
    rw [max_eq_left (by positivity : 0 ≤ 1 + n*exp (-v)),exp_neg]
    field_simp
    ring
  let S := Set.Ioc 0 (log 2)
  have ia : IntegrableOn exp S := continuous_exp.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ib : IntegrableOn (fun _ : ℝ => (1:ℝ)) S := integrableOn_const (by simp [S])
  have ic : IntegrableOn (fun v => exp (-v)) S :=
    (continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have j : IntegrableOn (fun v => exp v + 2*n*1) S := ia.add (ib.const_mul (2*n))
  rw [model,e,integral_add j (ic.const_mul (n^2)),
    integral_add ia (ib.const_mul (2*n)),integral_const_mul,integral_const_mul,
    example_values.1,example_values.2.1,example_values.2.2]
  ring

theorem example_strict {n : ℝ} (hn : 0 ≤ n) :
    log 2 < √(model n/2) - n/2 := by
  rw [lt_sub_iff_add_lt,Real.lt_sqrt (by positivity), example_energy hn]
  have p : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  nlinarith only [p,Real.log_two_lt_d9]

theorem example_one :
    log 2 < 0.695 ∧ 0.695 < √(model 1/2) - 1/2 := by
  refine ⟨by linarith only [Real.log_two_lt_d9],?_⟩
  rw [lt_sub_iff_add_lt,Real.lt_sqrt (by norm_num),example_energy (by norm_num : (0:ℝ)≤1)]
  linarith only [Real.log_two_gt_d9]

#print axioms example_values
#print axioms example_energy
#print axioms example_strict
#print axioms example_one
end PrimeOrb.Signed24
end


/-!
# An unweighted square for a sharp prime interval

The regularity buffer gives a strict inequality for the logarithmic
length of the core. We use the same logarithmic measure for the
discrepancy and its positive square. For q = 2 its mass is below one
regardless of the position and fragmentation of the core.
-/

noncomputable section
namespace PrimeOrb.Flat24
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

/-- The stated quantitative gap also holds when the core is empty. -/
theorem buffer : s.core.logLength + 1/((s.b:ℝ)*s.m^100) ≤ log q := by
  rw [mul_comm (s.b:ℝ),div_mul_eq_div_div]
  by_cases ne : s.core.carrier.Nonempty
  · exact core_gap s ne
  have z : logs s.core = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hv => ne ⟨_,hv⟩)
  rw [← real_logs,z,measureReal_empty,zero_add]
  have hq : (2:ℝ) ≤ q := by
    have h : 1 < q := by exact_mod_cast q_gt s
    have h2 : 2 ≤ q := h
    exact_mod_cast h2
  have hb : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have hm : (1:ℝ) ≤ (s.m:ℝ)^100 := one_le_pow₀ (by exact_mod_cast s.m_pos)
  calc
    _ ≤ (1:ℝ)/2 := (div_le_div_of_nonneg_right (div_le_self zero_le_one hm) (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) hb)
    _ ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    _ ≤ log q := log_le_log (by norm_num) hq

theorem flat_strict (lr : l < r)
    (small : log q * square s l r ≤ allowance s l r ^ 2) :
    discrepancy s l r < allowance s l r :=
  strict s l r (allowance_pos s lr) (log_pos (q_gt s)) (core_lt s)
    (by rwa [mul_comm])

theorem flat_two (t : Scale 2 P) (lr : l < r) (inside : Set.Ioc l r ⊆ logs t.H)
    (small : square t l r ≤ 36*(r-l)^2*(t.b:ℝ)^2/(t.m:ℝ)^2) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass t (exp y) < log (2:ℕ) + 6*(t.b:ℝ)/t.m := by
  apply two t lr inside
  exact small.trans_eq (by ring)

theorem raw_flat {a d : ℝ} (l r : ℝ)
    (sub : s.core.carrier ⊆ Set.Icc a d) :
    a * square s l r ≤ rawEnergy s l r ∧ rawEnergy s l r ≤ d * square s l r := by
  have i := integrable s l r
  have j := raw_integrable s l r
  unfold rawEnergy square
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono_ae (i.const_mul a) j ?_
    exact (ae_restrict_iff' (logs_measurable _)).2 (ae_of_all _ fun v hv =>
      mul_le_mul_of_nonneg_right (sub hv).1 (sq_nonneg _))
  · refine integral_mono_ae j (i.const_mul d) ?_
    exact (ae_restrict_iff' (logs_measurable _)).2 (ae_of_all _ fun v hv =>
      mul_le_mul_of_nonneg_right (sub hv).2 (sq_nonneg _))

/-- Lower rearrangement. I subtract the density at the left endpoint of
the comparison interval before expanding both integrals. -/
theorem reciprocal_lower {d : ℝ} (hd : 0 < d) (ray : ∀ x ∈ s.core.carrier, x ≤ d) :
    (exp s.core.logLength - 1)/d ≤ reciprocal s := by
  let a := log d - s.core.logLength
  let I := Set.Icc a (log d)
  let f := fun v : ℝ => exp (-v)
  let g := fun v => f v - f a
  have ab : a ≤ log d := sub_le_self _ (logLength_nonneg s.core)
  have anti : Antitone f := fun _ _ h => exp_le_exp.mpr (neg_le_neg h)
  have i : IntegrableOn f I := (continuous_exp.comp continuous_neg).integrableOn_Icc
  have j : IntegrableOn f (logs s.core) := TurnExact.reciprocal_integrable s
  have cI := integrableOn_const (C := f a) (by simp [I] : volume I ≠ ⊤)
  have cT := integrableOn_const (C := f a) (finite_logs s.core)
  have iG : IntegrableOn g I := i.sub cI
  have tG : IntegrableOn g (logs s.core) := j.sub cT
  have cmp : I.indicator g ≤ (logs s.core).indicator g := by
    intro v
    by_cases hv : v ∈ I
    · rw [Set.indicator_of_mem hv]
      by_cases h : v ∈ logs s.core
      · rw [Set.indicator_of_mem h]
      rw [Set.indicator_of_notMem h]
      exact sub_nonpos.mpr (anti hv.1)
    rw [Set.indicator_of_notMem hv]
    by_cases h : v ∈ logs s.core
    · rw [Set.indicator_of_mem h]
      have va : v ≤ a := le_of_not_ge fun av => hv ⟨av,(le_log_iff_exp_le hd).mpr (ray _ h)⟩
      exact sub_nonneg.mpr (anti va)
    rw [Set.indicator_of_notMem h]
  have hi : MeasurableSet I := measurableSet_Icc
  have ht := logs_measurable s.core
  have h := integral_mono ((integrable_indicator_iff hi).mpr iG)
    ((integrable_indicator_iff ht).mpr tG) cmp
  rw [integral_indicator hi,integral_indicator ht] at h
  unfold g at h
  have vol : volume.real I = s.core.logLength := by
    rw [Real.volume_real_Icc_of_le ab]; unfold a; ring
  rw [integral_sub i cI,integral_sub j cT,setIntegral_const,setIntegral_const,real_logs,vol,
    sub_le_sub_iff_right] at h
  refine le_trans (le_of_eq ?_) h
  unfold f I
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_comp_neg,integral_exp]
  unfold a
  rw [neg_sub,exp_sub,exp_neg,exp_log hd]
  ring

#print axioms buffer
#print axioms flat_strict
#print axioms flat_two
#print axioms raw_flat
#print axioms reciprocal_lower

/-- Adjacent listed intervals can share an endpoint. As in TurnIntegral.volume_logs
I pass to the half-open intervals before summing. -/
theorem reciprocal_sum (B : Band) :
    (∫ v in logs B, exp (-v)) =
      ∑ i ∈ B.intervals, (i.1⁻¹ - i.2⁻¹) := by
  let R := fun i : ℝ × ℝ => Set.Icc (log i.1) (log i.2)
  let U := fun i : ℝ × ℝ => Set.Ioc (log i.1) (log i.2)
  have dis : (B.intervals : Set (ℝ × ℝ)).PairwiseDisjoint U := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases B.separated i hi j hj hne with h|h
    · exact hz.1.not_ge (hy.2.trans (log_le_log ((B.pos i hi).trans (B.lt i hi)) h))
    · exact hy.1.not_ge (hz.2.trans (log_le_log ((B.pos j hj).trans (B.lt j hj)) h))
  have e : logs B = ⋃ i ∈ B.intervals, R i := by
    ext x
    simp only [logs,Set.mem_preimage,Band.mem_carrier,Set.mem_iUnion,exists_prop]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    rw [Set.mem_Icc,← log_le_iff_le_exp (B.pos i hi),
      ← le_log_iff_exp_le ((B.pos i hi).trans (B.lt i hi))]
    rfl
  have eq : (⋃ i ∈ B.intervals, R i) =ᵐ[volume] ⋃ i ∈ B.intervals, U i :=
    ae_eq_set_biUnion (t := R) (t' := U) B.intervals.countable_toSet
      (fun _ _ => Ioc_ae_eq_Icc.symm)
  have f (i : ℝ × ℝ) : IntegrableOn (fun v => exp (-v)) (U i) :=
    (continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [e,Measure.restrict_congr_set eq,integral_biUnion_finset B.intervals
    (fun i _ => measurableSet_Ioc) dis (fun i _ => f i)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := B.pos i hi
  have k := h.trans (B.lt i hi)
  rw [← intervalIntegral.integral_of_le (log_le_log h (B.lt i hi).le),
    intervalIntegral.integral_comp_neg,integral_exp,exp_neg,exp_neg,
    exp_log h,exp_log k]

theorem ray_price (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    {a : ℝ} (ha : 0 < a) (ray : ∀ x ∈ s.L.carrier, a ≤ x)
    (small : rawEnergy s l r ≤ (36*(r-l)^2*(s.b:ℝ)^2*a/(s.m:ℝ)^2)/(1-1/(q:ℝ))) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  apply ray_dip s lr inside ha ray
  have b := s.b_pos
  have m := s.m_pos
  have h := sub_pos.mpr lr
  have le : 6*(r-l)*s.b/s.m ≤ allowance s l r := by
    unfold PrimeOrb.TurnRays.allowance
    rw [show 6*(r-l)*s.b/s.m = (r-l)*(6*(s.b:ℝ)/s.m) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [core_le s]) h.le
  refine ((le_div_iff₀ (factor_pos s)).mp small).trans ?_
  calc
    _ = a*(6*(r-l)*s.b/s.m)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) ha.le

theorem top_price (lr : l < r) (inside : Set.Ioc l r ⊆ logs s.H)
    (ray : ∀ x ∈ s.L.carrier, (s.b:ℝ)/q ≤ x)
    (small : rawEnergy s l r ≤ 36*(r-l)^2*(s.b:ℝ)^3 / ((s.m:ℝ)^2*((q:ℝ)-1))) :
    ∃ y ∈ Set.Ioo l r, Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m := by
  have hp := zero_lt_one.trans (q_gt s)
  have hb := s.b_pos
  have hm := s.m_pos
  have ht := sub_pos.mpr (q_gt s)
  have hf := factor_pos s
  apply ray_price s lr inside (by positivity) ray
  refine small.trans_eq ?_
  rw [eq_div_iff hf.ne',show 1 - 1/(q:ℝ) = ((q:ℝ)-1)/q by rw [sub_div,div_self hp.ne']]
  field_simp

#print axioms reciprocal_sum
#print axioms ray_price
#print axioms top_price

theorem core_positive : 0 < s.core.logLength := by
  have h : 1 < q := by exact_mod_cast q_gt s
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q from h)
  have m : (2:ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have im := one_div_le_one_div_of_le (by norm_num : 0 < (2:ℝ)^3)
    (pow_le_pow_left₀ (by norm_num) m 3)
  linarith only [s.regL.core_length,Real.log_two_gt_d9,log_le_log (by norm_num) hq,im]

theorem reciprocal_positive : 0 < reciprocal s := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have d := sub_pos.mpr (Real.one_lt_exp_iff.mpr (core_positive s))
  exact (div_pos d b).trans_le (reciprocal_lower s b
    (fun _ hx => (s.regL.subset (s.regL.core_subset hx)).2))

#print axioms core_positive
#print axioms reciprocal_positive

/-- A common dilation by exp d translates the logarithmic core. Both scales
must be admissible, and the arithmetic scale X stays fixed. -/
theorem dilation {q' : ℕ} {P' : ScaleParams} (t : Scale q' P')
    (l r d : ℝ) (same : t.X = s.X)
    (move : ∀ x, x * exp d ∈ t.core.carrier ↔ x ∈ s.core.carrier) :
    rawEnergy t (l+d) (r+d) = exp d * rawEnergy s l r ∧
    reciprocal t = exp (-d) * reciprocal s ∧
    rawEnergy t (l+d) (r+d) * reciprocal t = rawEnergy s l r * reciprocal s := by
  have tr (f : ℝ → ℝ) :
      (∫ v in logs t.core, f v) = ∫ v in logs s.core, f (v+d) := by
    rw [← integral_indicator (logs_measurable _),← integral_indicator (logs_measurable _),
      ← integral_add_right_eq_self ((logs t.core).indicator f) d]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    have e : v+d ∈ logs t.core ↔ v ∈ logs s.core := by
      change exp (v+d) ∈ t.core.carrier ↔ _
      rw [exp_add]
      exact move (exp v)
    by_cases h : v ∈ logs s.core
    · simp only [Set.indicator_of_mem h,Set.indicator_of_mem (e.mpr h)]
    simp only [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt e.mp h)]
  have point (v : ℝ) : E t (l+d) (r+d) (v+d) = E s l r v := by
    unfold E OrbArithmetic.Peak.slice
    rw [same,show v+d-(r+d-log s.X) = v-(r-log s.X) by ring,
      show v+d-(l+d-log s.X) = v-(l-log s.X) by ring,add_sub_add_right_eq_sub]
  have a : rawEnergy t (l+d) (r+d) = exp d * rawEnergy s l r := by
    unfold rawEnergy
    rw [tr,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    dsimp only
    rw [point,exp_add]
    ring
  have b : reciprocal t = exp (-d) * reciprocal s := by
    unfold reciprocal
    rw [tr,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    dsimp only
    rw [neg_add,exp_add]
    ring
  refine ⟨a,b,?_⟩
  rw [a,b,exp_neg]
  field_simp

#print axioms dilation

/-- The constant quadratic term cancels above bh. -/
theorem residual (lr : l < r) {n : ℝ} (hn : (s.b:ℝ)*(r-l) ≤ n) :
    reciprocal s * Signed24.shifted s l r n -
        (allowance s l r + n*reciprocal s)^2 =
      reciprocal s * Signed24.full s l r - (allowance s l r)^2 -
        2*n*reciprocal s*(allowance s l r - discrepancy s l r) := by
  rw [Signed24.shifted_polynomial s lr hn]
  ring

/-- The strict version holds for every integer beyond the explicit threshold. -/
theorem strict_tail (lr : l < r) (h : discrepancy s l r < allowance s l r) :
    ∀ᶠ n : ℕ in atTop,
      reciprocal s * Signed24.shifted s l r n < (allowance s l r + n*reciprocal s)^2 := by
  let t := (reciprocal s * Signed24.full s l r - (allowance s l r)^2) /
    (2*reciprocal s*(allowance s l r - discrepancy s l r))
  have p := reciprocal_positive s
  have k := sub_pos.mpr h
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((s.b:ℝ)*(r-l))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop t)] with n hn ht
  apply sub_neg.mp
  rw [residual s lr hn]
  unfold t at ht
  have g := (div_lt_iff₀ (by positivity : 0 < 2*reciprocal s*
    (allowance s l r - discrepancy s l r))).mp ht
  linarith only [g]

#print axioms residual
#print axioms strict_tail
end PrimeOrb.Flat24
end


