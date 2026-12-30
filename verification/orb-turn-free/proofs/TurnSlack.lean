import TurnFront
import TurnFlat

/-!
# The prime interval estimate on the first component

A bound on one unit logarithmic window is an arithmetic hypothesis. It
involves neither the core nor the dilation band. I sum its translates
before applying the exact signed identity. In the final conclusion the
positive coefficient is chosen before the lower cutoff on the scale.
The initial interval has the full prescribed length c.
-/

noncomputable section
namespace PrimeOrb.TurnSlack
open Real MeasureTheory Filter
open OrbArithmetic OrbArithmetic.Points
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnFront
open scoped Classical Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- The squared positive error on the sharp interval [exp t,exp(t+h)). -/
def posSquare (h t : ℝ) : ℝ :=
  (max ((∑ p ∈ Sharp.betweenPrimes (exp t) (exp (t+h)), turn p) - h) 0)^2

/-- A one-sided mean square estimate on every sufficiently late unit interval. -/
def UnitBound (h T K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ t : ℝ, T ≤ t →
    IntervalIntegrable (posSquare h) volume t (t+1) ∧
    (∫ v in t..t+1, posSquare h v) ≤ K * exp (-t)

variable {h T K : ℝ}

/-- The factor 2 follows from exp(-1) ≤ 1/2. The right endpoint is unrestricted. -/
theorem blocks (bd : UnitBound h T K) (n : ℕ) {t : ℝ} (ht : T ≤ t) :
    IntervalIntegrable (posSquare h) volume t (t+n) ∧
    (∫ v in t..t+n, posSquare h v) ≤ 2*K*exp (-t) := by
  induction n generalizing t with
  | zero =>
    have k := bd.1
    simp only [Nat.cast_zero,add_zero,intervalIntegral.integral_same]
    exact ⟨IntervalIntegrable.refl, by positivity⟩
  | succ n ih =>
    obtain ⟨a,ab⟩ := bd.2 t ht
    obtain ⟨d,db⟩ := ih (t := t+1) (by linarith only [ht])
    rw [show t+((n+1:ℕ):ℝ) = t+1+n by push_cast; ring]
    refine ⟨a.trans d,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals a d]
    have u : 2*exp (-(t+1)) ≤ exp (-t) := by
      calc
        _ ≤ exp 1 * exp (-(t+1)) := mul_le_mul_of_nonneg_right
          (by linarith only [Real.add_one_le_exp 1]) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
    linarith only [ab,db,mul_le_mul_of_nonneg_left u bd.1]

/-- Translate the integral of the prime window without changing its endpoints. -/
theorem translated (bd : UnitBound h T K) {a z : ℝ} (high : T ≤ a+z)
    {C : Set ℝ} (n : ℕ) (sub : C ⊆ Set.Icc a (a+n)) :
    (∫ v in C, posSquare h (v+z)) ≤ 2*K*exp (-(a+z)) := by
  obtain ⟨intg,small⟩ := blocks bd n high
  rw [show a+z+(n:ℝ) = a+n+z by ring] at intg small
  have hi : IntervalIntegrable (fun v => posSquare h (v+z)) volume a (a+n) :=
    (IntervalIntegrable.comp_add_right_iff (f := posSquare h) (c := z)).mpr intg
  have le : a ≤ a+n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le le).mp hi
  have bound := setIntegral_mono_set hj
    (ae_of_all _ fun v => show 0 ≤ posSquare h (v+z) from sq_nonneg _) (ae_of_all _ sub)
  refine bound.trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_comp_add_right]
  exact small

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def start (r : ℝ) := -log s.b + (log s.X - r)

theorem translated_square (l r : ℝ) :
    TurnFlat.square s l r =
      ∫ v in logs s.core, posSquare (r-l) (v+(log s.X-r)) := by
  unfold TurnFlat.square
  apply setIntegral_congr_fun (logs_measurable _)
  intro v _
  simp only [posSquare,E,Peak.slice]
  rw [show v-(r-log s.X) = v+(log s.X-r) by ring,
    show v-(l-log s.X) = v+(log s.X-r)+(r-l) by ring]

theorem square_estimate {l r : ℝ} (bd : UnitBound (r-l) T K) (high : T ≤ start s r) :
    TurnFlat.square s l r ≤ 2*K*exp (-(start s r)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*log s.b)
  rw [translated_square]
  apply translated bd high n
  intro v hv
  obtain ⟨lo,hi⟩ := core_subset s hv
  exact ⟨lo,by linarith only [hi,hn]⟩

theorem start_ge {i : ℝ × ℝ} (fi : First s i) :
    log s.b ≤ start s (log i.1+P.c) := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have ml : 0 ≤ log s.m := log_nonneg (by exact_mod_cast s.m_pos)
  have bl : 0 ≤ log s.b := log_nonneg (by exact_mod_cast s.b_pos)
  have hi : log i.1 + P.c ≤ log s.b := by
    apply (le_log_iff_exp_le bp).mpr
    exact (s.regH.subset (inside s fi.1
      (show log i.1+P.c ∈ Set.Ioc (log i.1) (log i.1+P.c) from
        ⟨lt_add_of_pos_right _ P.c_pos,le_rfl⟩))).2
  rw [start,s.X_eq,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [ml,bl,hi]

/-- The exponent 49 is (100 - 2)/2. The extra saving comes from the left endpoint. -/
theorem factor {i : ℝ × ℝ} (fi : First s i) :
    exp (-(start s (log i.1+P.c))) ≤
      exp (P.c - P.c^2*log s.m) / ((s.m:ℝ) * (s.b:ℝ)^49)^2 := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have u : 0 < ((s.m:ℝ) * (s.b:ℝ)^49)^2 := by positivity
  rw [le_div_iff₀ u,← exp_log u,← exp_add,exp_le_exp,start,s.X_eq,
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [left_endpoint s fi]

/-- A strict mean and a strict interior value on the same interval. -/
def Success (l r δ : ℝ) : Prop :=
  (∫ v in Set.Ioc l r, Paper.turnMass s (exp v)) < (r-l)*(log q+δ) ∧
  ∃ v ∈ Set.Ioo l r, Paper.turnMass s (exp v) < log q+δ

theorem success_of_square {l r δ : ℝ} (lr : l < r) (sub : Set.Ioc l r ⊆ logs s.H)
    (pos : 0 < δ) (test : TurnFlat.square s l r * log q ≤ ((r-l)*δ)^2) :
    Success s l r δ := by
  have hp := sub_pos.mpr lr
  have w := TurnFlat.strict s l r (mul_pos hp pos) (log_pos (TurnRaw.q_gt s)) (TurnFlat.core_lt s) test
  have below : discrepancy s l r < (r-l)*(log q + δ - s.core.logLength) := by
    refine w.trans_le (mul_le_mul_of_nonneg_left ?_ hp.le)
    linarith only [core_le s]
  refine ⟨?_,signed_dip s lr sub below⟩
  rw [signed_identity s lr.le sub] at below
  linarith only [below]

/-- Finite comparison. Equality in the square test suffices. -/
theorem first_test {i : ℝ × ℝ} (fi : First s i) (bd : UnitBound P.c T K)
    (high : T ≤ log s.b) {η : ℝ} (hp : 0 < η)
    (test : 2*K*log q*exp (P.c - P.c^2*log s.m) ≤ (P.c*η)^2) :
    Success s (log i.1) (log i.1+P.c) (η/((s.m:ℝ)*(s.b:ℝ)^49)) := by
  have bp := s.b_pos
  have mp := s.m_pos
  have qp := log_pos (TurnRaw.q_gt s)
  have k := bd.1
  apply success_of_square s (lt_add_of_pos_right _ P.c_pos) (inside s fi.1) (by positivity)
  have len : log i.1 + P.c - log i.1 = P.c := by ring
  have sq := square_estimate s (l := log i.1) (r := log i.1+P.c) (T := T) (K := K)
    (by rwa [len]) (high.trans (start_ge s fi))
  have x := sq.trans (mul_le_mul_of_nonneg_left (factor s fi) (by positivity))
  rw [len]
  refine (mul_le_mul_of_nonneg_right x qp.le).trans ?_
  let d := (s.m:ℝ)*(s.b:ℝ)^49
  calc
    _ = (2*K*log q*exp (P.c - P.c^2*log s.m)) / d^2 := by unfold d; ring
    _ ≤ (P.c*η)^2 / d^2 := div_le_div_of_nonneg_right test (sq_nonneg d)
    _ = _ := by unfold d; ring

/-- The precise additional power at a specified width is M^(-c²/2). -/
theorem fixed_width {i : ℝ × ℝ} (fi : First s i) (bd : UnitBound P.c T K)
    (high : T ≤ log s.b) {A : ℝ} (ap : 0 < A)
    (constant : 2*K*log q*exp P.c ≤ (P.c*A)^2) :
    Success s (log i.1) (log i.1+P.c)
      ((A * exp (-(P.c^2*log s.m)/2)) / ((s.m:ℝ)*(s.b:ℝ)^49)) := by
  apply first_test s fi bd high (by positivity)
  have u := mul_le_mul_of_nonneg_right constant (exp_pos (-(P.c^2*log s.m))).le
  rw [sub_eq_add_neg,exp_add,← mul_assoc P.c A, mul_pow (P.c*A),
    show exp (-(P.c^2*log s.m)/2)^2 = exp (-(P.c^2*log s.m)) by
      rw [sq,← exp_add]; congr 1; ring]
  rwa [← mul_assoc]

/-- For a fixed scale parameter every positive coefficient eventually works. -/
theorem eventually_first (q : ℕ) (P : ScaleParams) (bd : UnitBound P.c T K)
    {η : ℝ} (hp : 0 < η) :
    ∀ᶠ s in Scale.large q P, ∀ i, First s i →
      Success s (log i.1) (log i.1+P.c) (η/((s.m:ℝ)*(s.b:ℝ)^49)) := by
  have cp := P.c_pos
  have top : Tendsto (fun s : Scale q P => exp (P.c^2 * log s.m)) (Scale.large q P) atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp Scale.tendsto_m_real).const_mul_atTop
      (show 0 < P.c^2 by positivity))
  filter_upwards [(tendsto_log_atTop.comp Scale.tendsto_b_real).eventually
    (eventually_ge_atTop T), top.eventually
    (eventually_ge_atTop (2*K*log q*exp P.c / (P.c*η)^2))] with s hi htest
  intro i fi
  apply first_test s fi bd hi hp
  rw [exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  rw [div_le_iff₀ (by positivity : 0 < (P.c*η)^2)] at htest
  convert htest using 1
  exact mul_comm _ _

/-- The original cardinality conditions alone imply the needed range of h. -/
theorem width_le_one (s : Scale q P) : P.c ≤ 1 := by
  have ml : 0 < log s.m := log_pos (by exact_mod_cast (show 1 < s.m from s.m_ge))
  have le : P.c ≤ P.c⁻¹ :=
    (mul_le_mul_iff_left₀ ml).mp (s.regH.le_card.trans s.regH.card_le)
  by_contra! large
  exact (not_lt_of_ge le) ((inv_lt_one_of_one_lt₀ large).trans large)

/-- The exact endpoint factor, in the units of the prime sum. -/
theorem scale_unit (r : ℝ) :
    exp (-(start s r)) = exp (r-log s.b) / ((s.m:ℝ) * (s.b:ℝ)^49)^2 := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have u : 0 < ((s.m:ℝ) * (s.b:ℝ)^49)^2 := by positivity
  rw [eq_div_iff u.ne',← exp_log u,← exp_add]
  congr 1
  rw [start,s.X_eq,
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  ring

theorem late {r : ℝ} (upper : r ≤ log s.b) :
    log s.b ≤ start s r := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have ml : 0 ≤ log s.m := log_nonneg (by exact_mod_cast s.m_pos)
  have bl : 0 ≤ log s.b := log_nonneg (by exact_mod_cast s.b_pos)
  rw [start,s.X_eq,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [ml,bl,upper]

/-- A single bound for all h and t, with no scale or band in its statement. -/
def Uniform (T K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → UnitBound h T (K*h*(log (2/h))^2)

/-- The error Δ need not be fixed in advance. The endpoint is the right
endpoint of this window, regardless of its position in the band. -/
theorem budget {l r δ : ℝ} (bd : UnitBound (r-l) T K) (high : T ≤ log s.b)
    (upper : r ≤ log s.b)
    (allow : 2*K*log q*exp (r-log s.b) ≤ ((r-l)*δ*((s.m:ℝ)*(s.b:ℝ)^49))^2) :
    TurnFlat.square s l r * log q ≤ ((r-l)*δ)^2 := by
  have bp := s.b_pos
  have mp := s.m_pos
  have qp := log_pos (TurnRaw.q_gt s)
  let w := (s.m:ℝ)*(s.b:ℝ)^49
  have wp : 0 < w := by unfold w; positivity
  have v := square_estimate s bd (high.trans (late s upper))
  rw [scale_unit] at v
  refine (mul_le_mul_of_nonneg_right v qp.le).trans ?_
  calc
    _ = 2*K*log q*exp (r-log s.b) / w^2 := by unfold w; ring
    _ ≤ ((r-l)*δ*w)^2 / w^2 := div_le_div_of_nonneg_right allow (sq_nonneg _)
    _ = _ := by rw [mul_pow,mul_div_cancel_right₀ _ (pow_pos wp 2).ne']

/-- U is the factor by which the original error 6b/M is divided. -/
theorem all_windows (bd : Uniform T K) (high : T ≤ log s.b)
    (l r U : ℝ) (lr : l < r) (short : r-l ≤ 1) (sub : Set.Ioc l r ⊆ logs s.H)
    (up : 0 < U)
    (test : 2*K*log q*exp (r-log s.b)*(log (2/(r-l)))^2*U^2 ≤
      36*(r-l)*(s.b:ℝ)^100) :
    Success s l r (6*(s.b:ℝ)/((s.m:ℝ)*U)) := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have upper : r ≤ log s.b := (le_log_iff_exp_le bp).mpr
    (s.regH.subset (sub (Set.right_mem_Ioc.mpr lr))).2
  have hp := sub_pos.mpr lr
  apply success_of_square s lr sub (by positivity)
  apply budget s (bd.2 (r-l) hp short) high upper
  apply (mul_le_mul_iff_left₀ (pow_pos up 2)).mp
  refine le_trans (b := (r-l)*(2*K*log q*exp (r-log s.b)*(log (2/(r-l)))^2*U^2))
    (le_of_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_left test hp.le).trans (le_of_eq ?_)
  field_simp
  ring

/-- For fixed U and a minimum width a, one inequality can certify
simultaneously every interval of length from a to 1. -/
theorem simultaneous (bd : Uniform T K) (high : T ≤ log s.b)
    {a U : ℝ} (ap : 0 < a) (up : 0 < U)
    (test : 2*K*log q*(log (2/a))^2*U^2 ≤ 36*a*(s.b:ℝ)^100) :
    ∀ l r : ℝ, a ≤ r-l → r-l ≤ 1 → Set.Ioc l r ⊆ logs s.H →
      Success s l r (6*(s.b:ℝ)/((s.m:ℝ)*U)) := by
  intro l r lo hi sub
  have hp := ap.trans_le lo
  apply all_windows s bd high l r U (sub_pos.mp hp) hi sub up
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have upper : r ≤ log s.b := (le_log_iff_exp_le bp).mpr
    (s.regH.subset (sub (Set.right_mem_Ioc.mpr (sub_pos.mp hp)))).2
  have k := bd.1
  have qp := log_pos (TurnRaw.q_gt s)
  have z : 0 ≤ log (2/(r-l)) :=
    log_nonneg ((le_div_iff₀ hp).mpr (by linarith only [hi]))
  have w := log_le_log (by positivity : 0 < 2/(r-l))
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ap lo)
  have small : exp (r-log s.b) ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr upper)
  have wt : 2*K*log q*exp (r-log s.b) ≤ 2*K*log q :=
    mul_le_of_le_one_right (by positivity) small
  refine le_trans ?_ (test.trans (by gcongr))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul wt (pow_le_pow_left₀ z w 2) (sq_nonneg _) (by positivity)

/-- There is no base or exponent in the arithmetic input. -/
theorem all_bases
    (arith : ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ T K, UnitBound h T K)
    (q : ℕ) (P : ScaleParams) {η : ℝ} (hp : 0 < η) :
    ∀ᶠ s in Scale.large q P, ∃ i, First s i ∧
      Success s (log i.1) (log i.1+P.c) (η/((s.m:ℝ)*(s.b:ℝ)^49)) := by
  by_cases width : P.c ≤ 1
  · obtain ⟨T,K,bd⟩ := arith P.c P.c_pos width
    filter_upwards [eventually_first q P bd hp] with s hs
    obtain ⟨i,fi⟩ := first_exists s
    exact ⟨i,fi,hs i fi⟩
  · filter_upwards with s
    exact (width (width_le_one s)).elim

/-- Positive error on one interval. Its square is posSquare. -/
def positive (h t : ℝ) : ℝ :=
  max ((∑ p ∈ Sharp.betweenPrimes (exp t) (exp (t+h)), turn p) - h) 0

def UnitFirst (h T K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ t : ℝ, T ≤ t →
    IntervalIntegrable (positive h) volume t (t+1) ∧
    (∫ v in t..t+1, positive h v) ≤ K * exp (-t/2)

theorem square_to_first {B : ℝ} (bp : 0 < B) (bd : UnitBound h T (B^2)) :
    UnitFirst h T B := by
  refine ⟨bp.le,?_⟩
  intro t ht
  obtain ⟨intg,small⟩ := bd.2 t ht
  let I := Set.Ioc t (t+1)
  let a := B * exp (-t/2)
  have ap : 0 < a := by unfold a; positivity
  have le : t ≤ t+1 := by linarith
  rw [intervalIntegral.integral_of_le le] at small ⊢
  have f : IntegrableOn (posSquare h) I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp intg
  have v : volume I ≠ ⊤ := by simp [I]
  have sign (x : ℝ) : 0 ≤ positive h x := le_max_right _ _
  have g : IntegrableOn (positive h) I := by
    have eq : positive h = fun x => Real.sqrt (posSquare h x) := by
      funext x
      exact (Real.sqrt_sq (sign x)).symm
    have ae : AEStronglyMeasurable (positive h) (volume.restrict I) := by
      rw [eq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable f.aestronglyMeasurable
    refine Integrable.mono' (f.add (integrableOn_const (C := (1:ℝ)) v)) ae
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sign x)]
    change positive h x ≤ positive h x ^ 2 + 1
    linarith only [sq_nonneg (positive h x - 1/2)]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le le).mpr g,?_⟩
  have w := integral_mono (g.const_mul (2*a))
    (f.add (integrableOn_const (C := a^2) v)) (fun x => by
      change 2*a*positive h x ≤ positive h x ^ 2 + a^2
      linarith only [sq_nonneg (a-positive h x)])
  simp only [Pi.add_apply] at w
  rw [integral_const_mul,integral_add f (integrableOn_const v),
    setIntegral_const,smul_eq_mul,show volume.real I = 1 by
      rw [show I = Set.Ioc t (t+1) from rfl,Real.volume_real_Ioc_of_le le]; ring] at w
  have eq : a^2 = B^2*exp (-t) := by
    rw [show a = B * exp (-t/2) from rfl,mul_pow,sq (exp _),← exp_add]
    congr 2
    ring
  change (∫ v in I, positive h v) ≤ a
  change (∫ v in I, posSquare h v) ≤ _ at small
  apply (mul_le_mul_iff_right₀ ap).mp
  linarith only [w,small,eq]

theorem positive_blocks (bd : UnitFirst h T K) (n : ℕ) {t : ℝ} (ht : T ≤ t) :
    IntervalIntegrable (positive h) volume t (t+n) ∧
    (∫ v in t..t+n, positive h v) ≤ 3*K*exp (-t/2) := by
  induction n generalizing t with
  | zero =>
    have k := bd.1
    simp only [Nat.cast_zero,add_zero,intervalIntegral.integral_same]
    exact ⟨IntervalIntegrable.refl, by positivity⟩
  | succ n ih =>
    obtain ⟨a,ab⟩ := bd.2 t ht
    obtain ⟨d,db⟩ := ih (t := t+1) (by linarith only [ht])
    rw [show t+((n+1:ℕ):ℝ) = t+1+n by push_cast; ring]
    refine ⟨a.trans d,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals a d]
    have u : 3*exp (-(t+1)/2) ≤ 2*exp (-t/2) := by
      calc
        _ ≤ 2*exp (1/2) * exp (-(t+1)/2) := mul_le_mul_of_nonneg_right
          (by linarith only [Real.add_one_le_exp (1/2)]) (exp_pos _).le
        _ = _ := by rw [mul_assoc,← exp_add]; congr 2; ring
    linarith only [ab,db,mul_le_mul_of_nonneg_left u bd.1]

theorem positive_translated (bd : UnitFirst h T K) {a z : ℝ} (high : T ≤ a+z)
    {C : Set ℝ} (n : ℕ) (sub : C ⊆ Set.Icc a (a+n)) :
    (∫ v in C, positive h (v+z)) ≤ 3*K*exp (-(a+z)/2) := by
  obtain ⟨intg,small⟩ := positive_blocks bd n high
  rw [show a+z+(n:ℝ) = a+n+z by ring] at intg small
  have hi : IntervalIntegrable (fun v => positive h (v+z)) volume a (a+n) :=
    (IntervalIntegrable.comp_add_right_iff (f := positive h) (c := z)).mpr intg
  have le : a ≤ a+n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le le).mp hi
  have bound := setIntegral_mono_set hj
    (ae_of_all _ fun v => show 0 ≤ positive h (v+z) from le_max_right _ _) (ae_of_all _ sub)
  refine bound.trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_comp_add_right]
  exact small

theorem excess (l r : ℝ) (bd : UnitFirst (r-l) T K) (high : T ≤ start s r) :
    discrepancy s l r ≤ 3*K*exp (-(start s r)/2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*log s.b)
  have sub : logs s.core ⊆ Set.Icc (-log s.b) (-log s.b+n) := by
    intro v hv
    obtain ⟨lo,hi⟩ := core_subset s hv
    exact ⟨lo,by linarith only [hi,hn]⟩
  refine le_trans ?_ (positive_translated bd high n sub)
  have f := E_integrable s l r
  have eq : (fun v => positive (r-l) (v + (log s.X-r))) = fun v => max (E s l r v) 0 := by
    funext v
    simp only [positive,E,Peak.slice]
    rw [show v-(r-log s.X) = v+(log s.X-r) by ring,
      show v-(l-log s.X) = v+(log s.X-r)+(r-l) by ring]
  rw [eq]
  exact integral_mono f f.pos_part
    (fun v => le_max_left _ _)

theorem half_factor (r : ℝ) :
    exp (-(start s r)/2) = exp ((r-log s.b)/2) / ((s.m:ℝ)*(s.b:ℝ)^49) := by
  have bp := s.b_pos
  have mp := s.m_pos
  have pos : 0 < (s.m:ℝ)*(s.b:ℝ)^49 := by positivity
  rw [eq_div_iff pos.ne',← exp_log pos,← exp_add]
  congr 1
  rw [start,s.X_eq,log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  ring

/-- This version has no log q factor. It holds for an arbitrary positive U. -/
theorem adaptive (l r U : ℝ) (lr : l < r) (sub : Set.Ioc l r ⊆ logs s.H)
    (up : 0 < U) (bd : UnitFirst (r-l) T K) (high : T ≤ log s.b)
    (test : K * exp ((r-log s.b)/2) * U ≤ 2*(r-l)*(s.b:ℝ)^50) :
    Success s l r (6*(s.b:ℝ)/((s.m:ℝ)*U)) := by
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have mp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have upper : r ≤ log s.b := (le_log_iff_exp_le bp).mpr
    (s.regH.subset (sub (Set.right_mem_Ioc.mpr lr))).2
  have le := excess s l r bd (high.trans (late s upper))
  rw [half_factor] at le
  let δ := 6*(s.b:ℝ)/((s.m:ℝ)*U)
  have less : discrepancy s l r ≤ (r-l)*δ := by
    refine le.trans ?_
    unfold δ
    field_simp
    linarith only [test]
  have below : discrepancy s l r < (r-l)*(log q+δ-s.core.logLength) :=
    less.trans_lt (mul_lt_mul_of_pos_left (by linarith only [TurnFlat.core_lt s]) (sub_pos.mpr lr))
  refine ⟨?_,signed_dip s lr sub below⟩
  rw [signed_identity s lr.le sub] at below
  change _ < (r-l)*(log q+δ)
  linarith only [below]

/-- Uniform over the base, exponent, core, interval and allowance factor. -/
theorem adaptive_square {B : ℝ} (bp : 0 < B) (bd : Uniform T (B^2)) (high : T ≤ log s.b)
    (l r U : ℝ) (lr : l < r) (short : r-l ≤ 1) (sub : Set.Ioc l r ⊆ logs s.H)
    (up : 0 < U)
    (test : B * log (2/(r-l)) * exp ((r-log s.b)/2) * U ≤ 2*Real.sqrt (r-l)*(s.b:ℝ)^50) :
    Success s l r (6*(s.b:ℝ)/((s.m:ℝ)*U)) := by
  have hp := sub_pos.mpr lr
  have lp : 0 < log (2/(r-l)) :=
    log_pos ((lt_div_iff₀ hp).mpr (by linarith only [short]))
  have eq : (B*Real.sqrt (r-l)*log (2/(r-l)))^2 = B^2*(r-l)*(log (2/(r-l)))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
  have w := square_to_first (show 0 < B*Real.sqrt (r-l)*log (2/(r-l)) by positivity)
    (T := T) (h := r-l) (by rw [eq]; exact bd.2 _ hp short)
  apply adaptive s l r U lr sub up w high
  have t := mul_le_mul_of_nonneg_left test (Real.sqrt_nonneg (r-l))
  calc
    _ = Real.sqrt (r-l) * (B * log (2/(r-l)) * exp ((r-log s.b)/2) * U) := by ring
    _ ≤ _ := t.trans (le_of_eq (by
      rw [← mul_assoc, mul_left_comm (Real.sqrt (r-l)) (2:ℝ), ← sq, Real.sq_sqrt hp.le]))

/-- The upper mean test is preserved by joining successive intervals. -/
theorem join {l v r δ : ℝ} (lv : l < v) (vr : v < r) (sub : Set.Ioc l r ⊆ logs s.H)
    (a : Success s l v δ) (b : Success s v r δ) : Success s l r δ := by
  have hs : Set.Ioc l v ⊆ logs s.H :=
    fun _ h => sub ⟨h.1,h.2.trans vr.le⟩
  have ht : Set.Ioc v r ⊆ logs s.H :=
    fun _ h => sub ⟨lv.trans h.1,h.2⟩
  have eq := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le lv.le).mpr (area_eq s lv.le hs).1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le vr.le).mpr (area_eq s vr.le ht).1)
  rw [intervalIntegral.integral_of_le lv.le,intervalIntegral.integral_of_le vr.le,
    intervalIntegral.integral_of_le (lv.trans vr).le] at eq
  refine ⟨?_,?_⟩
  · rw [← eq]
    linarith only [a.1,b.1]
  obtain ⟨y,hy,small⟩ := a.2
  exact ⟨y,⟨hy.1,hy.2.trans vr⟩,small⟩

theorem extend {a δ : ℝ} (ap : 0 < a) (ah : a ≤ 1/2)
    (short : ∀ l r : ℝ, a ≤ r-l → r-l ≤ 1 → Set.Ioc l r ⊆ logs s.H → Success s l r δ)
    (l r : ℝ) (lo : a ≤ r-l) (sub : Set.Ioc l r ⊆ logs s.H) : Success s l r δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(r-l))
  induction n generalizing l with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    by_cases h : r-l ≤ 1
    · exact short l r lo h sub
    push_cast at hn
    have lv : l < l+1/2 := by linarith
    have vr : l+1/2 < r := by linarith
    apply join s lv vr sub
    · exact short _ _ (by linarith) (by linarith) (fun _ hu => sub ⟨hu.1,hu.2.trans vr.le⟩)
    · apply ih <;> first | linarith | exact fun _ hu => sub ⟨lv.trans hu.1,hu.2⟩

/-- A single comparison at the minimum width works on all longer windows.
There is no upper restriction on their lengths, and the coefficient is
independent of q and J. -/
theorem every_window {B : ℝ} (bp : 0 < B) (bd : Uniform T (B^2)) (high : T ≤ log s.b)
    {a U : ℝ} (ap : 0 < a) (ah : a ≤ 1/2) (up : 0 < U)
    (test : B * log (2/a) * U ≤ 2*Real.sqrt a*(s.b:ℝ)^50) :
    ∀ l r : ℝ, a ≤ r-l → Set.Ioc l r ⊆ logs s.H →
      Success s l r (6*(s.b:ℝ)/((s.m:ℝ)*U)) := by
  apply extend s ap ah
  intro l r lo hi sub
  have hp := ap.trans_le lo
  apply adaptive_square s bp bd high l r U (sub_pos.mp hp) hi sub up
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have upper : r ≤ log s.b := (le_log_iff_exp_le b).mpr
    (s.regH.subset (sub (Set.right_mem_Ioc.mpr (sub_pos.mp hp)))).2
  have lp : 0 < log (2/(r-l)) :=
    log_pos ((lt_div_iff₀ hp).mpr (by linarith only [hi]))
  have w := log_le_log (by positivity : 0 < 2/(r-l))
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ap lo)
  have small : exp ((r-log s.b)/2) ≤ 1 :=
    exp_le_one_iff.mpr (by linarith only [upper])
  refine le_trans ?_ (test.trans (by gcongr))
  apply mul_le_mul_of_nonneg_right _ up.le
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ B*log (2/(r-l))) small).trans
    (mul_le_mul_of_nonneg_left w bp.le)

open FieldTarget AggregateReceiver
local notation "K₀" => Discriminant23GaloisField

/-- Transfer to the original sextic comparison with its original quantifiers. -/
theorem aggregate_of_unit
    (arith : ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ T K, UnitBound h T K) :
    AggregateNoExcess K₀ := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  refine ⟨2,by decide,fun P => ?_⟩
  filter_upwards [all_bases arith 2 P (η := 6) (by norm_num)] with s h
  obtain ⟨i,fi,_,y,hy,low⟩ := h
  have mem : exp y ∈ s.H.carrier := inside s fi.1 ⟨hy.1,hy.2.le⟩
  have bp : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have mp : (0:ℝ) < s.m := by exact_mod_cast s.m_pos
  have rel : (6:ℝ) / ((s.m:ℝ)*(s.b:ℝ)^49) ≤ 6*((s.b:ℝ)/s.m) := by
    calc
      _ ≤ 6/(s.m:ℝ) := div_le_div_of_nonneg_left (by norm_num) mp
        (le_mul_of_one_le_right mp.le (one_le_pow₀ bp))
      _ = 6*(1/(s.m:ℝ)) := by ring
      _ ≤ _ := by gcongr
  rw [Paper.turn_band _ _ mem] at low
  intro bad
  have contra := bad _ mem
  rw [show Xval s.b s.m = s.X from rfl] at contra
  norm_num at contra low
  linarith only [low,contra,rel]

end PrimeOrb.TurnSlack
end

#print axioms PrimeOrb.TurnSlack.blocks
#print axioms PrimeOrb.TurnSlack.translated
#print axioms PrimeOrb.TurnSlack.translated_square
#print axioms PrimeOrb.TurnSlack.square_estimate
#print axioms PrimeOrb.TurnSlack.start_ge
#print axioms PrimeOrb.TurnSlack.factor
#print axioms PrimeOrb.TurnSlack.success_of_square
#print axioms PrimeOrb.TurnSlack.first_test
#print axioms PrimeOrb.TurnSlack.fixed_width
#print axioms PrimeOrb.TurnSlack.eventually_first
#print axioms PrimeOrb.TurnSlack.all_bases

#print axioms PrimeOrb.TurnSlack.width_le_one
#print axioms PrimeOrb.TurnSlack.scale_unit
#print axioms PrimeOrb.TurnSlack.late
#print axioms PrimeOrb.TurnSlack.budget
#print axioms PrimeOrb.TurnSlack.all_windows
#print axioms PrimeOrb.TurnSlack.simultaneous
#print axioms PrimeOrb.TurnSlack.square_to_first
#print axioms PrimeOrb.TurnSlack.positive_blocks
#print axioms PrimeOrb.TurnSlack.positive_translated
#print axioms PrimeOrb.TurnSlack.excess
#print axioms PrimeOrb.TurnSlack.half_factor
#print axioms PrimeOrb.TurnSlack.adaptive
#print axioms PrimeOrb.TurnSlack.adaptive_square
#print axioms PrimeOrb.TurnSlack.join
#print axioms PrimeOrb.TurnSlack.extend
#print axioms PrimeOrb.TurnSlack.every_window
#print axioms PrimeOrb.TurnSlack.aggregate_of_unit
