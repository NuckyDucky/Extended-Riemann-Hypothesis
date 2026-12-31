import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing
open MeasureTheory Set Filter Topology
noncomputable section
namespace OrbFlow30
abbrev Q := Quaternion ℝ

def iter (q : ℝ → Q) : ℕ → ℝ → Q
  | 0, _ => 1
  | n+1, u => ∫ v in (0:ℝ)..u, iter q n v * q v

def term (q : ℝ → Q) (n : ℕ) (u t : ℝ) := (t^2)^n • iter q n u
def U (q : ℝ → Q) (u t : ℝ) := ∑' n, term q n u t
def rhs (q : ℝ → Q) (u t : ℝ) := U q u t * (t^2 • q u)

theorem coeffs (q : ℝ → Q) (u : ℝ) :
    iter q 1 u = (∫ v in (0:ℝ)..u, q v) ∧
    iter q 2 u = (∫ v in (0:ℝ)..u, (∫ w in (0:ℝ)..v, q w) * q v) := by
  simp [iter]

theorem continuous_iter {q : ℝ → Q} (hq : Continuous q) (n : ℕ) : Continuous (iter q n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h := ih.mul hq
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (intervalIntegral.integral_hasDerivAt_right
      (h.intervalIntegrable 0 u) (h.stronglyMeasurableAtFilter _ _) h.continuousAt).continuousAt

variable {q : ℝ → Q} {T M R : ℝ}

theorem majorant (hm : 0 ≤ M) (h : ∀ v ∈ Icc 0 T, ‖q v‖ ≤ M) (n : ℕ)
    {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖iter q n u‖ ≤ (M*u)^n / (n.factorial : ℝ) := by
  induction n generalizing u with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter]
    calc
      _ ≤ ∫ v in (0:ℝ)..u, (M^(n+1)/(n.factorial:ℝ))*v^n := by
        apply intervalIntegral.norm_integral_le_of_norm_le hu.1 _ (by
          exact (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 u)
        filter_upwards with v hv
        have hv' : v ∈ Icc 0 T := ⟨hv.1.le,hv.2.trans hu.2⟩
        apply (norm_mul_le _ _).trans
        refine (mul_le_mul (ih hv') (h v hv') (norm_nonneg _) (by have := hv'.1; positivity)).trans ?_
        rw [mul_pow, pow_succ]
        exact le_of_eq (by ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, zero_pow (by omega), sub_zero, mul_pow]
        field_simp

theorem uniform_term (hm : 0 ≤ M) (h : ∀ v ∈ Icc 0 T, ‖q v‖ ≤ M)
    (n : ℕ) {u t : ℝ} (hu : u ∈ Icc 0 T) (ht : |t| ≤ R) :
    ‖term q n u t‖ ≤ (R^2*(M*T))^n / (n.factorial:ℝ) := by
  unfold term
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (majorant hm h n hu) (by positivity : 0 ≤ (t^2)^n)).trans
  rw [← mul_div_assoc, ← mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := hu.1
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2)
    (mul_le_mul_of_nonneg_left hu.2 hm) (by positivity) (sq_nonneg _)

set_option maxHeartbeats 450000

theorem jointly (hq : Continuous q) (hm : 0 ≤ M) (h : ∀ v ∈ Icc 0 T, ‖q v‖ ≤ M)
    (R : ℝ) : ContinuousOn (fun z : ℝ × ℝ => U q z.1 z.2) (Icc 0 T ×ˢ Icc (-R) R) := by
  have hc (n : ℕ) : Continuous (fun z : ℝ × ℝ => term q n z.1 z.2) := by
    unfold term
    exact (((continuous_snd.pow 2).pow n).smul ((continuous_iter hq n).comp continuous_fst))
  unfold U
  exact continuousOn_tsum (f := fun n (z : ℝ × ℝ) => term q n z.1 z.2)
    (fun n => (hc n).continuousOn) (Real.summable_pow_div_factorial (R^2*(M*T)))
    (fun n z hz => uniform_term hm h n hz.1 (abs_le.mpr hz.2))

theorem volterra (hq : Continuous q) (hm : 0 ≤ M) (h : ∀ v ∈ Icc 0 T, ‖q v‖ ≤ M)
    {u : ℝ} (hu : u ∈ Icc 0 T) (t : ℝ) :
    U q u t = 1 + ∫ v in (0:ℝ)..u, rhs q v t := by
  let B := fun n : ℕ => (|t|^2*(M*T))^n / (n.factorial:ℝ)
  have hb : Summable B := Real.summable_pow_div_factorial _
  have summ (v : ℝ) (hv : v ∈ Icc 0 T) : Summable (fun n => term q n v t) :=
    Summable.of_norm_bounded hb (fun n => uniform_term hm h n hv le_rfl)
  let F := fun n v => term q n v t * (t^2 • q v)
  have lim : HasSum (fun n => ∫ v in Ioc 0 u, F n v) (∫ v in Ioc 0 u, rhs q v t) := by
    apply hasSum_integral_of_dominated_convergence (F := F)
      (fun n _ => B n * (t^2*M))
    · intro n
      have hf : Continuous (F n) := by
        unfold F term
        have hv := continuous_iter hq n
        fun_prop
      exact hf.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le,hv.2.trans hu.2⟩
      unfold F
      apply (norm_mul_le (term q n v t) (t^2 • q v)).trans
      apply mul_le_mul (uniform_term hm h n hv' (le_refl |t|)) _ (norm_nonneg _)
        (le_trans (norm_nonneg _) (uniform_term hm h n hv' (le_refl |t|)))
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h _ hv') (sq_nonneg _)
    · exact Eventually.of_forall (fun _ => hb.mul_right _)
    · exact integrable_const (∑' n, B n * (t^2*M))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact (summ v ⟨hv.1.le,hv.2.trans hu.2⟩).hasSum.mul_right _
  rw [intervalIntegral.integral_of_le hu.1, ← lim.tsum_eq, U, (summ u hu).tsum_eq_zero_add]
  congr 1
  · simp [term,iter]
  apply tsum_congr
  intro n
  rw [← intervalIntegral.integral_of_le hu.1]
  unfold term
  rw [iter, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp [F,term]
  rw [pow_succ,smul_mul_assoc,mul_smul_comm,smul_smul]


theorem rhs_cont (hq : Continuous q) (hm : 0 ≤ M) (h : ∀ v ∈ Icc 0 T, ‖q v‖ ≤ M)
    (t : ℝ) : ContinuousOn (fun v => rhs q v t) (Icc 0 T) := by
  have mp : MapsTo (fun v : ℝ => (v,t)) (Icc (0:ℝ) T) (Icc 0 T ×ˢ Icc (-|t|) |t|) :=
    fun _ hv => ⟨hv, abs_le.mp (le_refl |t|)⟩
  have hp : Continuous (fun v : ℝ => (v,t)) := by fun_prop
  have hc := (jointly hq hm h |t|).comp hp.continuousOn mp
  simp only [Function.comp_def] at hc
  have hu : Continuous (fun v => t^2 • q v) := by fun_prop
  exact hc.mul hu.continuousOn

theorem evolution (hq : Continuous q) (hm : 0 ≤ M) (h : ∀ v ∈ Icc 0 T, ‖q v‖ ≤ M)
    (t : ℝ) (ht : 0 ≤ T) :
    U q 0 t = 1 ∧ ∀ u ∈ Icc 0 T,
    HasDerivWithinAt (fun v => U q v t) (rhs q u t) (Icc 0 T) u := by
  refine ⟨by rw [volterra hq hm h ⟨le_rfl,ht⟩]; simp, ?_⟩
  intro u hu
  have := Fact.mk hu
  have hc := rhs_cont hq hm h t
  have hd : HasDerivWithinAt (fun x => ∫ v in (0:ℝ)..x, rhs q v t) (rhs q u t) (Icc 0 T) u := by
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · exact (hc.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
    · exact hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
    · exact hc u hu
  exact (hd.const_add 1).congr (fun v hv => volterra hq hm h hv t) (volterra hq hm h hu t)

#print axioms evolution
#print axioms coeffs
#print axioms majorant
#print axioms uniform_term
#print axioms jointly
#print axioms volterra

-- Each pair stores (width, tag), in chronological order.
inductive Tagged (δ : ℝ) : List (ℝ × ℝ) → ℝ → Prop
  | nil : Tagged δ [] 0
  | last {l a b z} : Tagged δ l a → a ≤ z → z ≤ b → b-a ≤ δ →
      Tagged δ (l ++ [(b-a,z)]) b

def march (B : ℝ → ℝ → ℝ → Q) (l : List (ℝ × ℝ)) (t : ℝ) :=
  (l.map (fun x => 1 + x.1 • B x.2 t x.1)).prod

theorem initial_le {l b δ} (h : Tagged δ l b) : 0 ≤ b := by
  induction h with
  | nil => exact le_rfl
  | last _ h1 h2 _ ih => exact ih.trans (h1.trans h2)

variable {B : ℝ → ℝ → ℝ → Q} {A : ℝ → ℝ → Q}

theorem accumulate {C ε δ t : ℝ} (hc : 0 ≤ C) (he : 0 ≤ ε)
    (h0 : A 0 t = 1)
    (hg : ∀ a b z, 0 ≤ a → a ≤ z → z ≤ b → b ≤ T → b-a ≤ δ →
      ‖1 + (b-a) • B z t (b-a)‖ ≤ Real.exp (C*(b-a)))
    (hl : ∀ a b z, 0 ≤ a → a ≤ z → z ≤ b → b ≤ T → b-a ≤ δ →
      ‖A a t * (1 + (b-a) • B z t (b-a)) - A b t‖ ≤ ε*(b-a))
    {l b} (h : Tagged δ l b) (hT : b ≤ T) :
    ‖march B l t - A b t‖ ≤ ε*b*Real.exp (C*b) := by
  induction h with
  | nil => simp [march,h0]
  | @last l a b z h haz hzb hd ih =>
    have ha := initial_le h
    have hab := haz.trans hzb
    have hb := ha.trans hab
    have ht := hab.trans hT
    let p := 1 + (b-a) • B z t (b-a)
    rw [show march B (l ++ [(b-a,z)]) t = march B l t * p by simp [march,p],
      show march B l t * p - A b t =
        (march B l t - A a t) * p + (A a t * p - A b t) by rw [sub_mul]; abel]
    apply (norm_add_le _ _).trans
    refine (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul (ih ht) (hg a b z ha haz hzb hT hd) (norm_nonneg _) (by positivity)))
      (hl a b z ha haz hzb hT hd)).trans ?_
    rw [mul_assoc (ε*a), ← Real.exp_add, show C*a+C*(b-a) = C*b by ring]
    have h1 := Real.one_le_exp_iff.mpr (mul_nonneg hc hb)
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg he (sub_nonneg.mpr hab))]

def box (T R : ℝ) := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T ×ˢ Icc (-R) R ×ˢ Icc (0:ℝ) 1
def approx (A : ℝ → ℝ → Q) (B : ℝ → ℝ → ℝ → Q) (x : ℝ × ℝ × ℝ × ℝ) :=
  A x.1 x.2.2.1 * B x.2.1 x.2.2.1 x.2.2.2

theorem local_defect (hq : Continuous q) (hm : 0 ≤ M) (h : ∀ v ∈ Icc 0 T, ‖q v‖ ≤ M)
    (hB : Continuous (fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2))
    (hB0 : ∀ v t, B v t 0 = t^2 • q v)
    (R ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ t, |t| ≤ R → ∀ a b z, 0 ≤ a → a ≤ z → z ≤ b → b ≤ T → b-a ≤ δ →
      ‖U q a t * (1 + (b-a) • B z t (b-a)) - U q b t‖ ≤ ε*(b-a) := by
  have hc : ContinuousOn (approx (U q) B) (box T R) := by
    have hp : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => (x.1,x.2.2.1)) := by fun_prop
    have mp : MapsTo (fun x : ℝ × ℝ × ℝ × ℝ => (x.1,x.2.2.1)) (box T R) (Icc 0 T ×ˢ Icc (-R) R) :=
      fun x hx => ⟨hx.1,hx.2.2.1⟩
    have hl := (jointly hq hm h R).comp hp.continuousOn mp
    have hr : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => B x.2.1 x.2.2.1 x.2.2.2) :=
      hB.comp continuous_snd
    simp only [Function.comp_def] at hl
    exact hl.mul hr.continuousOn
  have hk : IsCompact (box T R) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) ε he
  refine ⟨min 1 (d/2),by positivity,min_le_left _ _,?_⟩
  intro t ht a b z ha haz hzb hb hmesh
  have hab := haz.trans hzb
  have h1 : b-a ≤ 1 := hmesh.trans (min_le_left _ _)
  have h2 : b-a < d := (hmesh.trans (min_le_right _ _)).trans_lt (by linarith)
  have ht' := abs_le.mp ht
  have hA : a ∈ Icc 0 T := ⟨ha,hab.trans hb⟩
  have hZ : z ∈ Icc 0 T := ⟨ha.trans haz,hzb.trans hb⟩
  have hC := rhs_cont hq hm h t
  have hf : IntervalIntegrable (fun v => rhs q v t) volume a b :=
    (hC.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hF : IntervalIntegrable (fun v => rhs q v t) volume 0 a :=
    (hC.mono (Icc_subset_Icc le_rfl hA.2)).intervalIntegrable_of_Icc ha
  have hun : U q b t = U q a t + ∫ v in a..b, rhs q v t := by
    rw [volterra hq hm h ⟨ha.trans hab,hb⟩,volterra hq hm h hA,
      add_assoc,intervalIntegral.integral_add_adjacent_intervals hF hf]
  rw [hun,mul_add,mul_one,add_sub_add_left_eq_sub,mul_smul_comm,
    ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub intervalIntegrable_const hf]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) _).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  intro v hv
  rw [uIoc_of_le hab] at hv
  have hV : v ∈ Icc 0 T := ⟨ha.trans hv.1.le,hv.2.trans hb⟩
  have hdist : dist (a,z,t,b-a) (v,v,t,(0:ℝ)) < d := by
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor
    · constructor <;> linarith [hv.1,hv.2]
    constructor
    · constructor <;> linarith [hv.1,hv.2]
    constructor <;> constructor <;> linarith
  have hvd := hd' (a,z,t,b-a) ⟨hA,hZ,ht',sub_nonneg.mpr hab,h1⟩ (v,v,t,0)
    ⟨hV,hV,ht',le_rfl,zero_le_one⟩ hdist
  simpa [dist_eq_norm,approx,hB0,rhs] using hvd.le

theorem uniform (hq : Continuous q) (ht : 0 ≤ T)
    (hB : Continuous (fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2))
    (hB0 : ∀ v t, B v t 0 = t^2 • q v)
    (R ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ l, Tagged δ l T → ∀ t, |t| ≤ R →
      ‖march B l t - U q T t‖ < ε := by
  obtain ⟨M,hqM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) hq.continuousOn
  have hm := (norm_nonneg _).trans (hqM 0 ⟨le_rfl,ht⟩)
  have hk : IsCompact (Icc 0 T ×ˢ Icc (-R) R ×ˢ Icc (0:ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hB.continuousOn
  let K := |C|
  let e := ε / (T*Real.exp (K*T)+1)
  have ek : 0 < e := by unfold e; positivity
  obtain ⟨δ,hd,h1,hdef⟩ := local_defect hq hm hqM hB hB0 R e ek
  refine ⟨δ,hd,?_⟩
  intro l hl t ht'
  have hg (a b z : ℝ) (ha : 0 ≤ a) (haz : a ≤ z) (hzb : z ≤ b) (hb : b ≤ T)
      (hδ : b-a ≤ δ) :
      ‖1 + (b-a) • B z t (b-a)‖ ≤ Real.exp (K*(b-a)) := by
    have hab := sub_nonneg.mpr (haz.trans hzb)
    have hnorm : ‖B z t (b-a)‖ ≤ K :=
      (hC (z,t,b-a) ⟨⟨ha.trans haz,hzb.trans hb⟩,abs_le.mp ht',hab,hδ.trans h1⟩).trans (le_abs_self _)
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg hab]
    linarith only [mul_le_mul_of_nonneg_left hnorm hab, Real.add_one_le_exp (K*(b-a))]
  apply (accumulate (abs_nonneg C) ek.le (evolution hq hm hqM t ht).1 hg
    (hdef t ht') hl le_rfl).trans_lt
  have hid : e*(T*Real.exp (K*T)+1) = ε := div_mul_cancel₀ _ (by positivity)
  change e*T*Real.exp (K*T) < ε
  linarith only [ek,hid]

#print axioms accumulate
#print axioms local_defect
#print axioms uniform

def D (a c : Q) := a*c-a*a-c*a-c*c
def E (a c : Q) := -(a*c*a)-(a*c-a*a-c*a)*c
def F (a c : Q) := a*c*a*c
def turn (a c : Q) (w : ℝ) : Q :=
  (1+w • a)*(1+w • c)*(1-w • a)*(1-w • c)
def Brect (a c : Q) (t h : ℝ) :=
  t^2 • D a c + (t^3*√h) • E a c + (t^4*h) • F a c

theorem expand (a c : Q) (w : ℝ) :
    turn a c w = 1 + ((w*w) • D a c + ((w*w)*w) • E a c + (((w*w)*w)*w) • F a c) := by
  simp only [turn,D,E,F,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,smul_neg,smul_add,← mul_assoc]
  abel

theorem normalized (a c : Q) (t h : ℝ) (hh : 0 ≤ h) :
    turn a c (t*√h) = 1 + h • Brect a c t h := by
  rw [expand,Brect,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
  have hw := Real.sq_sqrt hh
  have h2 : t*√h*(t*√h) = h*t^2 := by
    calc
      _ = (√h)^2*t^2 := by ring
      _ = _ := by rw [hw]
  have h3 : h*t^2*(t*√h) = h*(t^3*√h) := by ring
  have h4 : h*(t^3*√h)*(t*√h) = h*(t^4*h) := by
    calc
      _ = h*(t^4*(√h)^2) := by ring
      _ = _ := by rw [hw]
  rw [h2,h3,h4]

def axis (x : ℝ) : Q := x • (⟨0,1,0,0⟩ : Q)
def side (y : ℝ) : Q :=
  y • (⟨0,0,√3/2,0⟩ : Q) + |y| • (⟨0,0,0,1/2⟩ : Q)
def ink (x y : ℝ) := D (axis x) (side y)
theorem ink_eq (x y : ℝ) :
    ink x y = (⟨x^2+y^2,0,-(x*|y|),√3*x*y⟩ : Q) := by
  have hh : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  ext <;> simp [ink,D,axis,side] <;> ring_nf <;> simp [hh,sq_abs] <;> ring

theorem scaled (x y t h : ℝ) :
    turn (axis (√h*x)) (side (√h*y)) t = turn (axis x) (side y) (t*√h) := by
  have hx : axis (√h*x) = √h • axis x := by unfold axis; rw [smul_smul]
  have hy : side (√h*y) = √h • side y := by
    unfold side
    rw [smul_add,smul_smul,smul_smul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [turn,turn,hx,hy,smul_smul,smul_smul]

def product (x y : ℝ → ℝ) (l : List (ℝ × ℝ)) (t : ℝ) :=
  (l.map (fun p => turn (axis (√p.1*x p.2)) (side (√p.1*y p.2)) t)).prod

theorem ordered (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) (ht : 0 ≤ T)
    (R ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ l, Tagged δ l T → ∀ t, |t| ≤ R →
      ‖product x y l t - U (fun v => ink (x v) (y v)) T t‖ < ε := by
  let q := fun v => ink (x v) (y v)
  let B := fun z t h => Brect (axis (x z)) (side (y z)) t h
  have hq : Continuous q := by unfold q ink D axis side; fun_prop
  have hB : Continuous (fun z : ℝ × ℝ × ℝ => B z.1 z.2.1 z.2.2) := by
    unfold B Brect D E F axis side
    fun_prop
  have hz (v t : ℝ) : B v t 0 = t^2 • q v := by simp [B,Brect,q,ink]
  obtain ⟨δ,hd,hm⟩ := uniform hq ht hB hz R ε he
  refine ⟨δ,hd,?_⟩
  intro l hl t htr
  have pos : ∀ p ∈ l, 0 ≤ p.1 := by
    clear hm ht
    induction hl with
    | nil => simp
    | last h ha hb _ ih =>
      simp only [List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨ih,sub_nonneg.mpr (ha.trans hb)⟩
  have eq : product x y l t = march B l t := by
    unfold product march
    congr 1
    apply List.map_congr_left
    intro p hp
    dsimp [B]
    rw [scaled,normalized _ _ _ _ (pos p hp)]
  rw [eq]
  exact hm l hl t htr

#print axioms ink_eq
#print axioms normalized
#print axioms ordered

theorem tags {l b δ} (h : Tagged δ l b) : ∀ p ∈ l, p.2 ∈ Icc 0 b := by
  induction h with
  | nil => simp
  | last h ha hb _ ih =>
    simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨fun p hp => ⟨(ih p hp).1,(ih p hp).2.trans (ha.trans hb)⟩,
      ⟨(initial_le h).trans ha,hb⟩⟩

theorem same_series {q r : ℝ → Q} (h : EqOn q r (Icc 0 T)) (t : ℝ) :
    EqOn (fun u => U q u t) (fun u => U r u t) (Icc 0 T) := by
  have eq (n : ℕ) : EqOn (iter q n) (iter r n) (Icc 0 T) := by
    induction n with
    | zero => intro u _; rfl
    | succ n ih =>
      intro u hu
      rw [iter,iter]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      have hv' : v ∈ Icc 0 T := ⟨hv.1,hv.2.trans hu.2⟩
      exact congrArg₂ (· * ·) (ih hv') (h hv')
  intro u hu
  apply tsum_congr
  intro n
  unfold term
  rw [eq n hu]

theorem closed_interval (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T))
    (hy : ContinuousOn y (Icc 0 T)) (ht : 0 ≤ T) :
    let q := fun v => ink (x v) (y v)
    (∀ t, U q 0 t = 1 ∧ ∀ u ∈ Icc 0 T, HasDerivWithinAt
      (fun v => U q v t) (U q u t * (t^2 • q u)) (Icc 0 T) u) ∧
    (∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ l, Tagged δ l T → ∀ t, |t| ≤ R →
      ‖product x y l t - U q T t‖ < ε) := by
  intro q
  let c := fun v => max 0 (min v T)
  have hc : Continuous c := by unfold c; fun_prop
  have mem (v : ℝ) : c v ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have same (v : ℝ) (hv : v ∈ Icc 0 T) : c v = v := by
    simp [c,min_eq_left hv.2,max_eq_right hv.1]
  have hX : Continuous (x ∘ c) := hx.comp_continuous hc mem
  have hY : Continuous (y ∘ c) := hy.comp_continuous hc mem
  let r := fun v => ink ((x ∘ c) v) ((y ∘ c) v)
  have inkCont (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun v => ink (f v) (g v)) := by unfold ink D axis side; fun_prop
  have hr : Continuous r := inkCont _ _ hX hY
  have eq : EqOn q r (Icc 0 T) := by
    intro v hv
    simp [q,r,same v hv]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hr.continuousOn
  have hm := (norm_nonneg _).trans (hM 0 ⟨le_rfl,ht⟩)
  constructor
  · intro t
    obtain ⟨h0,hd⟩ := evolution hr hm hM t ht
    have he := same_series eq t
    refine ⟨(he (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht⟩)).trans h0,?_⟩
    intro u hu
    have eu : U q u t = U r u t := he hu
    rw [eu,eq hu]
    exact (hd u hu).congr (fun _ hv => he hv) eu
  · intro R ε he
    obtain ⟨δ,hd,hp⟩ := ordered _ _ hX hY ht R ε he
    refine ⟨δ,hd,?_⟩
    intro l hl t htr
    have ep : product x y l t = product (x ∘ c) (y ∘ c) l t := by
      unfold product
      congr 1
      apply List.map_congr_left
      intro p h
      simp only [Function.comp_apply,same p.2 (tags hl p h)]
    have eu : U q T t = U r T t := same_series eq t (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)
    rw [ep,eu]
    exact hp l hl t htr

#print axioms closed_interval

end OrbFlow30
