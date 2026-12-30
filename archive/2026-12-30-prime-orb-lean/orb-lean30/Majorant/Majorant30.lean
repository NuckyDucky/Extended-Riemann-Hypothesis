import TurnFront
/- §34.1, adapted from PhaseAdmit29, PhaseSigned29, PhaseOrdinary29, PhaseSeries29 and PhaseAbel29. -/
noncomputable section
namespace PrimeOrb.Continuous.Majorant
open Filter Real MeasureTheory FieldTarget AggregateReceiver
open OrbArithmetic OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Peak
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnFront
open scoped Classical Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {P : ScaleParams} {q : ℕ}
section
variable (t : Scale q P)
def L := ⌊t.X * Real.exp (-P.c) / (t.b : ℝ)^2⌋₊
def V := ⌊t.X * (t.b : ℝ)^2⌋₊
def base := t.m^2 * t.b^97

theorem V_eq : V t = t.m^2 * t.b^102 := by
  have h : t.X * (t.b : ℝ)^2 = ((t.m^2 * t.b^102 : ℕ) : ℝ) := by
    rw [t.X_eq]
    push_cast
    ring
  rw [V, h, Nat.floor_natCast]

lemma base_le (hc : Real.exp P.c ≤ (t.b : ℝ)) : base t ≤ L t := by
  have hb : (0 : ℝ) < t.b := by exact_mod_cast t.b_pos
  have hm : (0 : ℝ) < t.m := by exact_mod_cast t.m_pos
  apply Nat.le_floor
  unfold base
  rw [t.X_eq, Real.exp_neg]
  push_cast
  field_simp
  exact hc
lemma V_pos : 0 < V t := by
  have := t.m_pos
  have := t.b_pos
  rw [V_eq]
  positivity

lemma V_power : V t = t.b ^ (P.J * 2 + 102) := by
  rw [V_eq, t.m_eq, pow_add, pow_mul]

end
def represented (p : Nat.Primes) : Prop :=
  23 < p.val ∧ ∃ a d : ℤ, 2*a^2 + a*d + 3*d^2 = p.val

def wt (p : Nat.Primes) : ℝ :=
  if represented p then Real.log p.val / (p.val - 1 : ℝ) / 2 else 0

lemma wt_nonneg (p : Nat.Primes) : 0 ≤ wt p := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have := Real.log_pos hp
  have := sub_pos.mpr hp
  unfold wt
  split <;> positivity
def ordinary (p : Nat.Primes) : ℝ :=
  if represented p then Real.log p.val / p.val / 2 else 0

def Closed (d : ℕ → ℝ) (t : Scale 2 P) (E : ℝ) : Prop :=
  (∀ n, L t ≤ n → n ≤ V t → 0 ≤ d n) ∧
  (∀ p : Nat.Primes, L t ≤ p.val → p.val ≤ V t →
    ordinary p ≤ d p.val / (6*p.val)) ∧
  ∀ a b : ℕ, L t ≤ a → a ≤ b → b ≤ V t →
    (∑ n ∈ Finset.Icc a b, d n / (6*n)) ≤ (Real.log b - Real.log a)/6 + E

def error (t : Scale 2 P) (C : ℝ) :=
  C*(1+Real.log (V t))^3 / Real.sqrt (L t)

theorem pay (P : ScaleParams) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t in Scale.large 2 P, error t C ≤ P.c*((t.b:ℝ)/t.m)/512 := by
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop (P.J * 2 + 103)),
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Real.exp P.c)),
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (512*C/P.c))] with t h hc he'
  have hm : (0 : ℝ) < t.m := by exact_mod_cast t.m_pos
  have hb : (0 : ℝ) < t.b := by exact_mod_cast t.b_pos
  have h1 : (1 : ℝ) ≤ t.b := by exact_mod_cast t.b_pos
  have he : ((P.J * 2 + 102 : ℕ) : ℝ) ≤ t.b := by
    exact_mod_cast (show P.J * 2 + 102 ≤ t.b by omega)
  have hl : 1 + Real.log (V t) ≤ (t.b : ℝ)^2 := by
    rw [V_power, Nat.cast_pow, Real.log_pow]
    have ho := mul_le_mul_of_nonneg_right he (Real.log_nonneg h1)
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) hb.le]

  have hv := Real.log_nonneg (show (1:ℝ) ≤ V t by exact_mod_cast V_pos t)
  have hs : (t.m:ℝ)*((t.b:ℝ)^2)^3 ≤ Real.sqrt (L t) := by
    apply Real.le_sqrt_of_sq_le
    have hL : (t.m:ℝ)^2 * (t.b:ℝ)^97 ≤ L t := by
      exact_mod_cast (show t.m^2*t.b^97 ≤ L t from base_le t hc)
    rw [mul_pow,← pow_mul,← pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) (by positivity)).trans hL
  calc
    _ ≤ C*((t.b:ℝ)^2)^3 / ((t.m:ℝ)*((t.b:ℝ)^2)^3) := by
      unfold error
      gcongr
    _ ≤ _ := by
      have hcost := (div_le_iff₀ P.c_pos).mp he'
      rw [show C*((t.b:ℝ)^2)^3 / ((t.m:ℝ)*((t.b:ℝ)^2)^3) = C / t.m by field_simp]
      field_simp
      linarith

def SeriesBound : Prop :=
  ∃ d : ℕ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : ScaleParams, ∀ᶠ t in Scale.large 2 P, Closed d t (error t C)

theorem big (P : ScaleParams) :
    ∀ᶠ t in Scale.large 2 P, 3 ≤ L t ∧ t.m+1 ≤ L t := by
  filter_upwards [Scale.tendsto_b_real.eventually (eventually_ge_atTop (exp P.c))] with t h
  have le := base_le t h
  have b : t.m^2 ≤ base t := Nat.le_mul_of_pos_right _ (pow_pos t.b_pos _)
  have hi := b.trans le
  have hm : 2 ≤ t.m := t.m_ge
  constructor <;> nlinarith
/-- D n is the summatory discrepancy, including n. -/
def D (d : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.Icc 1 n, d i) - n

lemma D_step (d : ℕ → ℝ) (n : ℕ) :
    d (n+1) = 1 + D d (n+1) - D d n := by
  unfold D
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
  ring

theorem partial_sum (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {e : ℝ} (he : 0 ≤ e) (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ e*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤
      (1+e)*(Real.log b-Real.log a)+1/a+e+D d b/b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast ha
    have lo := (abs_le.mp (hd (a-1) le_rfl (by omega))).1
    have step := D_step d (a-1)
    rw [Nat.sub_add_cancel ha] at step
    rw [Nat.cast_sub ha,Nat.cast_one] at lo
    rw [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_zero, zero_add]
    field_simp
    linarith
  | succ b hab ih =>
    have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
    have hh := (abs_le.mp (hd b (by omega) (by omega))).2
    have hl := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (b:ℝ)+1))
    rw [Real.log_div hp.ne' (by positivity)] at hl
    have hlog : 1/((b:ℝ)+1) ≤ Real.log ((b:ℝ)+1) - Real.log b := by
      rw [show 1/((b:ℝ)+1) = 1 - b/((b:ℝ)+1) by field_simp;ring]
      linarith
    have inc : D d b / b + d (b+1) / ((b:ℝ)+1) ≤
        (1+e)*(Real.log ((b:ℝ)+1) - Real.log b) + D d (b+1)/((b:ℝ)+1) := by
      apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ 1+e)) _)
      rw [D_step d b]
      field_simp
      linarith
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one]
    linarith only [inc,ih (fun k hk h => hd k hk (by omega))]

/-- A summatory estimate, uniform down to the integer just below L. -/
def PrefixBound : Prop :=
  ∃ d : ℕ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : ScaleParams, ∀ᶠ t in Scale.large 2 P,
      (∀ n, L t ≤ n → n ≤ V t → 0 ≤ d n) ∧
      (∀ p : Nat.Primes, L t ≤ p.val → p.val ≤ V t →
        ordinary p ≤ d p.val / (6*p.val)) ∧
      ∀ k, L t - 1 ≤ k → k ≤ V t →
        |D d k| ≤ C * Real.sqrt k * (1+Real.log k)^2

theorem series (h : PrefixBound) : SeriesBound := by
  obtain ⟨d,C,hC,h⟩ := h
  have h0 := zero_le_one.trans hC
  refine ⟨d,C,hC,?_⟩
  intro P
  filter_upwards [h P, big P] with t ht hu
  obtain ⟨hn,hp,hd⟩ := ht
  refine ⟨hn,hp,?_⟩
  intro a b hl hab hv
  have hlo : 3 ≤ L t := hu.1
  have ha : 1 ≤ a := by omega
  have hL : (1:ℝ) ≤ L t := by exact_mod_cast (show 1 ≤ L t by omega)
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  have hv' : 0 ≤ Real.log (V t) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ V t by omega))
  let e := 2*C*(1+Real.log (V t))^2 / Real.sqrt (L t)
  have he : 0 ≤ e := by unfold e; positivity
  have he' (k : ℕ) (hk : a-1 ≤ k) (hkb : k ≤ b) : |D d k| ≤ e*k := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkk := zero_lt_one.trans_le hk1
    have hmul : Real.sqrt k * Real.sqrt (L t) ≤ 2*k := by
      rw [← Real.sqrt_mul hkk.le]
      apply Real.sqrt_le_iff.mpr
      have hb : (L t:ℝ) ≤ 2*k := by exact_mod_cast (show L t ≤ 2*k by omega)
      exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left hb hkk.le]⟩
    have hh := Real.log_le_log hkk (Nat.cast_le.mpr (hkb.trans hv))
    have hklog := Real.log_nonneg hk1
    apply (hd k (by omega) (hkb.trans hv)).trans
    unfold e
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    calc
      _ = C*(Real.sqrt k*Real.sqrt (L t))*(1+Real.log k)^2 := by ring
      _ ≤ C*(2*k)*(1+Real.log (V t))^2 := by gcongr
      _ = _ := by ring

  have htop := partial_sum d ha hab he he'
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  have htail := (div_le_iff₀ hb).mpr (abs_le.mp (he' b (by omega) le_rfl)).2
  have hsmall : 1/(a:ℝ) ≤ e := by
    have hs' : Real.sqrt (L t) ≤ (a:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,(Nat.cast_le.mpr hl).trans (by nlinarith only [ha1])⟩
    unfold e
    exact div_le_div₀ (by positivity) (by
      have h2 : 1 ≤ (1+Real.log (V t))^2 := one_le_pow₀ (by linarith only [hv'])
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hC]) h2)
      hs hs'
  have hlog := Real.log_le_log hb (Nat.cast_le.mpr hv)
  have hmul := mul_le_mul_of_nonneg_left (show Real.log b - Real.log a ≤ Real.log (V t) by
    linarith only [hlog,Real.log_nonneg ha1]) he
  have hcost : e*(1+Real.log (V t)) = 2*error t C := by unfold e error;ring
  rw [show (∑ n ∈ Finset.Icc a b, d n / (6*n)) = (∑ n ∈ Finset.Icc a b,d n/n)/6 by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring]
  linarith only [htop,htail,hsmall,hmul,hcost,mul_nonneg he hv',he]
#print axioms partial_sum
#print axioms pay
#print axioms series

theorem ordinary_sum {d : ℕ → ℝ} (t : Scale 2 P) {E : ℝ} (h : Closed d t E)
    (he : 0 ≤ E) (S : Finset Nat.Primes) {a₀ : ℝ}
    (info : ∀ p ∈ S, L t ≤ p.val ∧ p.val ≤ V t ∧ a₀ ≤ log p.val ∧ log p.val ≤ a₀+P.c) :
    ∑ p ∈ S, ordinary p ≤ P.c/6 + E := by
  let T := S.image (fun q => q.val)
  by_cases ht : T.Nonempty
  swap
  · have e : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hs => ht (hs.image _))
    rw [e,Finset.sum_empty]
    have := P.c_pos
    positivity
  let a := T.min' ht
  let b := T.max' ht
  have facts (n : ℕ) (hn : n ∈ T) :
      L t ≤ n ∧ n ≤ V t ∧ a₀ ≤ log n ∧ log n ≤ a₀+P.c := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    exact info p hp
  have ha := facts a (T.min'_mem ht)
  have hb := facts b (T.max'_mem ht)
  have hab : a ≤ b := T.min'_le _ (T.max'_mem ht)
  have sub : T ⊆ Finset.Icc a b := fun n hn =>
    Finset.mem_Icc.mpr ⟨T.min'_le n hn,T.le_max' n hn⟩
  calc
    _ ≤ ∑ q ∈ S, d q.val / (6*q.val) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hi := facts q.val (Finset.mem_image_of_mem _ hq)
      exact h.2.1 q hi.1 hi.2.1
    _ = ∑ n ∈ T, d n / (6*n) := by
      unfold T
      have inj : Set.InjOn (fun p : Nat.Primes => p.val) ↑S := Nat.Primes.coe_nat_injective.injOn
      rw [Finset.sum_image inj]
    _ ≤ ∑ n ∈ Finset.Icc a b, d n / (6*n) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg sub fun n hn _ => ?_
      have h' := Finset.mem_Icc.mp hn
      exact div_nonneg (h.1 _ (ha.1.trans h'.1) (h'.2.trans hb.2.1)) (by positivity)
    _ ≤ _ := (h.2.2 a b ha.1 hab hb.2.1).trans (by linarith only [ha.2.2.1,hb.2.2.2])

theorem plus_le {m : ℕ} (hm : 0 < m) (p : Nat.Primes) (hp : m+1 ≤ p.val) :
    wt p ≤ (1 + 1/(m:ℝ))*ordinary p := by
  have h : (m:ℝ)+1 ≤ p.val := by exact_mod_cast hp
  have hh : (0:ℝ) < m := by exact_mod_cast hm
  have up : 1 < (p.val:ℝ) := by linarith
  have l := Real.log_pos up
  have h1 := sub_pos.mpr up
  have h2 := zero_lt_one.trans up
  unfold wt ordinary
  split
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right h l.le]
  · simp

theorem small_sum {d : ℕ → ℝ} (t : Scale 2 P) {E : ℝ} (h : Closed d t E)
    (he : 0 ≤ E) (hm : t.m+1 ≤ L t) (payE : E ≤ P.c*((t.b:ℝ)/t.m)/512)
    (S : Finset Nat.Primes) {a₀ : ℝ}
    (info : ∀ p ∈ S, L t ≤ p.val ∧ p.val ≤ V t ∧ a₀ ≤ log p.val ∧ log p.val ≤ a₀+P.c) :
    ∑ p ∈ S, wt p ≤ P.c/6 + P.c*((t.b:ℝ)/t.m)/2 := by
  have pos : (0:ℝ) < t.m := by exact_mod_cast t.m_pos
  have b1 : (1:ℝ) ≤ t.b := by exact_mod_cast t.b_pos
  have m1 : (1:ℝ) ≤ t.m := by exact_mod_cast t.m_pos
  have pc := P.c_pos
  have ef : 1/(t.m:ℝ) ≤ 1 := (div_le_one pos).mpr m1
  have b : 1/(t.m:ℝ) ≤ (t.b:ℝ)/t.m := div_le_div_of_nonneg_right b1 pos.le
  calc
    _ ≤ ∑ p ∈ S, (1 + 1/(t.m:ℝ))*ordinary p :=
      Finset.sum_le_sum fun p hp => plus_le t.m_pos p (hm.trans (info p hp).1)
    _ ≤ (1 + 1/(t.m:ℝ))*(P.c/6+E) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ordinary_sum t h he S info) (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ef he,mul_le_mul_of_nonneg_left b pc.le]

#print axioms ordinary_sum
#print axioms plus_le
#print axioms small_sum
/-- The same endpoints used in the signed swap, now with the
coefficient hypotheses required only between the two integer floors. -/
theorem ranges (t : Scale 2 P) {i : ℝ × ℝ} (hi : i ∈ t.H.intervals)
    (v : ℝ) (hv : v ∈ logs t.core)
    (p : Nat.Primes) (hp : p ∈ betweenPrimes
      (exp (v-(log i.1-log t.X+P.c))) (exp (v-(log i.1-log t.X)))) :
    L t ≤ p.val ∧ p.val ≤ V t ∧
      v-(log i.1-log t.X+P.c) ≤ log p.val ∧
      log p.val ≤ v-(log i.1-log t.X+P.c)+P.c := by
  rw [betweenPrimes,Finset.mem_sdiff,mem_lower,mem_lower,log_exp,log_exp,not_lt] at hp
  change log p.val < v-(log i.1-log t.X) ∧ v-(log i.1-log t.X+P.c) ≤ log p.val at hp
  have hb : 0 < (t.b:ℝ) := by exact_mod_cast t.b_pos
  have hx := t.X_pos
  have hp' : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have eh := t.regH.subset (t.H.interval_subset hi ⟨le_rfl,(t.H.lt i hi).le⟩)
  have ev := t.regL.subset (t.regL.core_subset hv)
  have bl := log_le_log (by positivity : 0 < 1/(t.b:ℝ)) eh.1
  have bu := log_le_log (t.H.pos i hi) eh.2
  have vl := log_le_log (by positivity : 0 < 1/(t.b:ℝ)) ev.1
  have vu := log_le_log (exp_pos v) ev.2
  rw [one_div,log_inv] at bl
  rw [one_div,log_inv,log_exp] at vl
  rw [log_exp] at vu
  refine ⟨?_,?_,hp.2,by linarith [hp.1]⟩
  · have lower : t.X*exp (-P.c)/(t.b:ℝ)^2 ≤ p.val := by
      rw [← log_le_log_iff (by positivity) hp',log_div (by positivity) (by positivity),
        log_mul hx.ne' (by positivity),log_exp,log_pow]
      push_cast
      linarith [hp.2]
    exact (Nat.floor_mono lower).trans_eq (Nat.floor_natCast p.val)
  · apply Nat.le_floor
    rw [← log_le_log_iff hp' (by positivity),log_mul hx.ne' (by positivity),log_pow]
    push_cast
    linarith [hp.1]

def Plus (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ t in Scale.large q P,
    ∃ v ∈ logs t.H, t.core.weight (exp v/t.X) wt < log q/6 + (t.b:ℝ)/t.m

theorem local_dip {d : ℕ → ℝ} (t : Scale 2 P) {E : ℝ} (h : Closed d t E)
    (he : 0 ≤ E) (hm : t.m+1 ≤ L t) (payE : E ≤ P.c*((t.b:ℝ)/t.m)/512)
    {i : ℝ × ℝ} (hi : i ∈ t.H.intervals) :
    ∃ v ∈ Set.Ioo (log i.1) (log i.1+P.c),
      t.core.weight (exp v/t.X) wt < log 2/6 + (t.b:ℝ)/t.m := by
  let l := log i.1-log t.X
  let U := P.c/6 + P.c*((t.b:ℝ)/t.m)/2
  have hc := P.c_pos
  have hX := t.X_pos
  have hb : 0 < (t.b:ℝ) := by exact_mod_cast t.b_pos
  have hM : 0 < (t.m:ℝ) := by exact_mod_cast t.m_pos
  have up : 0 < U := by unfold U; positivity
  have sub := t.regL.core_subset.trans t.regL.subset
  obtain ⟨i1,i2,eq⟩ := interchange sub l (l+P.c) wt
  have hi' : (∫ v in logs t.core, slice wt l (l+P.c) v) ≤ t.core.logLength * U := by
    have b := setIntegral_mono_on i2 (integrableOn_const (C := U) (finite_logs t.core))
      (logs_measurable t.core) (fun v hv => small_sum t h he hm payE _ (ranges t hi v hv))
    rw [setIntegral_const,real_logs,smul_eq_mul] at b
    exact b
  have hl : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have core : t.core.logLength ≤ log 2 := by simpa using TurnMean.core_le t
  have strict : t.core.logLength * U < P.c * (log 2/6 + (t.b:ℝ)/t.m) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right core up.le)
    unfold U
    have g : 0 < P.c*((t.b:ℝ)/t.m) := by positivity
    linarith [mul_le_mul_of_nonneg_right hl g.le]
  by_contra! high
  have low : (∫ _ in Set.Ioo l (l+P.c), log 2/6 + (t.b:ℝ)/t.m) ≤
      ∫ z in Set.Ioo l (l+P.c), t.core.weight (exp z) wt := by
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (i1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo
    intro z hz
    have vv : z+log t.X ∈ Set.Ioo (log i.1) (log i.1+P.c) := by
      unfold l at hz
      constructor <;> linarith [hz.1,hz.2]
    have b := high _ vv
    rw [exp_add,exp_log hX,mul_div_cancel_right₀ _ hX.ne'] at b
    exact b
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (le_add_of_nonneg_right hc.le),
    add_sub_cancel_left,Measure.restrict_congr_set Ioo_ae_eq_Ioc,eq] at low
  exact strict.not_ge (low.trans hi')

theorem plus_of_series (h : SeriesBound) : Plus 2 := by
  obtain ⟨d,C,hC,hd⟩ := h
  intro P
  have h0 := zero_le_one.trans hC
  filter_upwards [hd P,big P,pay P C h0] with t ht hb he
  have vp : (1:ℝ) ≤ V t := by exact_mod_cast V_pos t
  have vl := log_nonneg vp
  have en : 0 ≤ error t C := by unfold error; positivity
  obtain ⟨i,hi⟩ := first_exists t
  obtain ⟨v,hv,low⟩ := local_dip t ht en hb.2 he hi.1
  exact ⟨v,inside t hi.1 (Set.Ioo_subset_Ioc_self hv),by simpa using low⟩

theorem majorant (h : SeriesBound) : ∃ q : ℕ, 1 < q ∧ Plus q :=
  ⟨2,by decide,plus_of_series h⟩

#print axioms ranges
#print axioms local_dip
#print axioms plus_of_series
#print axioms majorant
end PrimeOrb.Continuous.Majorant
namespace PrimeOrb.Continuous.Majorant
open Real Filter OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
/-- Stronger version mentioned after (ii). The telescoping square-root
correction absorbs the interior Abel sum without a third logarithm. -/
theorem sqrt_partial (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {e : ℝ} (he : 0 ≤ e) (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ e*√k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤
      log b-log a + 1/a + 3*e/√a + D d b/b - 2*e/√b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast ha
    have lo := (abs_le.mp (hd (a-1) le_rfl (by omega))).1
    have sh : -e * √a ≤ D d (a-1) := by
      rw [neg_mul]
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le a 1))) he)) lo
    have step := D_step d (a-1)
    rw [Nat.sub_add_cancel ha] at step
    rw [Finset.Icc_self,Finset.sum_singleton]
    have key : -(D d (a-1))/(a:ℝ) ≤ e/√a := by
      apply le_trans (div_le_div_of_nonneg_right (by linarith : -(D d (a-1)) ≤ e*√a) hp.le)
      exact le_of_eq (by field_simp; rw [sq_sqrt hp.le])
    rw [step]
    simp only [div_eq_mul_inv] at key ⊢
    linarith only [key]
  | succ b hab ih =>
    have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
    have hh := (abs_le.mp (hd b (by omega) (by omega))).2
    have hl := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (b:ℝ)+1))
    rw [Real.log_div hp.ne' (by positivity)] at hl
    have hlog : 1/((b:ℝ)+1) ≤ log ((b:ℝ)+1) - log b := by
      rw [show 1/((b:ℝ)+1) = 1 - b/((b:ℝ)+1) by field_simp;ring]
      linarith
    have g : D d b / b - D d b / ((b:ℝ)+1) ≤ e / (√b*((b:ℝ)+1)) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (b:ℝ)),
        congrArg (fun z : ℝ => e*z) (sq_sqrt hp.le)]
    have k : e / (√b*((b:ℝ)+1)) ≤ 2*e/√b - 2*e/√((b:ℝ)+1) := by
      have hb' : 0 < (b:ℝ)+1 := by positivity
      have h : 1 ≤ 2*((b:ℝ)+1 - √b*√((b:ℝ)+1)) := by
        nlinarith [sq_nonneg (√((b:ℝ)+1)-√b),sq_sqrt hp.le,sq_sqrt hb'.le]
      have eq : 2*e/√((b:ℝ)+1) = 2*e*√((b:ℝ)+1)/((b:ℝ)+1) := by
        field_simp
        <;> ring_nf
        <;> rw [sq_sqrt (by positivity : (0:ℝ) ≤ 1 + b)]
        <;> ring
      rw [eq]
      field_simp
      linarith [mul_le_mul_of_nonneg_left h he]
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one,D_step d b]
    have hprev := ih (fun k hk h => hd k hk (by omega))
    simp only [div_eq_mul_inv] at g k hlog hprev ⊢
    linarith only [g,k,hlog,hprev]

#print axioms sqrt_partial

theorem closed_square (h : PrefixBound) :
    ∃ d : ℕ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ P : ScaleParams, ∀ᶠ t in Scale.large 2 P,
        Closed d t (C*(1+log (V t))^2/√(L t)) := by
  obtain ⟨d,C,hC,h⟩ := h
  refine ⟨d,C,hC,?_⟩
  intro P
  filter_upwards [h P, big P] with t ht hu
  obtain ⟨hn,hp,hd⟩ := ht
  refine ⟨hn,hp,?_⟩
  intro a b hl hab hv
  have hlo : 3 ≤ L t := hu.1
  have ha : 1 ≤ a := by omega
  have hL : (1:ℝ) ≤ L t := by exact_mod_cast (show 1 ≤ L t by omega)
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  have hv' : 0 ≤ log (V t) := log_nonneg (by exact_mod_cast V_pos t)
  let e := C*(1+log (V t))^2
  have he : 1 ≤ e := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (by linarith only [hv']))
  have he0 := zero_le_one.trans he
  have hd' (k : ℕ) (hk : a-1 ≤ k) (hkb : k ≤ b) : |D d k| ≤ e*√k := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hh := log_le_log (zero_lt_one.trans_le hk1) (Nat.cast_le.mpr (hkb.trans hv))
    have hklog := log_nonneg hk1
    have h0 := zero_le_one.trans hC
    apply (hd k (by omega) (hkb.trans hv)).trans
    unfold e
    rw [mul_right_comm]
    gcongr
  have main := sqrt_partial d ha hab he0 hd'
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  have tail : D d b / b ≤ e/√b := by
    apply le_trans (div_le_div_of_nonneg_right (abs_le.mp (hd' b (by omega) le_rfl)).2 hb.le)
    exact le_of_eq (by field_simp;rw [sq_sqrt hb.le])
  have extra : 1/(a:ℝ) ≤ e/√(L t) := by
    have hs' : √(L t) ≤ (a:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,(Nat.cast_le.mpr hl).trans (by nlinarith only [ha1])⟩
    exact div_le_div₀ (by positivity) he hs hs'
  have ea : e/√a ≤ e/√(L t) :=
    div_le_div_of_nonneg_left he0 hs (sqrt_le_sqrt (Nat.cast_le.mpr hl))
  have nn : 0 ≤ e/√b := by positivity
  have nn' : 0 ≤ e/√(L t) := by positivity
  rw [show (∑ n ∈ Finset.Icc a b, d n / (6*n)) = (∑ n ∈ Finset.Icc a b,d n/n)/6 by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring]
  change _ ≤ _ + e/√(L t)
  rw [mul_div_assoc (3:ℝ) e (√a),mul_div_assoc (2:ℝ) e (√b)] at main
  linarith only [main,tail,extra,ea,nn,nn']

#print axioms closed_square

end PrimeOrb.Continuous.Majorant

