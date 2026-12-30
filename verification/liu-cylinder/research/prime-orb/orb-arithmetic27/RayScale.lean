import RayCut

/-! ## The relevant prime range and its spacing -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open OrbArithmetic.Points NumberField

structure Late (h T : ℝ) : Prop where
  ht : 100 ≤ T
  hh : 1 ≤ h
  hl : h ≤ log T
  wide : 1000*log T ≤ T

def floorScale (T : ℝ) := exp (T/2)
def loss (P : ℕ) (T : ℝ) := T^P / floorScale T
def radius (T : ℝ) := 14*log T
def strip (T : ℝ) := segment (T-20*log T) (T+20*log T)
def mx (T : ℝ) := T^22 / exp T
def step (T : ℝ) := 1 / (exp T * T^22)
def cells (T : ℝ) := ⌈exp T * T^24⌉₊
def span (h T : ℝ) := ⌊16*log T/h⌋₊
def lifts (h T : ℝ) := Finset.Icc (-(span h T : ℤ)) (span h T : ℤ)

lemma late {h : ℝ} (hh : 1 ≤ h) : ∀ᶠ T : ℝ in atTop, Late h T := by
  filter_upwards [eventually_ge_atTop 100,tendsto_log_atTop.eventually (eventually_ge_atTop h),
    FieldTarget.OrbitFits.polylog 1000 1 (show (0:ℝ) < 1 by norm_num)] with T ht hl hw
  exact ⟨ht,hh,hl,by simpa using hw⟩

lemma scale_pos (T : ℝ) : 0 < floorScale T := exp_pos _
lemma scale_sq (T : ℝ) : (floorScale T)^2 = exp T := by
  rw [floorScale,sq,← exp_add,add_halves]

namespace Late
variable {h T : ℝ} (s : Late h T)
include s

lemma one : 1 ≤ T := by linarith only [s.ht]
lemma st : 0 < T := zero_lt_one.trans_le s.one
lemma sh : 0 < h := zero_lt_one.trans_le s.hh
lemma log1 : 1 ≤ log T := s.hh.trans s.hl
lemma log0 : 0 < log T := s.sh.trans_le s.hl
lemma hle : h ≤ T := s.hl.trans (log_le_self s.st.le)

lemma absorb {k : ℕ} (hk : k ≤ 500) : T^k ≤ floorScale T := by
  rw [floorScale,← log_le_iff_le_exp (pow_pos s.st _),log_pow]
  have hv : (k:ℝ) ≤ 500 := by exact_mod_cast hk
  linarith only [s.wide,mul_le_mul_of_nonneg_right hv s.log0.le]

lemma large : T ≤ floorScale T := by simpa using s.absorb (k := 1) (by decide)

lemma ter : 1 ≤ exp T := one_le_exp s.st.le

lemma upper : exp (T + 20*log T) = exp T*T^20 := by
  rw [exp_add,show 20*log T = ↑(20:ℕ)*log T by norm_num,exp_natCast_mul,exp_log s.st]

lemma lower : exp (T - 20*log T) = exp T/T^20 := by
  rw [exp_sub,show 20*log T = ↑(20:ℕ)*log T by norm_num,exp_natCast_mul,exp_log s.st]

lemma locations {p : Prime} (hp : p ∈ strip T) :
    exp T/T^20 ≤ (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp T*T^20 := by
  rw [← s.upper,← s.lower,← log_le_iff_le_exp (ppos p),← le_log_iff_exp_le (ppos p)]
  exact mem_segment.mp hp

lemma low_count : ((strip T).card:ℝ) ≤ exp T*T^21 := by
  refine (segment_count _ _).trans ?_
  rw [s.upper,pow_succ,← mul_assoc]
  have e := one_le_mul_of_one_le_of_one_le s.ter (one_le_pow₀ (n := 20) s.one)
  nlinarith only [s.ht,e]

lemma prime_cap {K : Type} [Field K] [NumberField K] (g : Gal(K/ℚ))
    {p : Prime} (hp : p ∈ strip T) : ordinary g p ≤ mx T := by
  have t := s.st
  have hlog := (mem_segment.mp hp).2
  have h : log p.val ≤ T^2 := by
    change loc p ≤ _
    nlinarith only [s.ht,s.wide,hlog]
  refine (ordinary_le g p).trans ?_
  unfold mx
  calc
    _ ≤ T^2 / (exp T/T^20) := by
      exact (div_le_div_of_nonneg_right h (ppos p).le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (s.locations hp).1)
    _ = _ := by rw [div_div_eq_mul_div]; ring

lemma prime_sum {K : Type} [Field K] [NumberField K] (g : Gal(K/ℚ)) :
    ∑ p ∈ strip T, ordinary g p ≤ 4*T := by
  have e := s.log0
  have b := s.st
  have h : 1 ≤ exp (T+20*log T) := one_le_exp (by positivity)
  refine le_trans (sum_le_sum fun p _ => ordinary_le g p) ?_
  refine (prime_budget h _ (fun p hp => by rw [s.upper]; exact (s.locations hp).2)).trans ?_
  rw [log_exp]
  linarith only [s.wide,s.ht]

lemma small_step : 2 * step T * (exp T*T^20) < 1 := by
  have t := s.st
  unfold step
  have eq : 2 * (1 / (exp T*T^22))*(exp T*T^20) = 2/T^2 := by field_simp
  rw [eq,div_lt_iff₀ (sq_pos_of_pos t)]
  nlinarith only [s.ht]

lemma spacing {p q : Prime} (hpq : p.val < q.val) (hq : q ∈ strip T) :
    2*step T < loc q - loc p := by
  have pp := ppos p
  have pq := ppos q
  have h := log_le_sub_one_of_pos (div_pos pp pq)
  rw [log_div pp.ne' pq.ne'] at h
  have h' := (le_div_iff₀ pq).mp (by
    linarith only [h] : log p.val - log q.val + 1 ≤ p.val/(q.val:ℝ))
  have h1 : (p.val:ℝ)+1 ≤ q.val := by exact_mod_cast hpq
  have t := s.st
  have pos : 0 < step T := by unfold step; positivity
  have b := (mul_le_mul_of_nonneg_left (s.locations hq).2 (by positivity : 0 ≤ 2*step T)).trans_lt
    s.small_step
  apply lt_of_mul_lt_mul_right _ pq.le
  unfold loc
  linarith only [h',h1,b]

lemma gap (p : Prime) (hp : p ∈ strip T) (q : Prime) (hq : q ∈ strip T) (ne : p ≠ q) :
    2 * step T < |loc p - loc q| := by
  rcases lt_or_gt_of_ne (fun h => ne (Subtype.ext h) : p.val ≠ q.val) with l|l
  · rw [abs_sub_comm]
    exact (s.spacing l hq).trans_le (le_abs_self _)
  · exact (s.spacing l hp).trans_le (le_abs_self _)

end Late

lemma ordinary_nonneg {K : Type} [Field K] [NumberField K] (g : Gal(K/ℚ)) (p : Prime) :
    0 ≤ ordinary g p := mul_nonneg (mass_nonneg ..) (div_nonneg (loc_pos p).le (ppos p).le)

#print axioms late
#print axioms Late.absorb
#print axioms Late.prime_cap
#print axioms Late.prime_sum
#print axioms Late.gap
end OrbArithmetic.Sharp
