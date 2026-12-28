import WidthChebotarev

/-! ## Pointwise control of every cut at the actual scale -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

def base (s : Scale q sa) : ℝ := (s.m:ℝ)^2*s.b^98
def toll (s : Scale q sa) : ℝ := 1/((s.m:ℝ)*s.b^48)

lemma base_pos (s : Scale q sa) : 0 < base s := by
  have := s.m_pos
  have := s.b_pos
  unfold base
  positivity

lemma toll_pos (s : Scale q sa) : 0 < toll s := by
  have := s.m_pos
  have := s.b_pos
  unfold toll
  positivity

lemma base_le {x a : ℝ} (hx : 0 < x) (hi : x ≤ s.b/s.X)
    (ha : 1/(s.b:ℝ) ≤ a) : base s ≤ a/x := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have m : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  rw [le_div_iff₀ hx]
  refine (mul_le_mul_of_nonneg_left hi (base_pos s).le).trans (le_trans ?_ ha)
  rw [base,s.X_eq]
  field_simp
  exact le_rfl

lemma decay (q M : ℕ) {A : ℝ} (ha : 1 ≤ A) :
    ∀ᶠ z in horizon q, beginAt M ≤ log (base z.2) ∧ A * loss M (log (base z.2)) ≤ toll z.2 := by
  filter_upwards [power_room M (A*100^M),tl.eventually (eventually_ge_atTop (beginAt M))]
    with z room high
  let s := z.2
  change A*100^M*(log s.m)^M ≤ s.b at room
  change beginAt M ≤ log s.m at high
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have m : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have lb := log_nonneg (by exact_mod_cast s.b_pos : (1:ℝ) ≤ s.b)
  have bm := log_le_log b (by exact_mod_cast s.b_le_m : (s.b:ℝ) ≤ s.m)
  have eq : log (base s) = 2*log s.m + 98*log s.b := by
    rw [base,log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num
  have start : beginAt M ≤ log (base s) := by linarith only [eq,high,lb,bm]
  have lg : log (base s) ≤ 100*log s.m := by linarith only [eq,bm]
  have hl := zero_le_one.trans ((beginAt_one M).trans start)
  have mul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl lg M) (zero_le_one.trans ha)
  rw [mul_pow,← mul_assoc] at mul
  have root : floorScale (log (base s)) = (s.m:ℝ)*s.b^49 := by
    rw [floorScale,eq,show (2*log s.m + 98*log s.b)/2 = log s.m + 49*log s.b by ring,
      exp_add,exp_log m,← show log ((s.b:ℝ)^49) = 49*log s.b by rw [log_pow]; norm_num,
      exp_log (by positivity)]
  refine ⟨start,?_⟩
  change A * loss M (log (base s)) ≤ toll s
  rw [loss,root,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul.trans room) (by positivity)).trans_eq ?_
  rw [toll]
  field_simp

def Good (K : Type) [Field K] [NumberField K] (s : Scale q sa) : Prop :=
  ∀ X Y : ℝ, base s ≤ X → X ≤ Y → ∀ g : Gal(K/ℚ),
    |(∑ p ∈ betweenPrimes X Y, ordinary g p) - (log Y-log X)/Module.finrank ℚ K| ≤ toll s

theorem good (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (q : ℕ) :
    ∀ᶠ z in horizon q, Good K z.2 := by
  obtain ⟨M,A,_,ha,cap⟩ := FromWindows.intervals_from K (FromWindows.tests K)
  filter_upwards [decay q M ha] with z hz
  intro X Y hx hy g
  have x := (base_pos z.2).trans_le hx
  have logx := log_le_log (base_pos z.2) hx
  rw [between_sum _ x hy]
  exact (cap _ (hz.1.trans logx) _ (log_le_log x hy) g).trans
    ((mul_le_mul_of_nonneg_left (loss_mono hz.1 logx) (zero_le_one.trans ha)).trans hz.2)

#print axioms base_le
#print axioms decay
#print axioms good
end OrbArithmetic.Peak
