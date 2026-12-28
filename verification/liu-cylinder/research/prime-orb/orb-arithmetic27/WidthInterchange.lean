import WidthSwap

/-! ## Half-open prime intervals arise from log averaging -/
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

open MeasureTheory
open scoped ENNReal
variable {A B : Set ℝ} {l r : ℝ}

lemma finite_logs (T : Band) : volume (logs T) ≠ ⊤ := by
  rw [volume_logs]
  exact ENNReal.ofReal_ne_top

lemma real_logs (T : Band) : volume.real (logs T) = T.logLength := by
  rw [measureReal_def,volume_logs,ENNReal.toReal_ofReal (logLength_nonneg T)]

variable {T : Band} {b : ℝ}

lemma read_forward (sub : T.carrier ⊆ Set.Icc (1/b) b)
    (w : Nat.Primes → ℝ) {x : ℝ} (lo : l ≤ x) :
    readMass (upTo (log b-l)) w loc (logs T) x = T.weight (exp x) w := by
  rw [read_eq,Band.weight]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  have h : x + loc p ∈ logs T ↔ exp x * p.val ∈ T.carrier := by
    change exp (x+log p.val) ∈ T.carrier ↔ _
    rw [exp_add,exp_log (ppos p)]
  rw [mem_filter,mem_upTo,h,T.mem_primes]
  refine and_iff_right_of_imp fun hp => ?_
  have bound := log_le_log (mul_pos (exp_pos x) (ppos p)) (sub hp).2
  rw [log_mul (exp_pos _).ne' (ppos p).ne',log_exp] at bound
  unfold loc
  linarith only [lo,bound]

def slice (w : Nat.Primes → ℝ) (l r v : ℝ) :=
  ∑ p ∈ betweenPrimes (exp (v-r)) (exp (v-l)), w p

lemma read_back (sub : T.carrier ⊆ Set.Icc (1/b) b)
    (w : Nat.Primes → ℝ) {v : ℝ} (hv : v ∈ logs T) :
    readMass (upTo (log b-l)) w (fun p => -loc p) (Set.Ioc l r) v = slice w l r v := by
  have hi : v ≤ log b := (log_exp v).symm.trans_le (log_le_log (exp_pos v) (sub hv).2)
  rw [read_eq,slice]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans ?_
  rw [mem_upTo,Set.mem_Ioc,betweenPrimes,Finset.mem_sdiff,mem_lower,mem_lower,
    log_exp,log_exp,not_lt]
  constructor
  · rintro ⟨_,a,c⟩
    constructor <;> linarith only [a,c]
  · rintro ⟨a,c⟩
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,c,hi]

theorem interchange (sub : T.carrier ⊆ Set.Icc (1/b) b)
    (l r : ℝ) (w : Nat.Primes → ℝ) :
    IntegrableOn (fun z => T.weight (exp z) w) (Set.Ioc l r) ∧
    IntegrableOn (slice w l r) (logs T) ∧
    (∫ z in Set.Ioc l r, T.weight (exp z) w) = ∫ v in logs T, slice w l r v := by
  let P := upTo (log b-l)
  have f : volume (Set.Ioc l r) ≠ ⊤ := by simp
  have a : Set.EqOn (readMass P w loc (logs T)) (fun z => T.weight (exp z) w) (Set.Ioc l r) :=
    fun _ hz => read_forward sub w hz.1.le
  have c : Set.EqOn (readMass P w (fun p => -loc p) (Set.Ioc l r)) (slice w l r) (logs T) :=
    fun _ hv => read_back sub w hv
  have t := logs_measurable T
  refine ⟨(read_int P w loc f t).congr_fun a measurableSet_Ioc,
    (read_int P w (fun p => -loc p) (finite_logs T) measurableSet_Ioc).congr_fun c t,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc a,
    ← setIntegral_congr_fun t c,swap P w loc measurableSet_Ioc t f (finite_logs T)]

#print axioms read_forward
#print axioms read_back
#print axioms interchange
end OrbArithmetic.Peak
