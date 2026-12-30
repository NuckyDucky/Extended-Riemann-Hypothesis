import WidthInterchange

/-! ## Area bounds independent of the number of band components -/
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

variable {T : Band}

lemma base_one (s : Scale q sa) : 1 ≤ base s := by
  have b : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have m : (1:ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ m) (one_le_pow₀ b)

lemma Good.section_bound (h : Good K s) (sub : T.carrier ⊆ Set.Icc (1/(s.b:ℝ)) s.b)
    (le : l ≤ r) (hr : exp r ≤ s.b / s.X) {v : ℝ} (hv : v ∈ logs T) (g : Gal(K/ℚ)) :
    |slice (ordinary g) l r v - (r-l)/Module.finrank ℚ K| ≤ toll s ∧
    (1-1/base s)*slice (ordinary g) l r v ≤ slice (primeWeight g) l r v ∧
    slice (primeWeight g) l r v ≤ slice (ordinary g) l r v := by
  have lo : base s ≤ exp (v-r) := by
    rw [exp_sub]
    exact base_le (exp_pos r) hr (sub hv).1
  have cmp : exp (v-r) ≤ exp (v-l) := exp_le_exp.mpr (sub_le_sub_left le _)
  have a := h _ _ lo cmp g
  rw [log_exp,log_exp,show (v-l)-(v-r) = r-l by ring] at a
  refine ⟨a,?_,sum_le_sum (fun p _ => ordinary_ge _ p)⟩
  rw [slice,slice,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have py := lo.trans (((between_iff (exp_pos _) (exp_pos _)).mp hp).1)
  have e := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (base_pos s) py)
    (ordinary_nonneg g p)
  linarith only [e,ordinary_eq g p]

def area (T : Band) (l r : ℝ) (w : Nat.Primes → ℝ) :=
  ∫ z in Set.Ioc l r, T.weight (exp z) w

/-- For every band and every log interval, the error scales with the log
length of the band, independently of the number of its components. -/
theorem Good.average (h : Good K s) (sub : T.carrier ⊆ Set.Icc (1/(s.b:ℝ)) s.b)
    (le : l ≤ r) (hr : exp r ≤ s.b / s.X) (g : Gal(K/ℚ)) :
    |area T l r (ordinary g) - T.logLength*((r-l)/Module.finrank ℚ K)| ≤
      T.logLength * toll s ∧
    (1 - 1/base s) * area T l r (ordinary g) ≤ area T l r (primeWeight g) ∧
    area T l r (primeWeight g) ≤ area T l r (ordinary g) := by
  have m := logs_measurable T
  obtain ⟨_,ow,a⟩ := interchange sub l r (ordinary g)
  obtain ⟨_,pw,b⟩ := interchange sub l r (primeWeight g)
  have c := fun v hv => h.section_bound sub le hr (v := v) hv g
  let avg := (r-l)/Module.finrank ℚ K
  unfold area
  rw [a,b,← integral_const_mul]
  refine ⟨?_,setIntegral_mono_on (ow.const_mul _) pw m (fun v hv => (c v hv).2.1),
    setIntegral_mono_on pw ow m (fun v hv => (c v hv).2.2)⟩
  have lo := setIntegral_mono_on (integrableOn_const (C := avg - toll s) (finite_logs T)) ow m
    (fun v hv => by unfold avg;linarith only [(abs_le.mp (c v hv).1).1])
  have hi := setIntegral_mono_on ow (integrableOn_const (C := avg + toll s) (finite_logs T)) m
    (fun v hv => by unfold avg;linarith only [(abs_le.mp (c v hv).1).2])
  rw [setIntegral_const,real_logs,smul_eq_mul] at lo hi
  unfold avg at lo hi
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩

#print axioms Good.section_bound
#print axioms Good.average
end OrbArithmetic.Peak
