import WidthImage

/-! ## The maximum for the actual differential prime weight -/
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

open OrbArithmetic.Sampling

lemma toll_one (s : Scale q sa) : toll s ≤ 1 := by
  have m : (1:ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  have b : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  exact (one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le m (one_le_pow₀ b))).trans_eq (by norm_num)

lemma scaled_toll (s : Scale q sa) :
    toll s * (s.X/s.b) = (s.m:ℝ)*s.b^51 := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have m : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  rw [toll,s.X_eq]
  field_simp

theorem Good.adjust (h : Good K s) (g : Gal(K/ℚ)) :
    (∑ p ∈ span s, ordinary g p) - (∑ p ∈ span s, primeWeight g p) ≤ toll s := by
  have avg := (abs_le.mp (h.span_average g)).2
  have b : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have m : (2:ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have b1 : (1:ℝ) ≤ s.b := by linarith
  have d : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have x := (base_pos s).trans_le (span_bottom s)
  have max : ∑ p ∈ span s, ordinary g p ≤ toll s * (s.X/s.b) := by
    rw [scaled_toll]
    have cmp := div_le_self (mul_nonneg (by norm_num : (0:ℝ)≤2) (log_nonneg b1)) d
    have ge : 2*((s.b:ℝ)*2) ≤ (s.m:ℝ)*s.b^51 := by
      refine mul_le_mul m ?_ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (s.b:ℝ))).trans
        ((sq (s.b:ℝ)).symm.trans_le (pow_le_pow_right₀ b1 (by decide)))
    linarith only [avg,cmp,ge,toll_one s,log_le_self (zero_le_one.trans b1),b]
  rw [← sum_sub_distrib,← mul_le_mul_iff_left₀ x,sum_mul]
  refine le_trans (sum_le_sum fun p hp => ?_) max
  rw [ordinary_eq,mul_assoc,one_div]
  exact mul_le_of_le_one_right (ordinary_nonneg g p)
    ((inv_mul_le_iff₀ (ppos p)).mpr (by simpa using ((mem_span s).mp hp).1))

theorem Good.value (h : Good K s) (a : Saturated s) {u : ℝ} (hu : Phase s u)
    (g : Gal(K/ℚ)) :
    2*log s.b/Module.finrank ℚ K - 2*toll s ≤ s.core.weight (u/s.X) (primeWeight g) ∧
    s.core.weight (u/s.X) (primeWeight g) ≤ 2*log s.b/Module.finrank ℚ K + toll s := by
  rw [Band.weight,(a u hu).2]
  obtain ⟨l,r⟩ := abs_le.mp (h.span_average g)
  have transit : (∑ p ∈ span s, primeWeight g p) ≤ ∑ p ∈ span s, ordinary g p :=
    sum_le_sum fun p _ => ordinary_ge g p
  constructor
  · linarith only [l,h.adjust g]
  · linarith only [r,transit]

#print axioms Good.adjust
#print axioms Good.value
end OrbArithmetic.Peak
