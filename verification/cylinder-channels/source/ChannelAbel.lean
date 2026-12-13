import OrderedEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace CylinderBand.Order.ChannelAbel
open Real Set MeasureTheory
open scoped Classical
noncomputable section

/-- Difference of a closed right prefix and the chosen left prefix. -/
def increment (S : Finset ℕ) (v : ℕ → ℝ) (s : Bool) (x t : ℝ) : ℝ :=
  (∑ p ∈ cut S true t, v p) - ∑ p ∈ cut S s x, v p

def weight (p : ℕ) : ℝ := ((p : ℝ) - 1) / (p : ℝ)^2

def profile (t : ℝ) : ℝ := exp (-t) - exp (-2*t)

def kernel (t : ℝ) : ℝ := exp (-t) - 2*exp (-2*t)

theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  fun_prop

theorem profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profile t :=
  sub_nonneg.mpr (exp_le_exp.mpr (by linarith))

theorem kernel_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ kernel t := by
  have h := add_one_le_exp t
  have hprod : exp t * exp (-2*t) = exp (-t) := by
    rw [← exp_add]
    congr 1
    ring
  unfold kernel
  rw [← hprod]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _))

theorem kernel_mass {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Icc a b, kernel t) = profile a - profile b := by
  have hd (t : ℝ) : HasDerivAt (fun u => -profile u) (kernel t) t := by
    have h₁ := ((hasDerivAt_id t).neg).exp
    have h₂ := ((hasDerivAt_id t).const_mul (-2)).exp
    convert (h₁.sub h₂).neg using 1
    · rfl
    · change kernel t = -(exp (-t) * (-1) - exp (-2*t) * (-2*1))
      unfold kernel
      ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (kernel_continuous.intervalIntegrable _ _)]
  ring

theorem profile_log {p : ℕ} (hp : p ≠ 0) : profile (log p) = weight p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hm : -2 * log (p : ℝ) = -(2 * log (p : ℝ)) := by ring
  have h2 : exp (2 * log (p : ℝ)) = exp (log (p : ℝ)) ^ 2 := by
    simpa using exp_nat_mul (log (p : ℝ)) 2
  rw [profile, weight, hm, exp_neg, exp_neg, h2, exp_log hp']
  field_simp

def atoms (S : Finset ℕ) (s : Bool) (x b : ℝ) : Finset ℕ :=
  cut S true b \ cut S s x

theorem atoms_mem {S : Finset ℕ} {s : Bool} {x b : ℝ} {p : ℕ}
    (hp : p ∈ atoms S s x b) : log (p : ℝ) ∈ Icc x b := by
  simp only [atoms, Finset.mem_sdiff, cut, Finset.mem_filter, ite_true] at hp
  have hl : ¬ (if s then log (p : ℝ) ≤ x else log (p : ℝ) < x) :=
    fun h => hp.2 ⟨hp.1.1, h⟩
  refine ⟨?_, hp.1.2⟩
  cases s
  · exact le_of_not_gt (by simpa using hl)
  · exact le_of_lt (lt_of_not_ge (by simpa using hl))

theorem increment_eq_atoms (S : Finset ℕ) (v : ℕ → ℝ) (s : Bool)
    {x t b : ℝ} (hxt : x ≤ t) (htb : t ≤ b) :
    increment S v s x t =
      ∑ p ∈ atoms S s x b, (Ici (log (p : ℝ))).indicator (fun _ => v p) t := by
  have hsub : cut S s x ⊆ cut S true t := by
    intro p hp
    simp only [cut, Finset.mem_filter, ite_true] at hp ⊢
    refine ⟨hp.1, ?_⟩
    cases s <;> simp_all <;> linarith
  have hcut : cut S true t \ cut S s x =
      (atoms S s x b).filter (fun p : ℕ => log (p : ℝ) ≤ t) := by
    ext p
    simp only [atoms, Finset.mem_sdiff, cut, Finset.mem_filter, ite_true]
    exact ⟨fun ⟨⟨hp, hpt⟩, hx⟩ => ⟨⟨⟨hp, hpt.trans htb⟩, hx⟩, hpt⟩,
      fun ⟨⟨⟨hp, _⟩, hx⟩, hpt⟩ => ⟨⟨hp, hpt⟩, hx⟩⟩
  unfold increment
  rw [(eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (f := v) hsub)).symm, hcut]
  simp only [Finset.sum_filter, indicator, mem_Ici]

theorem integrable_atom (v : ℝ) (x b z : ℝ) :
    IntegrableOn (fun t => (Ici z).indicator (fun u => kernel u * v) t) (Icc x b) :=
  (kernel_continuous.mul continuous_const).integrableOn_Icc.indicator measurableSet_Ici

theorem integrand_eq_atoms (S : Finset ℕ) (v : ℕ → ℝ) (s : Bool)
    {x t b : ℝ} (ht : t ∈ Icc x b) :
    kernel t * increment S v s x t =
      ∑ p ∈ atoms S s x b, (Ici (log (p : ℝ))).indicator (fun u => kernel u * v p) t := by
  rw [increment_eq_atoms S v s ht.1 ht.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : t ∈ Ici (log (p : ℝ))
  · simp [hp, indicator_of_mem]
  · simp [hp, indicator_of_notMem]

theorem increment_integrable (S : Finset ℕ) (v : ℕ → ℝ) (s : Bool) (x b : ℝ) :
    IntegrableOn (fun t => kernel t * increment S v s x t) (Icc x b) := by
  have hi := integrable_finsetSum (atoms S s x b) (fun p _ =>
    integrable_atom (v p) x b (log (p : ℝ)))
  exact IntegrableOn.congr_fun hi (fun t ht => (integrand_eq_atoms S v s ht).symm) measurableSet_Icc

theorem atom_integral (v : ℝ) {x z b : ℝ} (hz : z ∈ Icc x b) :
    (∫ t in Icc x b, (Ici z).indicator (fun u => kernel u * v) t) =
      (profile z - profile b) * v := by
  rw [setIntegral_indicator measurableSet_Ici]
  have h : Icc x b ∩ Ici z = Icc z b := by
    ext t
    exact ⟨fun ht => ⟨ht.2, ht.1.2⟩, fun ht => ⟨⟨hz.1.trans ht.1, ht.2⟩, ht.1⟩⟩
  rw [h, integral_mul_const, kernel_mass hz.2]

/-- Finite Abel identity including the right endpoint, and the left endpoint when open. -/
theorem finite_abel (S : Finset ℕ) (v : ℕ → ℝ) (s : Bool)
    {x b : ℝ} (hx : 1 ≤ x) (hxb : x ≤ b) :
    increment S (fun p => weight p * v p) s x b =
      profile b * increment S v s x b + ∫ t in Icc x b, kernel t * increment S v s x t := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun _ ht => integrand_eq_atoms S v s ht),
    integral_finsetSum _ (fun p _ => integrable_atom (v p) x b (log (p : ℝ))),
    increment_eq_atoms S (fun p => weight p * v p) s hxb le_rfl,
    increment_eq_atoms S v s hxb le_rfl, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlog := atoms_mem hp
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    have h := hlog.1
    simp only [Nat.cast_zero, log_zero] at h
    linarith
  have hmem : b ∈ Ici (log (p : ℝ)) := hlog.2
  rw [indicator_of_mem hmem, indicator_of_mem hmem, atom_integral (v p) hlog, ← profile_log hp0]
  ring

theorem exp_products (t : ℝ) :
    exp (-t) * exp t = 1 ∧ exp (-2*t) * exp t = exp (-t) := by
  constructor <;> rw [← exp_add]
  · simp
  · congr 1
    ring

theorem baseline_abel (c : ℝ) {x b : ℝ} (hxb : x ≤ b) :
    profile b * (c * (exp b - exp x)) +
      (∫ t in Icc x b, kernel t * (c * (exp t - exp x))) =
        c * (b - x + exp (-b) - exp (-x)) := by
  have hd (t : ℝ) : HasDerivAt
      (fun u => c * ((u + 2 * exp (-u)) + exp x * profile u))
      (kernel t * (c * (exp t - exp x))) t := by
    have h₁ := ((hasDerivAt_id t).neg).exp
    have h₂ := ((hasDerivAt_id t).const_mul (-2)).exp
    convert (((hasDerivAt_id t).add (h₁.const_mul 2)).add
      ((h₁.sub h₂).const_mul (exp x))).const_mul c using 1
    · rfl
    · calc
        kernel t * (c * (exp t - exp x)) =
            c * (exp (-t) * exp t - 2*(exp (-2*t) * exp t) - exp x * kernel t) := by
              unfold kernel
              ring
        _ = _ := by
          rw [(exp_products t).1, (exp_products t).2]
          change _ = c * ((1 + 2 * (exp (-t) * (-1))) +
            exp x * (exp (-t) * (-1) - exp (-2*t) * (-2*1)))
          unfold kernel
          ring
  have hm : Continuous (fun t => kernel t * (c * (exp t - exp x))) :=
    kernel_continuous.mul (continuous_const.mul (continuous_exp.sub continuous_const))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hm.intervalIntegrable _ _)]
  unfold profile
  calc
    _ = c * (b - x + 2*exp (-b) - 2*exp (-x) +
        (exp (-b)*exp b - exp (-2*b)*exp b) -
        (exp (-x)*exp x - exp (-2*x)*exp x)) := by ring
    _ = _ := by
      rw [(exp_products b).1, (exp_products b).2, (exp_products x).1, (exp_products x).2]
      ring

/-- Transfer a uniform unweighted prefix error to a weighted local mean. -/
theorem weighted_transfer (S : Finset ℕ) (v : ℕ → ℝ) (s : Bool)
    {x b c D : ℝ} (hx : 1 ≤ x) (hxb : x ≤ b) (hc : |c| ≤ 1) (hD : 0 ≤ D)
    (hA : ∀ t ∈ Icc x b, |increment S v s x t - c * (exp t - exp x)| ≤ D) :
    |increment S (fun p => weight p * v p) s x b - c * (b-x)| ≤ (D+1)*exp (-x) := by
  let E (t : ℝ) := increment S v s x t - c * (exp t - exp x)
  have hE (t : ℝ) (ht : t ∈ Icc x b) : |E t| ≤ D := hA t ht
  have hiA := increment_integrable S v s x b
  have hiB : IntegrableOn (fun t => kernel t * (c * (exp t - exp x))) (Icc x b) :=
    (kernel_continuous.mul (continuous_const.mul (continuous_exp.sub continuous_const))).integrableOn_Icc
  have heq (t : ℝ) : kernel t * E t =
      kernel t * increment S v s x t - kernel t * (c * (exp t - exp x)) := by
    simp only [E, mul_sub]
  have hiE : IntegrableOn (fun t => kernel t * E t) (Icc x b) :=
    (hiA.sub hiB).congr_fun (fun t _ => (heq t).symm) measurableSet_Icc
  have hint : |∫ t in Icc x b, kernel t * E t| ≤ (profile x - profile b) * D := by
    calc
      _ ≤ ∫ t in Icc x b, |kernel t * E t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Icc x b, kernel t * D := by
        refine setIntegral_mono_on hiE.abs (kernel_continuous.mul continuous_const).integrableOn_Icc
          measurableSet_Icc fun t ht => ?_
        rw [abs_mul, abs_of_nonneg (kernel_nonneg (hx.trans ht.1))]
        exact mul_le_mul_of_nonneg_left (hE t ht) (kernel_nonneg (hx.trans ht.1))
      _ = _ := by rw [integral_mul_const, kernel_mass hxb]
  have hend : |profile b * E b| ≤ profile b * D := by
    have hp := profile_nonneg (by linarith : 0 ≤ b)
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hE b ⟨hxb, le_rfl⟩) hp
  have hbaseline : |c * (exp (-b) - exp (-x))| ≤ exp (-x) := by
    have hm := exp_le_exp.mpr (neg_le_neg hxb)
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
    calc
      |c| * (exp (-x) - exp (-b)) ≤ 1 * (exp (-x) - exp (-b)) :=
        mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hm)
      _ ≤ exp (-x) := by linarith [exp_pos (-b)]
  have hcombine : increment S (fun p => weight p * v p) s x b - c * (b-x) =
      (profile b * E b + ∫ t in Icc x b, kernel t * E t) +
        c * (exp (-b) - exp (-x)) := by
    have hi :
        (∫ t in Icc x b, kernel t * E t) =
          (∫ t in Icc x b, kernel t * increment S v s x t) -
          (∫ t in Icc x b, kernel t * (c * (exp t - exp x))) := by
      simp only [heq]
      exact integral_sub hiA hiB
    rw [finite_abel S v s hx hxb, hi]
    dsimp only [E]
    linarith only [baseline_abel c hxb, show c * (b - x + exp (-b) - exp (-x)) =
      c * (b-x) + c * (exp (-b) - exp (-x)) by ring,
      mul_sub (profile b) (increment S v s x b) (c * (exp b - exp x))]
  have hprofile : profile x * D ≤ exp (-x) * D := by
    apply mul_le_mul_of_nonneg_right _ hD
    unfold profile
    linarith [exp_pos (-2*x)]
  rw [hcombine]
  calc
    _ ≤ |profile b * E b + ∫ t in Icc x b, kernel t * E t| +
        |c * (exp (-b) - exp (-x))| := abs_add_le _ _
    _ ≤ (|profile b * E b| + |∫ t in Icc x b, kernel t * E t|) + exp (-x) :=
      add_le_add (abs_add_le _ _) hbaseline
    _ ≤ _ := by linarith only [hend, hint, hprofile,
      show (profile x - profile b) * D = profile x * D - profile b * D by ring,
      show (D+1)*exp (-x) = exp (-x)*D + exp (-x) by ring]

#print axioms CylinderBand.Order.ChannelAbel.kernel_continuous
#print axioms CylinderBand.Order.ChannelAbel.profile_nonneg
#print axioms CylinderBand.Order.ChannelAbel.kernel_nonneg
#print axioms CylinderBand.Order.ChannelAbel.kernel_mass
#print axioms CylinderBand.Order.ChannelAbel.profile_log
#print axioms CylinderBand.Order.ChannelAbel.atoms_mem
#print axioms CylinderBand.Order.ChannelAbel.increment_eq_atoms
#print axioms CylinderBand.Order.ChannelAbel.integrable_atom
#print axioms CylinderBand.Order.ChannelAbel.integrand_eq_atoms
#print axioms CylinderBand.Order.ChannelAbel.increment_integrable
#print axioms CylinderBand.Order.ChannelAbel.atom_integral
#print axioms CylinderBand.Order.ChannelAbel.finite_abel
#print axioms CylinderBand.Order.ChannelAbel.exp_products
#print axioms CylinderBand.Order.ChannelAbel.baseline_abel
#print axioms CylinderBand.Order.ChannelAbel.weighted_transfer

end
end CylinderBand.Order.ChannelAbel
