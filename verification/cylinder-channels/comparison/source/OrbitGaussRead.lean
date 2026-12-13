import OrbitWindow
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Contour
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance

/-!
# Selected Gaussian observations with the contour prefactor

The interval integration lemma adapts OpenAI math, Primes/Gaussian/Smoothing,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The truncation uses the actual finite prime interval. We keep the contour error
as a constant times exp((-1/2 + 3δ)T) for the single direction under observation.
-/
namespace FieldTarget.OrbitGauss
open Filter MeasureTheory Set
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (phase)

private lemma integrate {w : Nat.Primes → ℝ} {r : ℂ → ℂ}
    {S : Finset ℂ} {s : Finset Nat.Primes} {v t E b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ y ∈ Icc 0 b,
      ∑ z ∈ S, (r z * kernel v (t + y) z).re ≤
        (∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) + E) :
    ∑ z ∈ S, (r z * intervalFactor b z * kernel v t z).re ≤
      (∑ p ∈ s, w p * weight b v (Real.log p.val - t)) + b * E := by
  have hi (z : ℂ) : IntervalIntegrable (fun y => (r z * kernel v (t + y) z).re)
      volume 0 b := Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _
  have hd (p : Nat.Primes) : IntervalIntegrable
      (fun y => w p * density v (Real.log p.val - (t + y))) volume 0 b :=
    Continuous.intervalIntegrable
      (continuous_const.mul ((continuous_density v).comp' (by fun_prop))) _ _
  have his : IntervalIntegrable (fun y => ∑ z ∈ S, (r z * kernel v (t + y) z).re)
      volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun z _ => hi z)
  have hds : IntervalIntegrable
      (fun y => ∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun p _ => hd p)
  have hx := intervalIntegral.integral_mono_on hb his (hds.add intervalIntegrable_const) h
  rw [intervalIntegral.integral_finsetSum (fun z _ => hi z),
    intervalIntegral.integral_add hds intervalIntegrable_const,
    intervalIntegral.integral_finsetSum (fun p _ => hd p)] at hx
  simp_rw [integral_residue_kernel] at hx
  simpa only [intervalIntegral.integral_const_mul, ← sub_sub, weight,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hx


private theorem finite_window (T u R : ℝ) :
    ∃ P : Finset Nat.Primes, ∀ p, p ∈ P ↔ |Real.log p.val - T + u| ≤ R := by
  obtain ⟨P,_,_,h⟩ := OrbitWindow.interval (Real.exp_pos (T-u-R)) (Real.exp_pos (T-u+R))
  refine ⟨P,fun p => ?_⟩
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [h, ← Real.le_log_iff_exp_le hp, ← Real.log_le_iff_le_exp hp, abs_le]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith only [hl,hr]

variable {F r : ℂ → ℂ} {w : Nat.Primes → ℝ} {S : Finset ℂ} {δ c a H : ℝ}

/-- Read only positive shifts, with a finite common prime cutoff throughout the integration. -/
theorem selected (box : GoodBox F r S δ c a H) (hw : AtTwo F w)
    (hδ : 0 < δ) (hs : δ < 1 / 1000) (hc : 0 < c) (hn : c ≤ δ ^ 2 / 10 ^ 12)
    {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ c*T → 4*B ≤ δ*T →
      ∀ u R : ℝ, 0 ≤ u → u ≤ δ*T → δ*T/2 ≤ R →
        ∑ z ∈ S, (r z * intervalFactor B z * kernel (c*T) (T-u) z).re ≤
          (∑' p : Nat.Primes, w p * (if |Real.log p.val - T + u| ≤ R then
            weight B (c*T) (Real.log p.val - T + u) else 0)) +
          B * C * Real.exp ((-1/2 + 3*δ)*T) := by
  obtain ⟨C,hC⟩ := box.lower hw
  refine ⟨|C|,abs_nonneg _,fun T hT hB u R hu hu' hR => ?_⟩
  obtain ⟨P,hP⟩ := finite_window T u R
  have pure (y : ℝ) (hy : y ∈ Icc 0 B) :
      ∑ z ∈ S, (r z * kernel (c*T) (T-u+y) z).re ≤
        (∑ p ∈ P, w p * density (c*T) (Real.log p.val - (T-u+y))) + C * err δ T := by
    have win : Window δ c T (T-u+y) :=
      ⟨hδ,hs,hc,hn,hT,abs_le.mpr (by
        constructor <;> linarith only [hu,hu',hy.1,hy.2,hB])⟩
    refine hC T _ win P (fun p hp => ?_)
    have hfar := lt_of_not_ge (mt (hP p).mpr hp)
    rw [show Real.log p.val - T + u = Real.log p.val - (T-u+y) + y by ring] at hfar
    have h := hfar.trans_le (abs_add_le _ _)
    rw [abs_of_nonneg hy.1] at h
    linarith only [h, hR, hB, hy.1, hy.2]
  have hint := integrate hb.le pure
  rw [tsum_eq_sum (s := P)]
  · refine hint.trans (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum (fun p hp => ?_)
      rw [ite_eq_left ((hP p).mp hp), show Real.log p.val - (T-u) = Real.log p.val - T + u by ring]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self C) hb.le) (err_nonneg δ T)
  · intro p hp
    rw [ite_eq_right (mt (hP p).mpr hp),mul_zero]

/-- Isolate the main pole and leave the full signed Gaussian sum visible. -/
theorem reading (box : GoodBox F r (insert 1 S) δ c a H) (hw : AtTwo F w)
    (hone : (1:ℂ) ∉ S)
    (hδ : 0 < δ) (hs : δ < 1 / 1000) (hc : 0 < c) (hn : c ≤ δ ^ 2 / 10 ^ 12)
    {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ c*T → 4*B ≤ δ*T →
      ∀ u R : ℝ, 0 ≤ u → u ≤ δ*T → δ*T/2 ≤ R →
        B * (r 1).re + ∑ z ∈ S, (r z * intervalFactor B z * Complex.exp (phase c T u z)).re ≤
          (∑' p : Nat.Primes, w p * (if |Real.log p.val - T + u| ≤ R then
            weight B (c*T) (Real.log p.val - T + u) else 0)) +
          B * C * Real.exp ((-1/2 + 3*δ)*T) := by
  obtain ⟨C,hC,h⟩ := selected box hw hδ hs hc hn hb
  refine ⟨C,hC,fun T ht hb' u R hu hu' hr => ?_⟩
  have hx := h T ht hb' u R hu hu' hr
  have hm : (r 1 * intervalFactor B 1 * kernel (c*T) (T-u) 1).re = B * (r 1).re := by
    simp [intervalFactor_one,kernel,mul_comm]
  rw [Finset.sum_insert hone,hm] at hx
  simpa only [kernel,phase, Complex.ofReal_mul, Complex.ofReal_sub] using hx

end FieldTarget.OrbitGauss

#print axioms FieldTarget.OrbitGauss.selected
#print axioms FieldTarget.OrbitGauss.reading
