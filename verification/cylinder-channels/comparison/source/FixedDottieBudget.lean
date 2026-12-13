import FixedDottieRadii
import DiskMatrixPass

/-!
# Rational row allowances with one common precision

The radius term B / S bounds the omitted tail. Two grid steps cover the
rounding of both coordinates. Both terms are charged in exact arithmetic.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Finset Filter
open scoped Topology

variable {m d S n : ℕ} {B : ℚ}

/-- S is the integration cutoff and n the number of binary fractional digits. -/
def errorQ (a : Address) (B : ℚ) (m S n : ℕ) (i : Fin m) : ℚ :=
  B / S * (outerQ a)⁻¹ ^ i.val + 2 * dyadicStep n

def checkAt (a : Address) (B : ℚ) (S n : ℕ)
    (A : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) : Bool :=
  decide (1 ≤ S ∧ d ≤ m) && passes A b (errorQ a B m S n) (innerQ a) (outerQ a) B

theorem checkAt_iff (a : Address) (B : ℚ) (S n : ℕ)
    (A : Fin m → ℚ × ℚ) (b : Fin d → ℚ × ℚ) :
    checkAt a B S n A b = true ↔
      (1 ≤ S ∧ d ≤ m) ∧ passes A b (errorQ a B m S n) (innerQ a) (outerQ a) B = true := by
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq]

theorem errorQ_nonneg (a : Address) (hB : 0 ≤ B) (i : Fin m) :
    0 ≤ errorQ a B m S n i := by
  unfold errorQ outerQ dyadicStep
  positivity

theorem errorQ_cast (a : Address) (B : ℚ) (m S n i : ℕ) (hi : i < m) :
    allow (errorQ a B m S n) i =
      (B : ℝ) / S * (outerQ a : ℝ)⁻¹ ^ i + 2 * (dyadicStep n : ℝ) := by
  rw [allow, dite_eq_left hi, errorQ]
  push_cast
  rfl

theorem outerQ_le_one (a : Address) : (outerQ a : ℝ) ≤ 1 := by
  unfold outerQ
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ (show (1 : ℝ) ≤ 32 by norm_num) (n := a.1)]

/-- A bound uniform in the measured order m. The factor 63 comes from summing
the geometric series at the fixed ratio 62/63. -/
theorem errorQ_noise_le (a : Address) (b : Fin d → ℚ × ℚ) (hB : 0 ≤ B)
    (m S n : ℕ) (hr : 0 ≤ (innerQ a : ℝ)) (hR : 0 < (outerQ a : ℝ))
    (hq : (innerQ a : ℝ) / outerQ a = 62 / 63) :
    noise b (allow (errorQ a B m S n)) (innerQ a) m ≤
      cap b (innerQ a) * (63 * ((B : ℝ) / S + 2 * (dyadicStep n : ℝ))) := by
  let t := (B : ℝ) / S + 2 * (dyadicStep n : ℝ)
  have hδ : 0 ≤ 2 * (dyadicStep n : ℝ) := by unfold dyadicStep; positivity
  have ht : 0 ≤ t := add_nonneg (div_nonneg (by exact_mod_cast hB) (Nat.cast_nonneg _)) hδ
  have hc : 0 ≤ cap b (innerQ a) :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have hu : 1 ≤ (outerQ a : ℝ)⁻¹ := (one_le_inv₀ hR).mpr (outerQ_le_one a)
  have he : ∀ i < m, allow (errorQ a B m S n) i ≤ t * (outerQ a : ℝ)⁻¹ ^ i := by
    intro i hi
    rw [errorQ_cast a B m S n i hi]
    unfold t
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hδ (one_le_pow₀ hu))
  refine (noise_mono b hr he).trans ((noise_le_cap_mul b hr
    (fun i _ => mul_nonneg ht (pow_nonneg (inv_nonneg.mpr hR.le) i))).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 62 / 63) (by norm_num)
  calc
    _ = t * ∑ i ∈ range m, (62 / 63 : ℝ) ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← hq, div_eq_mul_inv, mul_pow]
      ring
    _ ≤ t * (1 - 62 / 63)⁻¹ := mul_le_mul_of_nonneg_left
      ((hgeom.summable.sum_le_tsum (range m) (fun i _ => pow_nonneg (by norm_num) i)).trans_eq
        hgeom.tsum_eq) ht
    _ = _ := by unfold t; ring

/-- Tail and rounding allowances go to zero along independent cutoffs. -/
theorem errorQ_noise_eventually (a : Address) (b : Fin d → ℚ × ℚ) (hB : 0 ≤ B)
    (hr : 0 ≤ (innerQ a : ℝ)) (hR : 0 < (outerQ a : ℝ))
    (hq : (innerQ a : ℝ) / outerQ a = 62 / 63) :
    ∀ᶠ p : ℕ × ℕ × ℕ in atTop,
      noise b (allow (errorQ a B p.1 p.2.1 p.2.2)) (innerQ a) p.1 < 1/8 := by
  have hS : Tendsto (fun p : ℕ × ℕ × ℕ => p.2.1) atTop atTop := by
    exact tendsto_atTop.2 fun x => eventually_atTop.mpr ⟨(0,x,0), fun _ hp => hp.2.1⟩
  have hn : Tendsto (fun p : ℕ × ℕ × ℕ => p.2.2) atTop atTop := by
    exact tendsto_atTop.2 fun x => eventually_atTop.mpr ⟨(0,0,x), fun _ hp => hp.2.2⟩
  have hs : Tendsto (fun p : ℕ × ℕ × ℕ => (B : ℝ) / p.2.1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hS)
  have hd : Tendsto (fun n => (dyadicStep n : ℝ)) atTop (𝓝 0) := by
    simpa [dyadicStep] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  have hlim : Tendsto (fun p : ℕ × ℕ × ℕ =>
      cap b (innerQ a) * (63 * ((B : ℝ) / p.2.1 + 2 * (dyadicStep p.2.2 : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      ((hs.add ((hd.comp hn).const_mul 2)).const_mul 63).const_mul (cap b (innerQ a))
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8 by norm_num))] with p hp
  exact (errorQ_noise_le a b hB p.1 p.2.1 p.2.2 hr hR hq).trans_lt hp

end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.checkAt_iff
#print axioms FieldTarget.FixedDottieMesh.errorQ_nonneg
#print axioms FieldTarget.FixedDottieMesh.errorQ_cast
#print axioms FieldTarget.FixedDottieMesh.outerQ_le_one
#print axioms FieldTarget.FixedDottieMesh.errorQ_noise_le
#print axioms FieldTarget.FixedDottieMesh.errorQ_noise_eventually
