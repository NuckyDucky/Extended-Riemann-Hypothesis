import Mathlib

/-!
Area and the two components of the complex derivative on a recovery set.
The input measure is the restriction of planar area to the observed set.
The change-of-variables identities used in the application are analytic inputs.
-/
noncomputable section
namespace FieldTarget.RecoveryMeasure
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The squared residual after subtracting (a+ib)(x+iy) from 1. -/
def loss (a b x y : ℝ) := (1-a*x+b*y)^2 + (a*y+b*x)^2

theorem expand (a b x y : ℝ) :
    loss a b x y = 1 - 2*a*x + 2*b*y + (a^2+b^2)*(x^2+y^2) := by
  unfold loss
  ring

theorem projection {x y : X → ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (he : Integrable (fun p => x p ^ 2 + y p ^ 2) μ) (a b : ℝ) :
    (∫ p, loss a b (x p) (y p) ∂μ) =
      μ.real Set.univ - 2*a*(∫ p, x p ∂μ) + 2*b*(∫ p, y p ∂μ) +
        (a^2+b^2)*(∫ p, x p ^ 2 + y p ^ 2 ∂μ) := by
  have hc := integrable_const (μ := μ) (1:ℝ)
  have hu := hx.const_mul (2*a)
  have hv := hy.const_mul (2*b)
  have h1 : Integrable (fun p => 1 - 2*a*x p) μ := hc.sub hu
  have h2 : Integrable (fun p => 1 - 2*a*x p + 2*b*y p) μ := h1.add hv
  simp_rw [expand]
  rw [integral_add h2 (he.const_mul (a^2+b^2)),
      integral_add h1 hv, integral_sub hc hu,
      integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
  simp

/-- The exact area splits into the contribution from the mean derivative
and a nonnegative integral. Conjugation explains the sign of v. -/
theorem exact_area {x y : X → ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (he : Integrable (fun p => x p ^ 2 + y p ^ 2) μ) {u v E : ℝ}
    (hu : (∫ p, x p ∂μ) = u) (hv : (∫ p, y p ∂μ) = -v)
    (hE : (∫ p, x p ^ 2 + y p ^ 2 ∂μ) = E) (hpos : 0 < E) :
    μ.real Set.univ = (u^2+v^2)/E +
      ∫ p, loss (u/E) (v/E) (x p) (y p) ∂μ := by
  rw [projection hx hy he, hu, hv, hE]
  field_simp
  ring

/-- Real derivative mass at least three quarters of m bands,
and energy at most m bands, suffice for the original strict cutoff. -/
theorem strict_cutoff {x y : X → ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (he : Integrable (fun p => x p ^ 2 + y p ^ 2) μ) {C m : ℝ}
    (hc : 0 < C) (hm : 1 ≤ m)
    (hb : 3/4 * m * (3*Real.pi/(16*C^2)) ≤ ∫ p, x p ∂μ)
    (hE : (∫ p, x p ^ 2 + y p ^ 2 ∂μ) ≤ m * (3*Real.pi/(16*C^2))) :
    27*m*Real.pi/(256*C^2) ≤ μ.real Set.univ ∧
    Real.pi/(16*C^2) < μ.real Set.univ := by
  have hn : 0 ≤ ∫ p, loss (3/4) 0 (x p) (y p) ∂μ :=
    integral_nonneg fun p => by unfold loss; positivity
  rw [projection hx hy he] at hn
  have ht : 0 < Real.pi / (16*C^2) := by positivity
  have ha : 9/16*m*(3*Real.pi/(16*C^2)) ≤ μ.real Set.univ := by
    linarith only [hn,hb,hE]
  constructor
  · convert ha using 1
    ring
  · refine lt_of_lt_of_le ?_ ha
    rw [show 3*Real.pi/(16*C^2) = 3*(Real.pi/(16*C^2)) by ring]
    nlinarith only [ht, mul_le_mul_of_nonneg_right hm ht.le]

theorem velocity_bound {R r C t m : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hc : 0 < C) (hm : 0 ≤ m) (hC : 24*R/r^2 ≤ C) (ht : t ≤ 1/C) :
    6*m*R*t/r^2 ≤ m/4 := by
  have h := (div_le_iff₀ (sq_pos_of_pos hr)).mp hC
  have h1 : 24*R*t ≤ r^2 := by
    calc
      _ ≤ 24*R*(1/C) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 24*R/C := by ring
      _ ≤ r^2 := (div_le_iff₀ hc).mpr (by linarith only [h])
  rw [div_le_iff₀ (sq_pos_of_pos hr)]
  linarith only [mul_le_mul_of_nonneg_left h1 hm]

end FieldTarget.RecoveryMeasure
