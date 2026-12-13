import Mathlib.Analysis.Complex.ExponentialBounds
import MinimalCompositumFields
import OrbitPrices
import OrbitStrict
import OrbitRescale

/-!
# Worked cost and regularity example

The price formula can be evaluated without constructing a scale.
At coefficient 1/8 the auxiliary exponent 52 admits regular bands.
At this coefficient the exact positive exponent cutoff is 128.
-/
namespace FieldTarget.OrbitCostExample
open Filter Real MinimalCompositum
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

noncomputable def scalar (d : ℕ) (c : ℝ) : ℝ :=
  2 + (64 / min 1 c + 1 / 50) * (1 + (d:ℝ) * (1 + log 3))

theorem decimal :
    26302.77513 < scalar 24 (1/8) ∧ scalar 24 (1/8) < 26302.77514 := by
  unfold scalar
  rw [min_eq_right (by norm_num : (1:ℝ)/8 ≤ 1)]
  push_cast
  constructor
  · linarith only [Real.log_three_gt_d9]
  · linarith only [Real.log_three_lt_d9]

theorem bracket : 26302 < scalar 24 (1/8) ∧ scalar 24 (1/8) < 26303 :=
  ⟨lt_trans (by norm_num) decimal.1, lt_trans decimal.2 (by norm_num)⟩

theorem upper_cost :
    26302 < scalar (Module.finrank ℚ Upper) (1/8) ∧
      scalar (Module.finrank ℚ Upper) (1/8) < 26303 := by
  rw [upper_finrank]
  exact bracket

theorem ceiling_eq (K : Type) [Field K] [NumberField K] (P : ScaleParams) :
    OrbitPrices.ceiling K P = scalar (Module.finrank ℚ K) P.c := rfl

theorem degree24 (K : Type) [Field K] [NumberField K] (hd : Module.finrank ℚ K = 24)
    (P : ScaleParams) (hc : P.c = 1/8) :
    26302 < OrbitPrices.ceiling K P ∧ OrbitPrices.ceiling K P < 26303 := by
  rw [ceiling_eq,hd,hc]
  exact bracket

theorem upper (P : ScaleParams) (hc : P.c = 1/8) :
    26302 < OrbitPrices.ceiling Upper P ∧ OrbitPrices.ceiling Upper P < 26303 :=
  degree24 Upper upper_finrank P hc

/-- The center is unchanged from physical base t² and exponent one. -/
theorem auxiliary :
    OrbitRescale.exponent 2 1 = 52 ∧
    (∀ t : ℕ, Xval t (t^52) = Xval (t^2) ((t^2)^1)) ∧
    ∀ᶠ t : ℕ in atTop, ∃ H : Band, RegularH t (t^52) (1/8) H := by
  refine ⟨rfl,fun t => OrbitRescale.scale (A := 2) (by decide) 1 t,?_⟩
  apply (OrbitStrict.eventual_iff (by decide : 0 < 52) (by norm_num : (0:ℝ) < 1/8)).mpr
  norm_num

/-- The endpoint is excluded, even for a single base. -/
theorem cutoff (J : ℕ) (hJ : 0 < J) :
    (∃ t : ℕ, 2 ≤ t ∧ ∃ H : Band, RegularH t (t^J) (1/8) H) ↔ J < 128 := by
  rw [OrbitStrict.exists_iff hJ (by norm_num : (0:ℝ) < 1/8)]
  have hcast : J < 128 ↔ (J:ℝ) < 128 := by norm_cast
  rw [hcast]
  constructor
  · intro h
    linarith only [h.2]
  · intro h
    exact ⟨by norm_num, by linarith only [h]⟩

theorem empty_above (q : ℕ) (P : ScaleParams) (hc : P.c = 1/8) (hl : 128 ≤ P.J) :
    IsEmpty (Scale q P) := by
  refine ⟨fun s => ?_⟩
  have hr := s.regH
  rw [s.m_eq,hc] at hr
  exact hl.not_gt ((cutoff P.J (by omega)).mp ⟨s.b,s.b_ge,s.H,hr⟩)

end FieldTarget.OrbitCostExample

#print axioms FieldTarget.OrbitCostExample.decimal
#print axioms FieldTarget.OrbitCostExample.bracket
#print axioms FieldTarget.OrbitCostExample.upper_cost
#print axioms FieldTarget.OrbitCostExample.ceiling_eq
#print axioms FieldTarget.OrbitCostExample.degree24
#print axioms FieldTarget.OrbitCostExample.upper
#print axioms FieldTarget.OrbitCostExample.auxiliary
#print axioms FieldTarget.OrbitCostExample.cutoff
#print axioms FieldTarget.OrbitCostExample.empty_above
