import NilpotentCutoff

/-!
The mixed coefficient of the opening quadratic form detects recovery at
each point of the finite even truncation. The two strict signs require
neither a division nor an evaluation of a derivative in the strength.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.RecoveryJet

open Filter MeasureTheory StripCover AreaReview AreaReview.Scale
open PaintBlock.Motion PaintBlock.Motion.Turn
open PrimeHorn.InnerPaint.Opening
open scoped ComplexConjugate

def plane : Form Bool Bool where
  edges := {false, true}
  left := id
  right := id
  coeff := fun _ => 1

def point (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

def probe (d p : ℂ) : DualNumber ℝ := jet plane (point d) (point p)

theorem read (d p : ℂ) :
    (probe d p).fst = ‖d‖^2 ∧ (probe d p).snd = 2 * radial d p := by
  rw [probe, (components plane _ _).1, (components plane _ _).2]
  simp [form, point, plane, Turn.radial, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- One mixed reading and the reversed ordinary reading. -/
def band (C : ℝ) (p d : ℂ) : Prop :=
  -4*C*(probe p d).fst < (probe d p).snd ∧
    (probe d p).snd < -2*C*(probe p d).fst

theorem band_iff (p d : ℂ) {C : ℝ} (hc : 0 < C) :
    band C p d ↔ -2*C < (d / p).re ∧ (d / p).re < -C := by
  rw [band, (read p d).1, (read d p).2, dot_eq_back, back, neg_neg]
  by_cases hp : p = 0
  · simp [hp, hc.le]
  have hn : 0 < ‖p‖^2 := pow_pos (norm_pos_iff.mpr hp) 2
  have lift (x y : ℝ) : x * ‖p‖^2 < y * ‖p‖^2 ↔ x < y := mul_lt_mul_iff_left₀ hn
  rw [← lift (-2*C) (d / p).re, ← lift (d / p).re (-C)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem change_by_probe (p d : ℂ) (C : ℝ) :
    square p d C - square p d 0 =
      2*C*((probe d p).snd + 2*C*(probe p d).fst) := by
  rw [sweep_change, (read d p).2, (read p d).1, dot_eq_back]
  ring

/-- Compare the same leg at zero, one and two times the chosen strength.
Both boundaries are excluded, including the degenerate case p = 0. -/
theorem band_iff_three (p d : ℂ) {C : ℝ} (hc : 0 < C) :
    band C p d ↔ square p d C < square p d 0 ∧ square p d 0 < square p d (2*C) := by
  have pos : square p d 0 < square p d (2*C) ↔
      0 < square p d (2*C) - square p d 0 := sub_pos.symm
  have neg (x : ℝ) : 2*C*x < 0 ↔ x < 0 := by
    have e : 2*C*x < 2*C*0 ↔ x < 0 :=
      mul_lt_mul_iff_right₀ (by positivity : 0 < 2*C)
    simpa using e
  have greater (x : ℝ) : 0 < 2*(2*C)*x ↔ 0 < x := by
    have e : 2*(2*C)*0 < 2*(2*C)*x ↔ 0 < x :=
      mul_lt_mul_iff_right₀ (by positivity : 0 < 2*(2*C))
    simpa using e
  rw [pos, ← sub_neg, change_by_probe, change_by_probe, neg, greater]
  unfold band
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- A quarter-turn of the direction reads the angular coordinate.
The two mixed coefficients recover the complete product of squared lengths. -/
theorem quadrature (d p : ℂ) :
    (probe d (Complex.I * p)).snd = -2 * spin d p ∧
      (probe d p).snd^2 + (probe d (Complex.I * p)).snd^2 =
        4 * (probe d p).fst * (probe p d).fst := by
  rw [(read d (Complex.I*p)).2, (read d p).2, (read d p).1, (read p d).1]
  constructor <;> simp [Turn.radial, spin, Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply] <;> ring

/-- The squared distance of closest approach, with no division by the anchor. -/
theorem closest (p d : ℂ) :
    4 * (probe p d).fst * square p d (back p d/2) =
      (probe d (Complex.I * p)).snd^2 := by
  have h := (quadrature d p).2
  have e := change_by_probe p d (back p d/2)
  have f : square p d 0 = (probe d p).fst := by
    simp [square, leg, (read d p).1]
  rw [f] at e
  have g : (probe d p).snd = -2 * back p d * (probe p d).fst := by
    rw [(read d p).2, dot_eq_back, (read p d).1]
    ring
  rw [g] at e h
  linear_combination 4 * (probe p d).fst * e - h

variable (K : Type) [Field K] [NumberField K]

def sites (n : ℕ) (C : ℝ) (j : ℕ) : Set ℂ :=
  {w ∈ rightBox n | band C (paired K j w) (deriv (paired K j) w)}

theorem sites_eq (n : ℕ) {C : ℝ} (hc : 0 < C) (j : ℕ) :
    sites K n C j = recovering K n C j := by
  ext w
  rw [recovering_iff K n hc j w]
  change w ∈ rightBox n ∧ band C _ _ ↔ _
  apply and_congr_right
  intro hw
  rw [slope_at K (rightBox_subset hw) j, band_iff _ _ hc]

/-- The geometric and arithmetic sides use the same square-zero construction.
Only the field criterion relates their eventual tests. -/
theorem sites_iff_paint (m : ℕ → Bool) :
    (∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
      ∃ᶠ j : ℕ in atTop, volume (sites K n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2))) ↔
      ∃ᶠ k : ℕ in atTop, PaintPass K m k := by
  rw [← field_iff_paint K m, field_iff_region, Region]
  apply forall_congr'
  intro N
  apply exists_congr
  intro n
  apply and_congr_right
  intro hn
  apply exists_congr
  intro C
  apply and_congr_right
  intro hC
  have hc : 0 < C := (by positivity : (0:ℝ) < ↑N+1).trans_le hC
  simp_rw [sites_eq K n hc]

end FieldTarget.CylinderThesis.RecoveryJet
end

#print axioms FieldTarget.CylinderThesis.RecoveryJet.band_iff_three
#print axioms FieldTarget.CylinderThesis.RecoveryJet.sites_iff_paint
