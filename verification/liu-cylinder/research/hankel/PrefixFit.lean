import QuaternionFit

/-!
Exact minimax residual from a pair of signed prefix measurements.
Each nonempty prefix and each selected coordinate give one index.
The real and i parts of a point store its positive mass and its reading.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Cell.Prefix
open Finset

variable {ι : Type*} {S : Finset ι} {X Y : ι → ℝ}

def point (x y : ℝ) : Quaternion ℝ := ⟨x,y,0,0⟩

def area (X Y : ι → ℝ) (i j : ι) : ℝ :=
  (point (X j) (Y j) * star (point (X i) (Y i))).imI

theorem area_eq (X Y : ι → ℝ) (i j : ι) :
    area X Y i j = X i * Y j - Y i * X j := by
  simp [area, point]
  ring

theorem shear (X Y : ι → ℝ) (b : ℝ) (i j : ι) :
    area X (fun k => Y k - b*X k) i j = area X Y i j := by
  rw [area_eq, area_eq]
  ring

def cost (X Y : ι → ℝ) (i j : ι) : ℝ :=
  |area X Y i j| / (X i + X j)

theorem lower {i j : ι} {b B : ℝ} (hi : 0 < X i) (hj : 0 < X j)
    (ei : |Y i - b*X i| ≤ B) (ej : |Y j - b*X j| ≤ B) :
    cost X Y i j ≤ B := by
  unfold cost
  apply (div_le_iff₀ (add_pos hi hj)).mpr
  rw [← shear X Y b, area_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hi, abs_of_pos hj, mul_add, mul_comm B (X i)]
  exact add_le_add (mul_le_mul_of_nonneg_left ej hi.le)
    (mul_le_mul_of_nonneg_right ei hj.le)

theorem fit_iff (hs : S.Nonempty) (hx : ∀ i ∈ S, 0 < X i) (Y : ι → ℝ) (B : ℝ) :
    (∃ b : ℝ, ∀ i ∈ S, |Y i - b*X i| ≤ B) ↔
      ∀ i ∈ S, ∀ j ∈ S, cost X Y i j ≤ B := by
  constructor
  · rintro ⟨b,hb⟩ i hi j hj
    exact lower (hx i hi) (hx j hj) (hb i hi) (hb j hj)
  · intro h
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun k => (Y k - B) / X k) hs
    refine ⟨(Y j - B) / X j, fun i hi => abs_le.mpr ⟨?_, ?_⟩⟩
    · have ha := (div_le_iff₀ (add_pos (hx i hi) (hx j hj))).mp (h i hi j hj)
      rw [area_eq] at ha
      have hu : (Y j - B) / X j ≤ (Y i + B) / X i := by
        apply (div_le_div_iff₀ (hx j hj) (hx i hi)).mpr
        linarith [le_abs_self (X i * Y j - Y i * X j)]
      linarith [(le_div_iff₀ (hx i hi)).mp hu]
    · linarith [(div_le_iff₀ (hx i hi)).mp (hmax i hi)]

theorem sharp (hs : S.Nonempty) (hx : ∀ i ∈ S, 0 < X i) (Y : ι → ℝ) :
    ∃ i ∈ S, ∃ j ∈ S, ∀ B : ℝ,
      (∃ b : ℝ, ∀ k ∈ S, |Y k - b*X k| ≤ B) ↔ cost X Y i j ≤ B := by
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := (S ×ˢ S).exists_max_image
    (fun p => cost X Y p.1 p.2) (hs.product hs)
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  refine ⟨i, hi, j, hj, fun B => (fit_iff hs hx Y B).trans ⟨?_, ?_⟩⟩
  · intro h
    exact h i hi j hj
  · intro h k hk l hl
    exact (hmax (k,l) (mem_product.mpr ⟨hk,hl⟩)).trans h

theorem pair_slope {i j : ι} {b : ℝ} (hi : 0 < X i) (hj : 0 < X j)
    (ei : |Y i - b*X i| ≤ cost X Y i j) (ej : |Y j - b*X j| ≤ cost X Y i j) :
    b = (Y i + Y j) / (X i + X j) := by
  let B := cost X Y i j
  have e : B * (X i + X j) = |X i * Y j - Y i * X j| := by
    unfold B cost
    rw [area_eq, div_mul_cancel₀ _ (add_pos hi hj).ne']
  obtain ⟨ei₁, ei₂⟩ := abs_le.mp ei
  obtain ⟨ej₁, ej₂⟩ := abs_le.mp ej
  change -B ≤ _ at ei₁ ej₁
  change _ ≤ B at ei₂ ej₂
  apply (eq_div_iff (add_pos hi hj).ne').mpr
  rcases le_total 0 (X i * Y j - Y i * X j) with h|h
  · rw [abs_of_nonneg h] at e
    have a := mul_nonneg hi.le (sub_nonneg.mpr ej₂)
    have d := mul_nonneg hj.le (show 0 ≤ B + (Y i - b*X i) by linarith)
    have hx : X i * (B - (Y j - b*X j)) = 0 := by linarith
    have hy : X j * (B + (Y i - b*X i)) = 0 := by linarith
    have hx' := (mul_eq_zero.mp hx).resolve_left hi.ne'
    have hy' := (mul_eq_zero.mp hy).resolve_left hj.ne'
    linarith
  · rw [abs_of_nonpos h] at e
    have a := mul_nonneg hj.le (sub_nonneg.mpr ei₂)
    have d := mul_nonneg hi.le (show 0 ≤ B + (Y j - b*X j) by linarith)
    have hx : X j * (B - (Y i - b*X i)) = 0 := by linarith
    have hy : X i * (B + (Y j - b*X j)) = 0 := by linarith
    have hx' := (mul_eq_zero.mp hx).resolve_left hj.ne'
    have hy' := (mul_eq_zero.mp hy).resolve_left hi.ne'
    linarith

theorem optimal (hs : S.Nonempty) (hx : ∀ i ∈ S, 0 < X i) (Y : ι → ℝ) :
    ∃ i ∈ S, ∃ j ∈ S,
      (∀ B : ℝ, (∃ b : ℝ, ∀ k ∈ S, |Y k - b*X k| ≤ B) ↔ cost X Y i j ≤ B) ∧
      (∀ b : ℝ, (∀ k ∈ S, |Y k - b*X k| ≤ cost X Y i j) ↔
        b = (Y i + Y j) / (X i + X j)) := by
  obtain ⟨i,hi,j,hj,h⟩ := sharp hs hx Y
  have unique (b : ℝ) (hb : ∀ k ∈ S, |Y k - b*X k| ≤ cost X Y i j) :=
    pair_slope (hx i hi) (hx j hj) (hb i hi) (hb j hj)
  obtain ⟨d,hd⟩ := (h _).mpr le_rfl
  refine ⟨i,hi,j,hj,h,fun b => ⟨unique b, fun hb => ?_⟩⟩
  rw [hb, ← unique d hd]
  exact hd

#print axioms optimal
#print axioms pair_slope
#print axioms area_eq
#print axioms shear
#print axioms lower
#print axioms fit_iff
#print axioms sharp
end FieldTarget.CylinderThesis.TurnPulse.Cell.Prefix
