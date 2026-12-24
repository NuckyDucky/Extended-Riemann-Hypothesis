import GreenQuatGuardTree

/-!
# The four-point gap: calibration for the cylinder test

Liu (Hexagon 2612.04369, §32, §83.6) needs an admissible tensor valuation whose pair distance
violates the tree inequality (531):  d02 + d13 ≤ max(d01 + d23, d03 + d12).
Here `gap d = d02 + d13 − max(d01 + d23, d03 + d12)`; a strict gap is a positive value.

* `star_gap`: star metrics d(u,v) = θ_u + θ_v (what entropy-weighted functionals give on pair
  diagonals) have gap exactly 0.
* `cut_gap`: a single cut metric has gap ≤ 0.
* `corner_gap`: the quaternion corners ±i, ±j under the cylinder's contrast √(−q²) have gap
  4 − 2√2 > 0, i.e. normalized gap √2 − 1 (Liu's Euclidean square, Thm 50.4).
* `covariance_gap_pos_iff`: for the cylinder's covariance geometry on a cyclic quartic field
  (adjacent d² = (V₁+V₂)/4, opposite d² = V₁/2, from character orthogonality), the gap is
  positive exactly when the complex-character variance V₁ exceeds the quadratic one V₂.

These are calibration facts only. None of these metrics is shown here to be the pair distance of
an admissible valuation. That is the open part of the test.
OpenAI marks: none (Mathlib quaternions only). Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.FourPoint
open Real

/-- Liu's four-point gap for the diagonal pairing (0,2),(1,3). -/
def gap (d : Fin 4 → Fin 4 → ℝ) : ℝ := d 0 2 + d 1 3 - max (d 0 1 + d 2 3) (d 0 3 + d 1 2)

theorem star_gap (θ : Fin 4 → ℝ) : gap (fun u v => θ u + θ v) = 0 := by
  unfold gap
  rw [show θ 0 + θ 1 + (θ 2 + θ 3) = θ 0 + θ 3 + (θ 1 + θ 2) by ring, max_self]
  ring

theorem cut_gap (s : Fin 4 → Bool) :
    gap (fun u v => if s u = s v then 0 else 1) ≤ 0 := by
  unfold gap
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> cases h3 : s 3 <;>
    simp [h0, h1, h2, h3]

/-- A pure quaternion in the i,j plane. -/
def pure (a b : ℝ) : Quaternion ℝ := ⟨0, a, b, 0⟩

/-- The cylinder's contrast: the square root of minus the real part of a square. -/
def contrast (q : Quaternion ℝ) : ℝ := Real.sqrt (-(q * q).re)

theorem contrast_pure_sub (a b a' b' : ℝ) :
    contrast (pure a b - pure a' b') = Real.sqrt ((a - a')^2 + (b - b')^2) := by
  unfold contrast pure
  congr 1
  simp
  ring

/-- The four corners ±i, ±j in cyclic order. -/
def corner : Fin 4 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

def cornerDist (u v : Fin 4) : ℝ :=
  contrast (pure (corner u).1 (corner u).2 - pure (corner v).1 (corner v).2)

theorem corner_gap : gap cornerDist = 4 - 2 * Real.sqrt 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [gap, cornerDist, contrast_pure_sub, corner]
  simp
  norm_num [h4]
  ring

theorem corner_gap_pos : 0 < gap cornerDist := by
  rw [corner_gap]
  have : Real.sqrt 2 < 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Normalized by the side pairing d01 + d23 = 2√2, the corner gap is √2 − 1. -/
theorem corner_gap_normalized : gap cornerDist / (cornerDist 0 1 + cornerDist 2 3) = Real.sqrt 2 - 1 := by
  rw [corner_gap]
  have hs : cornerDist 0 1 + cornerDist 2 3 = 2 * Real.sqrt 2 := by
    simp only [cornerDist, contrast_pure_sub, corner]; simp; norm_num; ring
  rw [hs]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith [hsq]

/-- The circulant distance on a square: adjacent corners at distance `a`, opposite at `o`. -/
def circ (a o : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, a, o, a], ![a, 0, a, o], ![o, a, 0, a], ![a, o, a, 0]]

theorem gap_circ (a o : ℝ) : gap (circ a o) = 2 * (o - a) := by
  simp [gap, circ]; ring

/-- Covariance geometry on a cyclic quartic. Character orthogonality gives adjacent
d² = (V₁+V₂)/4 and opposite d² = V₁/2, so the square has a strict gap exactly when the
complex-character readings vary more than the quadratic one. -/
theorem covariance_gap_pos_iff (V₁ V₂ : ℝ) (h₁ : 0 ≤ V₁) (h₂ : 0 ≤ V₂) :
    0 < gap (circ (Real.sqrt ((V₁+V₂)/4)) (Real.sqrt (V₁/2))) ↔ V₂ < V₁ := by
  rw [gap_circ]
  constructor
  · intro h
    by_contra hc
    have : Real.sqrt (V₁/2) ≤ Real.sqrt ((V₁+V₂)/4) := Real.sqrt_le_sqrt (by linarith [not_lt.mp hc])
    linarith
  · intro h
    have : Real.sqrt ((V₁+V₂)/4) < Real.sqrt (V₁/2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith

end ClassChebotarev.FourPoint
end

#print axioms ClassChebotarev.FourPoint.star_gap
#print axioms ClassChebotarev.FourPoint.cut_gap
#print axioms ClassChebotarev.FourPoint.corner_gap
#print axioms ClassChebotarev.FourPoint.corner_gap_normalized
#print axioms ClassChebotarev.FourPoint.gap_circ
#print axioms ClassChebotarev.FourPoint.covariance_gap_pos_iff
