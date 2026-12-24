import GreenQuatGuardTree

/-!
# The idle quaternion structure of the paint join

`GreenQuatGuard.contrast_eq` reads a join through the pure quaternion ⟨0,0,0,x⟩ only, so the
contrast is |x| and the non-commutative part of the quaternions does no work. Here the readings
are general pure quaternions x = ⟨0,a,b,c⟩ (three cross-section directions):

* `mul_pure`: x·y = −⟨x,y⟩ + x×y. The real part is minus the inner product; the imaginary part is the
  cross product, the "turn" between two readings.
* `commutator_pure`, `comm_iff`: x·y − y·x = 2(x×y), so two readings commute exactly when they are
  collinear.
* `lagrange`: ⟨x,y⟩² + |x×y|² = |x|²|y|². Every pair of readings splits into an aligned part and a
  turned part.
* `contrast_pure`: the contrast √(−x²) is the Euclidean length.
* `fee_pos_iff`: the vector fee max(|x−y| − |x+y|, 0)/2 is positive exactly when (x·y).re > 0, i.e.
  the readings point apart.
* `line_gap`, `collinear_gap`: readings that pairwise commute (all multiples of one pure quaternion)
  have no strict four-point gap; a line is a tree. So any strict gap the cylinder produces from
  its readings needs non-commuting readings, which is the idle part.

OpenAI marks: none (Mathlib quaternions only). Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.QuaternionJoin
open Real

def pure3 (a b c : ℝ) : Quaternion ℝ := ⟨0, a, b, c⟩

theorem mul_pure (a b c a' b' c' : ℝ) :
    pure3 a b c * pure3 a' b' c' =
      ⟨-(a*a' + b*b' + c*c'), b*c' - c*b', c*a' - a*c', a*b' - b*a'⟩ := by
  ext <;> simp [pure3] <;> ring

theorem commutator_pure (a b c a' b' c' : ℝ) :
    pure3 a b c * pure3 a' b' c' - pure3 a' b' c' * pure3 a b c =
      ⟨0, 2*(b*c' - c*b'), 2*(c*a' - a*c'), 2*(a*b' - b*a')⟩ := by
  rw [mul_pure, mul_pure]
  ext <;> simp <;> ring

/-- Two pure readings commute exactly when their cross product vanishes (they are collinear). -/
theorem comm_iff (a b c a' b' c' : ℝ) :
    pure3 a b c * pure3 a' b' c' = pure3 a' b' c' * pure3 a b c ↔
      (b*c' - c*b' = 0 ∧ c*a' - a*c' = 0 ∧ a*b' - b*a' = 0) := by
  rw [← sub_eq_zero, commutator_pure]
  constructor
  · intro h
    have h1 := congrArg (fun q : Quaternion ℝ => q.imI) h
    have h2 := congrArg (fun q : Quaternion ℝ => q.imJ) h
    have h3 := congrArg (fun q : Quaternion ℝ => q.imK) h
    simp at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    ext <;> simp [h1, h2, h3]

/-- Lagrange: aligned part squared plus turned part squared is the product of the lengths squared. -/
theorem lagrange (a b c a' b' c' : ℝ) :
    (a*a' + b*b' + c*c')^2 + ((b*c' - c*b')^2 + (c*a' - a*c')^2 + (a*b' - b*a')^2) =
      (a^2 + b^2 + c^2) * (a'^2 + b'^2 + c'^2) := by ring

def contrast (q : Quaternion ℝ) : ℝ := Real.sqrt (-(q * q).re)

theorem contrast_pure (a b c : ℝ) : contrast (pure3 a b c) = Real.sqrt (a^2 + b^2 + c^2) := by
  unfold contrast; congr 1; rw [mul_pure]; ring

theorem pure_add (a b c a' b' c' : ℝ) : pure3 a b c + pure3 a' b' c' = pure3 (a+a') (b+b') (c+c') := by
  ext <;> simp [pure3]

theorem pure_sub (a b c a' b' c' : ℝ) : pure3 a b c - pure3 a' b' c' = pure3 (a-a') (b-b') (c-c') := by
  ext <;> simp [pure3]

def fee (x y : Quaternion ℝ) : ℝ := max (contrast (x - y) - contrast (x + y)) 0 / 2

/-- The vector fee is positive exactly when the two readings point apart, (x·y).re > 0. -/
theorem fee_pos_iff (a b c a' b' c' : ℝ) :
    0 < fee (pure3 a b c) (pure3 a' b' c') ↔ 0 < (pure3 a b c * pure3 a' b' c').re := by
  unfold fee
  rw [pure_sub, pure_add, contrast_pure, contrast_pure, mul_pure]
  simp only
  have key : ((a-a')^2 + (b-b')^2 + (c-c')^2) - ((a+a')^2 + (b+b')^2 + (c+c')^2) =
      4 * (-(a*a' + b*b' + c*c')) := by ring
  constructor
  · intro h
    have h2 : 0 < Real.sqrt ((a-a')^2 + (b-b')^2 + (c-c')^2) - Real.sqrt ((a+a')^2 + (b+b')^2 + (c+c')^2) := by
      by_contra hc; push_neg at hc
      have : max (Real.sqrt ((a-a')^2 + (b-b')^2 + (c-c')^2) - Real.sqrt ((a+a')^2 + (b+b')^2 + (c+c')^2)) 0 = 0 :=
        max_eq_right hc
      rw [this] at h; simp at h
    have h3 : Real.sqrt ((a+a')^2 + (b+b')^2 + (c+c')^2) < Real.sqrt ((a-a')^2 + (b-b')^2 + (c-c')^2) := by linarith
    have h4 := (Real.sqrt_lt_sqrt_iff (by positivity)).mp h3
    linarith
  · intro h
    have h3 : Real.sqrt ((a+a')^2 + (b+b')^2 + (c+c')^2) < Real.sqrt ((a-a')^2 + (b-b')^2 + (c-c')^2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have : 0 < Real.sqrt ((a-a')^2 + (b-b')^2 + (c-c')^2) - Real.sqrt ((a+a')^2 + (b+b')^2 + (c+c')^2) := by linarith
    rw [max_eq_left this.le]; linarith

/-- Liu's four-point gap for the pairing (0,2),(1,3) (same definition as `FourPointGap.gap`). -/
def gap (d : Fin 4 → Fin 4 → ℝ) : ℝ := d 0 2 + d 1 3 - max (d 0 1 + d 2 3) (d 0 3 + d 1 2)

/-- A line is a tree: four points on a line never have a strict four-point gap. -/
theorem line_gap (t : Fin 4 → ℝ) : gap (fun u v => |t u - t v|) ≤ 0 := by
  unfold gap
  rw [sub_nonpos]
  by_contra h
  push_neg at h
  have h1 := (max_lt_iff.mp h).1
  have h2 := (max_lt_iff.mp h).2
  rcases abs_cases (t 0 - t 2) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases abs_cases (t 1 - t 3) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
  rcases abs_cases (t 0 - t 1) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
  rcases abs_cases (t 2 - t 3) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
  rcases abs_cases (t 0 - t 3) with ⟨e5, _⟩ | ⟨e5, _⟩ <;>
  rcases abs_cases (t 1 - t 2) with ⟨e6, _⟩ | ⟨e6, _⟩ <;>
  linarith

theorem contrast_line (t s a b c : ℝ) :
    contrast (pure3 (t*a) (t*b) (t*c) - pure3 (s*a) (s*b) (s*c)) =
      |t - s| * Real.sqrt (a^2 + b^2 + c^2) := by
  rw [pure_sub, contrast_pure]
  rw [show (t*a - s*a)^2 + (t*b - s*b)^2 + (t*c - s*c)^2 = (t - s)^2 * (a^2 + b^2 + c^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Commuting readings give no gap.** If the four readings are real multiples t_u·e of one pure
quaternion e (so they pairwise commute), their contrast distances have no strict four-point gap. -/
theorem collinear_gap (t : Fin 4 → ℝ) (a b c : ℝ) :
    gap (fun u v => contrast (pure3 (t u * a) (t u * b) (t u * c) - pure3 (t v * a) (t v * b) (t v * c))) ≤ 0 := by
  have h := line_gap t
  simp only [contrast_line]
  unfold gap at h ⊢
  set r := Real.sqrt (a^2 + b^2 + c^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have e : ∀ x y : ℝ, x * r + y * r = (x + y) * r := fun x y => by ring
  rw [e, e, e, ← max_mul_of_nonneg _ _ hr]
  nlinarith [mul_le_mul_of_nonneg_right (sub_nonpos.mp h) hr]

end ClassChebotarev.QuaternionJoin
end

#print axioms ClassChebotarev.QuaternionJoin.mul_pure
#print axioms ClassChebotarev.QuaternionJoin.comm_iff
#print axioms ClassChebotarev.QuaternionJoin.lagrange
#print axioms ClassChebotarev.QuaternionJoin.fee_pos_iff
#print axioms ClassChebotarev.QuaternionJoin.line_gap
#print axioms ClassChebotarev.QuaternionJoin.collinear_gap
