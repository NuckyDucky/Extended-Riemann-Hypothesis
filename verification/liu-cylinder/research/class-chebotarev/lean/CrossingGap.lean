import GreenQuatGuardPair

/-!
# When the recorded readout gives a strict four-point gap

`GaugeTurn` and `QuaternionJoin` show when there is **no** strict gap: commuting or collinear readings,
a coincident pair (class readings), and independent per-prime repainting. This file supplies the
matching positive statement in any real inner-product space. That includes the Super Zeta D-plane ℂ
and the quaternions ℍ ≅ ℝ⁴ where the corner words live.

* `crossing_gap_pos`: suppose the segments x₀x₂ and x₁x₃ cross at a point P strictly inside both, and
  P is not on a line through x₀ with x₁ or with x₃ (the non-degeneracy hypotheses `h01`, `h03`).
  Then d₀₂ + d₁₃ > max(d₀₁ + d₂₃, d₀₃ + d₁₂), so the gap is strictly positive.
* `crossing_gap_nonneg`: without the non-degeneracy hypotheses the gap is still ≥ 0.

Together with `GaugeTurn.zero_pair_gap` and `QuaternionJoin.collinear_gap`, this answers the
four-point question: the cylinder gives a strict gap exactly through readouts that place four readings
as a genuine crossing quadrilateral in the recorded plane or space.

No OpenAI definitions. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.CrossingGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gap (d : Fin 4 → Fin 4 → ℝ) : ℝ := d 0 2 + d 1 3 - max (d 0 1 + d 2 3) (d 0 3 + d 1 2)

def dist4 (x : Fin 4 → E) : Fin 4 → Fin 4 → ℝ := fun i j => ‖x i - x j‖

theorem seg_split (a b : E) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖a - ((1 - s) • a + s • b)‖ + ‖((1 - s) • a + s • b) - b‖ = ‖a - b‖ := by
  have e1 : a - ((1 - s) • a + s • b) = s • (a - b) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  have e2 : ((1 - s) • a + s • b) - b = (1 - s) • (a - b) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rw [e1, e2, norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith),
    ← add_mul, add_sub_cancel, one_mul]

theorem crossing_gap_nonneg (x : Fin 4 → E) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : (1 - s) • x 0 + s • x 2 = (1 - t) • x 1 + t • x 3) : 0 ≤ gap (dist4 x) := by
  set P := (1 - s) • x 0 + s • x 2 with hPdef
  have d02 := seg_split (x 0) (x 2) hs0 hs1
  have d13 := seg_split (x 1) (x 3) ht0 ht1
  rw [← hPdef] at d02
  rw [← hP] at d13
  have t01 := norm_sub_le_norm_sub_add_norm_sub (x 0) P (x 1)
  have t23 := norm_sub_le_norm_sub_add_norm_sub (x 2) P (x 3)
  have t03 := norm_sub_le_norm_sub_add_norm_sub (x 0) P (x 3)
  have t12 := norm_sub_le_norm_sub_add_norm_sub (x 1) P (x 2)
  have n1 : ‖P - x 1‖ = ‖x 1 - P‖ := norm_sub_rev _ _
  have n2 : ‖x 2 - P‖ = ‖P - x 2‖ := norm_sub_rev _ _
  have n3 : ‖P - x 3‖ = ‖x 3 - P‖ := norm_sub_rev _ _
  unfold gap dist4
  rw [sub_nonneg, max_le_iff]
  constructor <;> linarith

theorem crossing_gap_pos (x : Fin 4 → E) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : (1 - s) • x 0 + s • x 2 = (1 - t) • x 1 + t • x 3)
    (h01 : ¬ SameRay ℝ (x 0 - ((1 - s) • x 0 + s • x 2)) (((1 - s) • x 0 + s • x 2) - x 1))
    (h03 : ¬ SameRay ℝ (x 0 - ((1 - s) • x 0 + s • x 2)) (((1 - s) • x 0 + s • x 2) - x 3)) :
    0 < gap (dist4 x) := by
  set P := (1 - s) • x 0 + s • x 2 with hPdef
  have d02 := seg_split (x 0) (x 2) hs0 hs1
  have d13 := seg_split (x 1) (x 3) ht0 ht1
  rw [← hPdef] at d02
  rw [← hP] at d13
  have s01 : ‖x 0 - x 1‖ < ‖x 0 - P‖ + ‖P - x 1‖ := by
    have := norm_add_lt_of_not_sameRay h01
    simpa [sub_add_sub_cancel] using this
  have s03 : ‖x 0 - x 3‖ < ‖x 0 - P‖ + ‖P - x 3‖ := by
    have := norm_add_lt_of_not_sameRay h03
    simpa [sub_add_sub_cancel] using this
  have t23 := norm_sub_le_norm_sub_add_norm_sub (x 2) P (x 3)
  have t12 := norm_sub_le_norm_sub_add_norm_sub (x 1) P (x 2)
  have n1 : ‖P - x 1‖ = ‖x 1 - P‖ := norm_sub_rev _ _
  have n2 : ‖x 2 - P‖ = ‖P - x 2‖ := norm_sub_rev _ _
  have n3 : ‖P - x 3‖ = ‖x 3 - P‖ := norm_sub_rev _ _
  unfold gap dist4
  rw [sub_pos, max_lt_iff]
  constructor <;> linarith

/-! ## The choice-free level: class addresses

The cylinder's class addresses are the character-table columns. The paper's twelve-class Gram identity
is column orthogonality, so distinct classes g, h sit at distance √(|C(g)| + |C(h)|).
(`numerics/class_address_gap.py` confirms this for C₄, S₃, Q₈, D₄, A₄ and S₄.) -/

/-- Strict concavity of √ for equal sums: the more balanced pair has the larger root sum. -/
theorem sqrt_balance {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hsum : p + q = r + s) (hprod : r * s < p * q) :
    Real.sqrt r + Real.sqrt s < Real.sqrt p + Real.sqrt q := by
  have e1 : (Real.sqrt r + Real.sqrt s) ^ 2 = r + s + 2 * Real.sqrt (r * s) := by
    rw [add_sq, Real.sq_sqrt hr, Real.sq_sqrt hs, Real.sqrt_mul hr]; ring
  have e2 : (Real.sqrt p + Real.sqrt q) ^ 2 = p + q + 2 * Real.sqrt (p * q) := by
    rw [add_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sqrt_mul hp]; ring
  have h3 : Real.sqrt (r * s) < Real.sqrt (p * q) :=
    Real.sqrt_lt_sqrt (mul_nonneg hr hs) hprod
  have hpos : 0 ≤ Real.sqrt p + Real.sqrt q := by positivity
  by_contra hc
  push_neg at hc
  have := pow_le_pow_left₀ hpos hc 2
  rw [e1, e2] at this
  linarith

/-- Class-address distances `√(c i + c j)`, with no recorded choice. -/
def classDist (c : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := fun i j => Real.sqrt (c i + c j)

/-- **Choice-free strict gap.** Label four classes with centralizer orders a < b ≤ c < d as
x₀ = a, x₁ = b, x₂ = d, x₃ = c, so the diagonals pair a with d and b with c. The class-address gap is
then strictly positive. S₄ has 3 < 4 ≤ 4 < 24. S₃ has only three classes, and Q₈, D₄, A₄ and C₄ have
no such four. -/
theorem class_address_gap_pos {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    0 < gap (classDist ![a, b, d, c]) := by
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  have hd : 0 ≤ d := by linarith
  unfold gap classDist
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [sub_pos, max_lt_iff]
  constructor
  · -- (a+b, d+c) is less balanced than (a+d, b+c)
    have := sqrt_balance (p := a + d) (q := b + c) (r := a + b) (s := d + c)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring) (by nlinarith)
    linarith
  · -- (a+c, b+d) is less balanced than (a+d, b+c)
    have := sqrt_balance (p := a + d) (q := b + c) (r := a + c) (s := b + d)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring) (by nlinarith)
    have e : Real.sqrt (b + d) = Real.sqrt (d + b) := by rw [add_comm]
    have e2 : Real.sqrt (a + c) = Real.sqrt (a + c) := rfl
    linarith [e]

/-! ## Where the class-address metric stands relative to Liu's admissible valuations

Quantum-functional-type valuations (entropy weights θ on positions) have pair distance θ_u + θ_v, a
**star metric**. Star metrics have gap exactly 0 (`FourPointGap.star_gap`; reproved here as `star_gap'`).
So a metric with a strict gap is not a star metric on those four points. -/

theorem star_gap' (θ : Fin 4 → ℝ) : gap (fun u v => θ u + θ v) = 0 := by
  unfold gap
  have : θ 0 + θ 1 + (θ 2 + θ 3) = θ 0 + θ 3 + (θ 1 + θ 2) := by ring
  rw [this, max_self]; ring

/-- Only the six off-diagonal distances enter the gap. -/
theorem gap_congr {d d' : Fin 4 → Fin 4 → ℝ}
    (h02 : d 0 2 = d' 0 2) (h13 : d 1 3 = d' 1 3) (h01 : d 0 1 = d' 0 1) (h23 : d 2 3 = d' 2 3)
    (h03 : d 0 3 = d' 0 3) (h12 : d 1 2 = d' 1 2) : gap d = gap d' := by
  unfold gap
  rw [h02, h13, h01, h23, h03, h12]

/-- **The class-address metric is not a star metric.** Under the centralizer pattern a < b ≤ c < d, no
weights θ reproduce the class-address distances, so it lies outside the quantum-functional family. -/
theorem class_address_not_star {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ¬ ∃ θ : Fin 4 → ℝ, ∀ i j : Fin 4, i ≠ j → classDist ![a, b, d, c] i j = θ i + θ j := by
  rintro ⟨θ, hθ⟩
  have h1 := class_address_gap_pos ha hab hbc hcd
  have hg : gap (classDist ![a, b, d, c]) = gap (fun u v => θ u + θ v) :=
    gap_congr (hθ 0 2 (Fin.ne_of_val_ne (by norm_num))) (hθ 1 3 (Fin.ne_of_val_ne (by norm_num)))
      (hθ 0 1 (Fin.ne_of_val_ne (by norm_num))) (hθ 2 3 (Fin.ne_of_val_ne (by norm_num)))
      (hθ 0 3 (Fin.ne_of_val_ne (by norm_num))) (hθ 1 2 (Fin.ne_of_val_ne (by norm_num)))
  rw [hg, star_gap'] at h1
  exact lt_irrefl 0 h1

end ClassChebotarev.CrossingGap
end

#print axioms ClassChebotarev.CrossingGap.seg_split
#print axioms ClassChebotarev.CrossingGap.crossing_gap_nonneg
#print axioms ClassChebotarev.CrossingGap.crossing_gap_pos
#print axioms ClassChebotarev.CrossingGap.sqrt_balance
#print axioms ClassChebotarev.CrossingGap.class_address_gap_pos
#print axioms ClassChebotarev.CrossingGap.star_gap'
#print axioms ClassChebotarev.CrossingGap.gap_congr
#print axioms ClassChebotarev.CrossingGap.class_address_not_star
