import GreenQuatGuardPair

/-!
# Two nilpotent directions: Nick's cutoff jet and the repainting turn

Nick's `NilpotentCutoff` (tmp/xi-git/verification/liu-cylinder/research/hankel) reads a quadratic form H
along a square-zero direction: H(u + εv) = H(u) + εL with L = H(u+v) − H(u) − H(v), and
min{H(u+v), H(u−v)} = D − |L| with D = H(u) + H(v). `GaugeTurn.gauge_first_order` reads a repainting
along a square-zero direction: q ↦ q + ε[X, q], and for pure readings that ε-part is 2·(X × q).

For pure quaternion readings x, y and H = squared norm:
* `jet_cross`: the cutoff's ε-part is L = 2⟨x, y⟩, the **aligned** part.
* `reflect_min`: min{H(x+y), H(x−y)} = D − |L|. This is NilpotentCutoff's `lower_gap` identity here.
* `aligned_turn_split`: (L/2)² + ‖x × y‖² = ‖x‖²‖y‖². The two nilpotent directions split the product
  exactly (Lagrange). The repainting ε-part is the turn x × y.
* `worse_cost_le`: the cost of the worse orientation satisfies |L| ≤ 2‖x‖‖y‖ (squared form).
* `worse_cost_eq_iff`: equality holds exactly when the turn vanishes. Any turn strictly lowers the cost
  of the worse orientation.

No OpenAI definitions. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.NilpotentJoin

/-- Squared norm of a reading in ℝ³. -/
def H (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2

/-- The cutoff's nilpotent coefficient L = H(x+y) − H(x) − H(y). -/
def L (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) : ℝ := H (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) - H x₁ x₂ x₃ - H y₁ y₂ y₃

theorem jet_cross (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    L x₁ x₂ x₃ y₁ y₂ y₃ = 2 * (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) := by
  unfold L H; ring

theorem reflect_min (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    min (H (x₁ + y₁) (x₂ + y₂) (x₃ + y₃)) (H (x₁ - y₁) (x₂ - y₂) (x₃ - y₃)) =
      H x₁ x₂ x₃ + H y₁ y₂ y₃ - |L x₁ x₂ x₃ y₁ y₂ y₃| := by
  rw [jet_cross]
  have hp : H (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) =
      H x₁ x₂ x₃ + H y₁ y₂ y₃ + 2 * (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) := by unfold H; ring
  have hm : H (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) =
      H x₁ x₂ x₃ + H y₁ y₂ y₃ - 2 * (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) := by unfold H; ring
  rw [hp, hm]
  rcases le_total 0 (2 * (x₁ * y₁ + x₂ * y₂ + x₃ * y₃)) with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]; ring

/-- Lagrange: aligned part (cutoff ε) and turn (repainting ε) split the product of the norms. -/
theorem aligned_turn_split (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    (L x₁ x₂ x₃ y₁ y₂ y₃ / 2) ^ 2 +
      H (x₂ * y₃ - x₃ * y₂) (x₃ * y₁ - x₁ * y₃) (x₁ * y₂ - x₂ * y₁) = H x₁ x₂ x₃ * H y₁ y₂ y₃ := by
  rw [jet_cross]; unfold H; ring

theorem worse_cost_le (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    L x₁ x₂ x₃ y₁ y₂ y₃ ^ 2 ≤ 4 * (H x₁ x₂ x₃ * H y₁ y₂ y₃) := by
  have h := aligned_turn_split x₁ x₂ x₃ y₁ y₂ y₃
  have hn : 0 ≤ H (x₂ * y₃ - x₃ * y₂) (x₃ * y₁ - x₁ * y₃) (x₁ * y₂ - x₂ * y₁) := by unfold H; positivity
  nlinarith

/-- The worse orientation costs the full 2‖x‖‖y‖ exactly when there is no turn. -/
theorem worse_cost_eq_iff (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    L x₁ x₂ x₃ y₁ y₂ y₃ ^ 2 = 4 * (H x₁ x₂ x₃ * H y₁ y₂ y₃) ↔
      (x₂ * y₃ - x₃ * y₂ = 0 ∧ x₃ * y₁ - x₁ * y₃ = 0 ∧ x₁ * y₂ - x₂ * y₁ = 0) := by
  have h := aligned_turn_split x₁ x₂ x₃ y₁ y₂ y₃
  constructor
  · intro he
    have hz : H (x₂ * y₃ - x₃ * y₂) (x₃ * y₁ - x₁ * y₃) (x₁ * y₂ - x₂ * y₁) = 0 := by nlinarith
    unfold H at hz
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x₂ * y₃ - x₃ * y₂), sq_nonneg (x₃ * y₁ - x₁ * y₃),
      sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  · rintro ⟨h1, h2, h3⟩
    have h0 : H 0 0 0 = 0 := by unfold H; ring
    rw [h1, h2, h3, h0, add_zero] at h
    rw [← h]; ring

end ClassChebotarev.NilpotentJoin
end

#print axioms ClassChebotarev.NilpotentJoin.jet_cross
#print axioms ClassChebotarev.NilpotentJoin.reflect_min
#print axioms ClassChebotarev.NilpotentJoin.aligned_turn_split
#print axioms ClassChebotarev.NilpotentJoin.worse_cost_le
#print axioms ClassChebotarev.NilpotentJoin.worse_cost_eq_iff
