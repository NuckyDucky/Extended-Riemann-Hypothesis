import SquareInterpolation

/-! One arithmetic determinant test. Its input consists of derivatives of
the gamma factor times the zeta function, taken strictly in the Euler
half-plane. The rank-one pole term can be annihilated by requiring a
single polynomial value to vanish. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Complex Filter Topology NumberField ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K]

theorem field_of_covers (h : CoversZeros (D K) (9/4) (atTwo K)) :
    DedekindZetaRH K := by
  obtain ⟨y,hy,hy'⟩ := (far_zeros K 0).nonempty
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  intro s hl hr hz
  exact line_of_square (with_anchor_of_covers (entireD K)
    (fun t ht => nonzero_squared K (by linarith)) (germ_of_entire (entireD K) hn)
    h y hy (by simpa using hy') _ (match_zero K s hl hr hz))

theorem below_half {x : ℂ} (hx : D K x = 0) : ‖node (9/4) x‖ < 1/2 := by
  have hp := parabolic K hx
  let z := ((↑((9:ℝ)/4)):ℂ)-x
  have he : z.re = 9/4-x.re := by simp only [z,sub_re,ofReal_re]
  have hn : 2 < ‖z‖ := by linarith [Complex.re_le_norm x, Complex.re_le_norm z]
  change ‖z⁻¹‖ < 1/2
  rw [norm_inv,inv_eq_one_div,div_lt_div_iff₀ (by linarith : 0 < ‖z‖) (by norm_num : (0:ℝ)<2)]
  linarith

theorem field_iff_omit {U : Finset ℝ}
    (hu : ∀ x, D K x = 0 → ∀ u ∈ U, node (9/4) x ≠ (u:ℂ)) :
    DedekindZetaRH K ↔ OmitMinors (9/4) (atTwo K) U :=
  ⟨fun h N p _ => ⟨0,minor_of_field K h N p 0⟩,fun h => field_of_covers K (omit_covers h hu)⟩

theorem minor_adjustment (N : ℕ) (p : ℕ → ℝ) (t : ℕ) :
    minor (9/4) (arithmetic K) N p t =
    minor (9/4) (atTwo K) N p t + ((1/2)^t * (read N p (1/2)).re^2 / 16) *
      (Q (9/4) (atTwo K) N p (t+2) - Q (9/4) (atTwo K) N p (t+1) +
       Q (9/4) (atTwo K) N p t / 4) := by
  simp only [minor,adjustment,pow_add]
  ring

theorem minor_agree (N : ℕ) (p : ℕ → ℝ) (hp : read N p (1/2) = 0) (t : ℕ) :
    minor (9/4) (arithmetic K) N p t = minor (9/4) (atTwo K) N p t := by
  rw [minor_adjustment,hp]
  simp

theorem field_iff_pole : DedekindZetaRH K ↔
    ∀ (N : ℕ) (p : ℕ → ℝ), read N p (1/2) = 0 → ∃ t, 0 ≤ minor (9/4) (arithmetic K) N p t := by
  classical
  have hU : ∀ x, D K x = 0 → ∀ u ∈ ({1/2} : Finset ℝ), node (9/4) x ≠ (u:ℂ) := by
    intro x hx u hu he
    rw [mem_singleton] at hu
    have h := below_half K hx
    rw [he,hu,Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
    exact lt_irrefl _ h
  constructor
  · intro h N p hp
    exact ⟨0,by rw [minor_agree K N p hp]; exact minor_of_field K h N p 0⟩
  · intro h
    apply (field_iff_omit K hU).mpr
    intro N p hp
    have hv : read N p (1/2) = 0 := by simpa using hp (1/2) (mem_singleton_self _)
    obtain ⟨t,ht⟩ := h N p hv
    exact ⟨t,by rwa [← minor_agree K N p hv]⟩

theorem statement_iff_pole : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (p : ℕ → ℝ),
      read N p (1/2) = 0 → ∃ t, 0 ≤ minor (9/4) (arithmetic L) N p t :=
  ⟨fun h L _ _ => (field_iff_pole L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_pole L).mpr (h L))⟩

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.statement_iff_pole
#print axioms FieldTarget.NewtonReview.SquareTest.field_iff_omit
