import SquareInfinite
import SquarePartial

/-! Geometry before any sign hypothesis. A zero of D has the form u²
with -1/2 < Re u < 1/2. This parabolic restriction supplies positive
real projections and absolute convergence at the real Euler center. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Metric Complex Finset Topology

variable (K : Type) [Field K] [NumberField K]

theorem parabolic {x : ℂ} (hx : D K x = 0) : ‖x‖ + x.re < 1/2 := by
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have upper (v : ℂ) (hv : v^2 = u^2) : v.re < 1/2 := by
    by_contra! hn
    have hs : 1 ≤ (1/2+v).re := by norm_num; linarith
    apply nonzero_right K hs
    rw [factorD]
    change D K ((1/2+v-1/2)^2) = 0
    rw [add_sub_cancel_left,hv,hx]
  have hh := upper u rfl
  have hl := upper (-u) (by ring)
  rw [neg_re] at hl
  rw [norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,mul_re]
  nlinarith [mul_pos (sub_pos.mpr hh) (sub_pos.mpr hl)]

/-- The existence input can even be met beyond any prescribed left cutoff.
This region still permits nonreal squared zeros. -/
theorem far_zeros (B : ℝ) : Set.Infinite {x | D K x = 0 ∧ x.re < -B} := by
  intro hf
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr (entireD K)
  let U := closedBall (0:ℂ) (B+1)
  have hc : (D K) ⁻¹' ({0}ᶜ : Set ℂ) ∈ codiscreteWithin U :=
    codiscreteWithin_mono (Set.subset_univ _) (ha.preimage_zero_mem_codiscrete hn)
  have hfin := (isCompact_closedBall (0:ℂ) (B+1)).finite_sdiff_of_mem_codiscreteWithin hc
  apply infinite_D K
  apply (hf.union hfin).subset
  intro x hx
  change D K x = 0 at hx
  by_cases h : x.re < -B
  · exact Or.inl ⟨hx,h⟩
  · right
    have h1 : ‖x‖ ≤ B+1 := by linarith [parabolic K hx]
    simp [mem_closedBall,hx,h1]

theorem node_sector {x : ℂ} (hx : D K x = 0) :
    ‖node (9/4) x‖ ≤ 1/2 ∧ ‖node (9/4) x‖ ≤ 5/4*(node (9/4) x).re := by
  let a : ℝ := 9/4
  let z := (a:ℂ)-x
  have hp := parabolic K hx
  have he : z.re = 9/4-x.re := by simp only [z,a,sub_re,ofReal_re]
  have hs : 2 < z.re := by linarith [Complex.re_le_norm x]
  have hn : 2 < ‖z‖ := hs.trans_le (Complex.re_le_norm z)
  have hu : ‖z‖ ≤ 5/4*z.re := by
    have hb : ‖z‖ ≤ 9/4+‖x‖ := by
      simpa only [Complex.norm_of_nonneg (by norm_num : 0 ≤ a)] using norm_sub_le (a:ℂ) x
    linarith
  change ‖z⁻¹‖ ≤ 1/2 ∧ ‖z⁻¹‖ ≤ 5/4*(z⁻¹).re
  have hz : 0 < ‖z‖ := by linarith
  rw [norm_inv,Complex.inv_re,← Complex.sq_norm]
  constructor
  · rw [inv_eq_one_div,div_le_div_iff₀ hz (by norm_num : (0:ℝ)<2)]
    linarith
  · rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hz),pow_two,← mul_assoc,
      inv_mul_cancel₀ hz.ne',one_mul]
    exact hu

theorem atom_majorant (k : ℕ) (x : ℂ) :
    ‖atom (D K) (9/4) k x‖ ≤
      ((1:ℝ)/2)^k * (5/4 * (atom (D K) (9/4) 0 x).re) := by
  by_cases hx : D K x = 0
  · obtain ⟨hu,hv⟩ := node_sector K hx
    let m := analyticOrderNatAt (D K) x
    let q := node (9/4) x
    change ‖(m:ℂ) * q^(k+1)‖ ≤ _ * (5/4*((m:ℂ)*q^(0+1)).re)
    rw [pow_succ,norm_mul,norm_mul,norm_pow,norm_natCast,zero_add,pow_one]
    simp only [Complex.mul_re, natCast_re,natCast_im,zero_mul,sub_zero]
    calc
      _ ≤ (m:ℝ)*(((1:ℝ)/2)^k*(5/4*q.re)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hu k) hv (norm_nonneg _) (by positivity))
          (Nat.cast_nonneg _)
      _ = _ := by ring
  · simp [atom_zero (entireD K) hx]

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.parabolic
#print axioms FieldTarget.NewtonReview.SquareTest.far_zeros
#print axioms FieldTarget.NewtonReview.SquareTest.atom_majorant
