import SquareSector

/-! All logarithmic-derivative moments of the field determinant are sums
over the actual zeros, with analytic multiplicity. None of the assertions
in this file assumes reality or a sign for a squared zero. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Metric Complex Finset Topology

variable (K : Type) [Field K] [NumberField K]

theorem series_two : LocalSeries (D K) (9/4) (fun k => -atTwo K k) := by
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  have h : Germ (D K) (9/4) (atTwo K) := germ_of_entire (entireD K) hn
  filter_upwards [h] with z hz
  simpa only [neg_mul] using hz.neg

theorem projection_nonneg (x : ℂ) : 0 ≤ (atom (D K) (9/4) 0 x).re := by
  have h := atom_majorant K 0 x
  rw [pow_zero,one_mul] at h
  linarith [norm_nonneg (atom (D K) (9/4) 0 x)]

theorem projection_summable : Summable (fun x => (atom (D K) (9/4) 0 x).re) := by
  apply summable_of_sum_le (c:=(atTwo K 0).re+1) (fun x => projection_nonneg K x)
  intro S
  obtain ⟨T,hT,h⟩ := enlarged_sum (entireD K) (nonzero_squared K (by norm_num))
    (small_D K) (series_two K) S one_pos
  apply (sum_le_sum_of_subset_of_nonneg hT (fun x _ _ => projection_nonneg K x)).trans
  have ht := (Complex.re_le_norm _).trans (h 0)
  simp only [Complex.sub_re,Complex.re_sum,Nat.cast_zero,zero_add,one_mul] at ht
  linarith

theorem trace (k : ℕ) :
    HasSum (atom (D K) (9/4) k) (atTwo K k) := by
  apply trace_of_summable (entireD K) (nonzero_squared K (by norm_num))
    (small_D K) (series_two K)
  exact Summable.of_norm_bounded
    (((projection_summable K).mul_left (5/4)).mul_left ((1/2)^k)) (atom_majorant K k)

theorem trace_norm (k : ℕ) :
    ∑' x : ℂ, ‖atom (D K) (9/4) k x‖ ≤ (1/2:ℝ)^k * (5/4 * (atTwo K 0).re) := by
  have h := ((Complex.hasSum_re (trace K 0)).mul_left (5/4)).mul_left ((1/2)^k)
  exact le_of_tendsto_of_tendsto ((trace K k).summable.norm.hasSum) h
    (Eventually.of_forall fun S => Finset.sum_le_sum fun x _ => atom_majorant K k x)

theorem trace_value_bound (k : ℕ) :
    ‖atTwo K k‖ ≤ (1/2:ℝ)^k * (5/4 * (atTwo K 0).re) := by
  have h := trace K k
  calc
    _ = ‖∑' x, atom (D K) (9/4) k x‖ := congrArg norm h.tsum_eq.symm
    _ ≤ _ := (norm_tsum_le_tsum_norm h.summable.norm).trans (trace_norm K k)

theorem order_ne_zero {x : ℂ} (h : D K x = 0) : analyticOrderNatAt (D K) x ≠ 0 := by
  let F : FieldTarget.NonzeroEntireFunction :=
    ⟨D K, entireD K, _, nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)⟩
  exact fun hn => ((F.orderNat_eq_zero_iff x).mp hn) h

theorem first_positive : 0 < (atTwo K 0).re := by
  obtain ⟨x,hx⟩ := (infinite_D K).nonempty
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  have hx' : ((↑((9:ℝ)/4) : ℂ) - x) ≠ 0 := sub_ne_zero.mpr (fun e => hn (e ▸ hx))
  have hp : 0 < ‖atom (D K) (9/4) 0 x‖ := by
    unfold atom node
    exact norm_pos_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (order_ne_zero K hx))
      (pow_ne_zero _ (inv_ne_zero hx')))
  have hs := (trace K 0).summable.norm
  have h := (hp.trans_le (hs.le_tsum x (fun i _ => norm_nonneg _))).trans_le (trace_norm K 0)
  rw [pow_zero,one_mul] at h
  linarith

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.trace
#print axioms FieldTarget.NewtonReview.SquareTest.trace_norm
#print axioms FieldTarget.NewtonReview.SquareTest.first_positive
