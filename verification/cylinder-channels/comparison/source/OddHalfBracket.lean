import OddRelative

/-!
# An explicit truncation interval at the half-pole

Once I pair before summing, every deficit is positive. After the first
N levels, the remaining deficit is bounded by a telescoping series.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Filter Topology Finset
open scoped ComplexConjugate
noncomputable section

def deficit (n : ℕ) : ℝ :=
  let t := levelHeight n
  2 * ((position n)⁻¹ - x t / ((x t)^2+t^2))

def halfApprox (N : ℕ) : ℝ := dottie⁻¹ - ∑ n ∈ range N, deficit n

def tailConstant : ℝ := (Real.pi + 4) / Real.pi^2

theorem reciprocal_pair (n : ℕ) :
    residual n (1/2) = (-(deficit n):ℝ) := by
  have h := level_coordinates n
  have hp : 0 < position n := by linarith [h.1,Nat.cast_nonneg (α:=ℝ) n]
  have hx : 0 < (u (levelHeight n)).re := hp.trans_le h.2.1
  have hc : 0 < (conj (u (levelHeight n))).re := hx
  have he : base n = (position n : ℂ)^2 := by simp [base,Reference.eigenvalue,position]
  rw [residual,he,node,map_pow,one_div,Complex.cpow_neg,Complex.cpow_neg,Complex.cpow_neg,
    Complex.sq_cpow_two_inv hx,Complex.sq_cpow_two_inv hc,
    Complex.sq_cpow_two_inv (by exact hp),← Complex.conj_inv,Complex.add_conj,Complex.inv_re]
  simp only [Complex.normSq_apply,u,deficit]
  push_cast
  ring

theorem real_half : realTerm (1/2) = (dottie⁻¹:ℝ) := by
  unfold realTerm
  rw [Complex.ofReal_pow,one_div,Complex.cpow_neg,Complex.sq_cpow_two_inv
    (by exact dottie_spec.1.1),Complex.ofReal_inv]

theorem deficit_sum : HasSum deficit (dottie⁻¹ - (Reference.entireCorrection 1 (1/2)).re) := by
  have h := (Complex.hasSum_re at_half).neg
  simpa only [reciprocal_pair,Complex.ofReal_re,real_half,Complex.sub_re,neg_neg,neg_sub] using h

private theorem bounds {r X t : ℝ} (hr : 0 < r) (hx : r ≤ X) (ht : 0 < t)
    (hd : X ≤ r + Real.pi/2) (hs : t^2 ≤ 2*X) :
    0 < 2 * (r⁻¹-X/(X^2+t^2)) ∧
      2 * (r⁻¹-X/(X^2+t^2)) ≤ (Real.pi+4)/r^2 := by
  have hX := hr.trans_le hx
  have hp : 0 < X^2+t^2 := by positivity
  have he : 2*(r⁻¹-X/(X^2+t^2)) = (2*((X-r)*X + t^2))/(r*(X^2+t^2)) := by
    field_simp
    ring
  rw [he]
  constructor
  · have hd' := sub_nonneg.mpr hx
    positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ : 2*((X-r)*X + t^2) ≤ (Real.pi+4)*X := by nlinarith
    apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg r)).trans
    calc
      _ = (Real.pi+4)*r*(r*X) := by ring
      _ ≤ (Real.pi+4)*r*(X^2+t^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg t]
      _ = _ := by ring

theorem deficit_bounds (n : ℕ) :
    0 < deficit n ∧ deficit n ≤ (Real.pi+4)/(position n)^2 := by
  have h := level_coordinates n
  have hp : 0 < position n := by linarith [h.1,Nat.cast_nonneg (α:=ℝ) n]
  have ht := (levelHeight_spec n).1
  apply bounds hp h.2.1 ht _ (height_bound ht)
  have he := (levelHeight_spec n).2
  change 2*(θ (levelHeight n)+x (levelHeight n))-Real.pi = _ at he
  have hθ : Real.pi/2 ≤ θ (levelHeight n) :=
    Real.pi_div_two_le_arccos.mpr (neg_nonpos.mpr
      (div_nonneg ht.le (Real.sinh_pos_iff.mpr ht).le))
  unfold position
  linarith

theorem telescoping_bound {n : ℕ} (hn : 0 < n) :
    deficit n ≤ tailConstant / n - tailConstant / ((n:ℝ)+1) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (deficit_bounds n).2.trans
  rw [show tailConstant / n - tailConstant / ((n:ℝ)+1) =
      (Real.pi+4)/(Real.pi^2*((n:ℝ)*((n:ℝ)+1))) by
        unfold tailConstant
        field_simp
        ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  unfold position
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem half_bracket {N : ℕ} (hN : 0 < N) :
    halfApprox N - tailConstant / N ≤ (Reference.entireCorrection 1 (1/2)).re ∧
    (Reference.entireCorrection 1 (1/2)).re ≤ halfApprox N := by
  let J := (Reference.entireCorrection 1 (1/2)).re
  have ht : HasSum (fun n => deficit (n+N)) (halfApprox N - J) := by
    rw [hasSum_nat_add_iff]
    convert deficit_sum using 1
    unfold J halfApprox
    ring
  have hlo : 0 ≤ halfApprox N - J :=
    ge_of_tendsto ht.tendsto_sum_nat (Eventually.of_forall fun k =>
      sum_nonneg fun n _ => (deficit_bounds _).1.le)
  have hu : halfApprox N - J ≤ tailConstant / N := by
    apply le_of_tendsto ht.tendsto_sum_nat
    refine Eventually.of_forall fun k => ?_
    calc
      _ ≤ ∑ n ∈ range k, (tailConstant / ((n+N:ℕ):ℝ) -
          tailConstant / ((n+1+N:ℕ):ℝ)) := by
        apply sum_le_sum
        intro n _
        simpa only [Nat.add_right_comm n 1 N,Nat.cast_succ] using
          (telescoping_bound (n:=n+N) (by omega))
      _ = tailConstant / ((0+N:ℕ):ℝ) - tailConstant / ((k+N:ℕ):ℝ) :=
        sum_range_sub' (fun j => tailConstant / ((j+N:ℕ):ℝ)) k
      _ ≤ _ := by
        rw [zero_add]
        exact sub_le_self _ (by unfold tailConstant; positivity)
  change halfApprox N - tailConstant / N ≤ J ∧ J ≤ halfApprox N
  constructor <;> linarith

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.reciprocal_pair
#print axioms SuperZeta.RelativeSeries.real_half
#print axioms SuperZeta.RelativeSeries.deficit_sum
#print axioms SuperZeta.RelativeSeries.deficit_bounds
#print axioms SuperZeta.RelativeSeries.telescoping_bound
#print axioms SuperZeta.RelativeSeries.half_bracket
