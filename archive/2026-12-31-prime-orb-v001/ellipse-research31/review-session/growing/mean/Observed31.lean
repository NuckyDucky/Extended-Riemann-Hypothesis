import Cumulative31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinFilter31 QuartetShiftContinuation

def observedG (e : ℕ → ℂ) (r : ℕ) (q : ℂ) : ℂ :=
  G r q + ∑' k, e k * q^k

theorem G_integrable {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    CircleIntegrable (G r) 0 ρ := by
  have hi (j : ℕ) (hj : j ∈ Finset.range r) : CircleIntegrable (polePiece j) 0 ρ := by
    apply ContinuousOn.circleIntegrable h.1.le
    unfold polePiece
    simp only [div_eq_mul_inv]
    exact continuousOn_const.mul (E31.CircleMean.outside_continuous h.1
      (h.2.1 j (Finset.mem_range.mp hj)))
  have hs := rest_summable r h.1.le h.2.2
  have ht := ContinuousOn.circleIntegrable h.1.le (E31.CircleMean.series_continuous h.1 hs)
  have hG : G r = (∑ j ∈ Finset.range r, polePiece j) +
      (fun q : ℂ => ∑' k, rest r k * q^k) := by
    funext q
    simp only [G,Pi.add_apply,Finset.sum_apply,polePiece]
  rw [hG]
  exact (CircleIntegrable.sum _ hi).add ht

theorem observed_mean {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) (e : ℕ → ℂ)
    (he : Summable (fun k => ‖e k‖ * ρ^k)) :
    Real.circleAverage (observedG e r) 0 ρ = Real.circleAverage (G r) 0 ρ + e 0 := by
  have ht := ContinuousOn.circleIntegrable h.1.le (E31.CircleMean.series_continuous h.1 he)
  unfold observedG
  rw [Real.circleAverage_fun_add (G_integrable h) ht,E31.CircleMean.series h.1 he]

theorem observed_difference {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ)
    (e : ℕ → ℂ) (he : Summable (fun k => ‖e k‖ * σ^k)) :
    Real.circleAverage (observedG e r) 0 ρ -
      Real.circleAverage (observedG e (r+1)) 0 σ = amplitude r := by
  have hi : Summable (fun k => ‖e k‖ * ρ^k) := by
    apply Summable.of_norm_bounded he
    intro k
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg h.1.le k))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.le (annulus_order h g).le k)
      (norm_nonneg _)
  rw [observed_mean h e hi,observed_mean g e he,add_sub_add_right_eq_sub,mean_difference h g]

theorem observed_root {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ)
    (e : ℕ → ℂ) (he : Summable (fun k => ‖e k‖ * σ^k)) :
    (Real.circleAverage (observedG e r) 0 ρ -
      Real.circleAverage (observedG e (r+1)) 0 σ)^(-2:ℤ) = upper r := by
  rw [observed_difference h g e he,amplitude_root]

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.G_integrable
#print axioms SuperZeta.UnitGrid31.observed_mean
#print axioms SuperZeta.UnitGrid31.observed_difference
#print axioms SuperZeta.UnitGrid31.observed_root
