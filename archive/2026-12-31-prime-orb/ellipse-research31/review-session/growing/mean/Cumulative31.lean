import Annulus31
import CircleMean31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinRootPeeling MellinFilter31 QuartetShiftContinuation

def polePiece (j : ℕ) (q : ℂ) := amplitude j / (1-q*node 1 j)

theorem mean_G {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage (G r) 0 ρ = rest r 0 := by
  have hi (j : ℕ) (hj : j ∈ Finset.range r) : CircleIntegrable (polePiece j) 0 ρ := by
    apply ContinuousOn.circleIntegrable h.1.le
    unfold polePiece
    simp only [div_eq_mul_inv]
    exact continuousOn_const.mul (E31.CircleMean.outside_continuous h.1
      (h.2.1 j (Finset.mem_range.mp hj)))
  have hm (j : ℕ) (hj : j ∈ Finset.range r) : Real.circleAverage (polePiece j) 0 ρ = 0 := by
    have he : polePiece j = fun q : ℂ => amplitude j • (1-q*node 1 j)⁻¹ := by
      funext q
      simp [polePiece,div_eq_mul_inv]
    rw [he, Real.circleAverage_fun_smul, E31.CircleMean.outside h.1
      (h.2.1 j (Finset.mem_range.mp hj)),smul_zero]
  have hs := rest_summable r h.1.le h.2.2
  have ht := ContinuousOn.circleIntegrable h.1.le (E31.CircleMean.series_continuous h.1 hs)
  have hG : G r = (∑ j ∈ Finset.range r, polePiece j) +
      (fun q : ℂ => ∑' k, rest r k * q^k) := by
    funext q
    simp only [G,Pi.add_apply,Finset.sum_apply,polePiece]
  rw [hG,Real.circleAverage_add (CircleIntegrable.sum _ hi) ht,Real.circleAverage_sum hi,
    Finset.sum_eq_zero hm,zero_add,E31.CircleMean.series h.1 hs]

theorem cumulative {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    data 0 - Real.circleAverage (G r) 0 ρ = ∑ j ∈ Finset.range r, amplitude j := by
  rw [mean_G h]
  simp [data,sample,rest,MellinRootPeeling.residual,amplitude]

theorem mean_difference {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    Real.circleAverage (G r) 0 ρ - Real.circleAverage (G (r+1)) 0 σ = amplitude r := by
  have ha := cumulative h
  have hb := cumulative g
  rw [Finset.sum_range_succ] at hb
  linear_combination hb - ha

theorem mean_root {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    (Real.circleAverage (G r) 0 ρ - Real.circleAverage (G (r+1)) 0 σ)^(-2:ℤ) =
      upper r := by
  rw [mean_difference h g,amplitude_root]

theorem two_circles (r : ℕ) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ Annulus r ρ ∧ Annulus (r+1) σ ∧
    (Real.circleAverage (G r) 0 ρ - Real.circleAverage (G (r+1)) 0 σ)^(-2:ℤ) =
      upper r := by
  obtain ⟨ρ,h⟩ := annulus_exists r
  obtain ⟨σ,g⟩ := annulus_exists (r+1)
  exact ⟨ρ,σ,h.1,annulus_order h g,h,g,mean_root h g⟩

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.mean_G
#print axioms SuperZeta.UnitGrid31.cumulative
#print axioms SuperZeta.UnitGrid31.mean_difference
#print axioms SuperZeta.UnitGrid31.mean_root
#print axioms SuperZeta.UnitGrid31.two_circles
