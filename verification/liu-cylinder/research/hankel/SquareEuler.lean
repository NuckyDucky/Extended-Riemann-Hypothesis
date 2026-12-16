import SquareStrip

/-! The Euler center is available for every field. At this center, a triangle
test on the actual logarithmic derivative gives the finite prime estimates. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Complex NumberField ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient

variable (K : Type) [Field K] [NumberField K]

private theorem inv_gamma (s : ℂ) :
    zetaGammaReciprocal K s = (dedekindGammaFactor K s)⁻¹ := by
  rw [zetaGammaReciprocal, dedekindGammaFactor,
    show -s / 2 = -(s / 2) by ring, Complex.cpow_neg]
  simp only [mul_inv_rev, inv_pow]
  ac_rfl

private theorem clear_pole (r g s x : ℂ) (h : r*g = 1) (hs : s ≠ 1) :
    r * (s * (1-s) * (g * (x/(s-1)))) = -s * x := by
  rw [show r * (s * (1-s) * (g * (x/(s-1)))) =
    (r*g) * ((-s) * ((s-1) * (x/(s-1)))) by ring, h, one_mul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]

theorem completion {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s) :
    (fun s => zetaGammaReciprocal K s * mixedThetaEntireReading K s) =
      fun s => -s * F s := by
  have h₁ := (zetaGammaReciprocal_differentiable K).fun_mul
    (mixedThetaEntireReading_differentiable K)
  have h₂ : Differentiable ℂ (fun s => -s * F s) := differentiable_id.neg.fun_mul hf
  apply (h₁.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (h₂.differentiableOn.analyticOnNhd isOpen_univ) (z₀:=(1/2:ℂ))
  have ho : IsOpen (Complex.re ⁻¹' Set.Ioo (0:ℝ) 1) := isOpen_Ioo.preimage continuous_re
  have h0 : (1/2:ℂ) ∈ Complex.re ⁻¹' Set.Ioo (0:ℝ) 1 := by
    norm_num [Set.mem_Ioo,Complex.div_re]
  filter_upwards [ho.mem_nhds h0] with s hs
  have hne : s ≠ 1 := by
    have hu : s.re < 1 := hs.2
    rintro rfl
    norm_num at hu
  have h := mixedTheta_completion_eq_sub K (PaintBlock.remove_at_one K hf hm) s hs.1 hs.2
  change s * (1-s) * (dedekindGammaFactor K s * (F s / (s-1))) =
    mixedThetaEntireReading K s at h
  rw [← h]
  have hg : zetaGammaReciprocal K s * dedekindGammaFactor K s = 1 := by
    rw [inv_gamma,inv_mul_cancel₀ (dedekindGammaFactor_ne_zero K hs.1)]
  exact clear_pole _ _ _ _ hg hne

theorem nonzero_right {s : ℂ} (hs : 1 ≤ s.re) : mixedThetaEntireReading K s ≠ 0 := by
  obtain ⟨F,hf,hm⟩ := PaintBlock.entire_solution K
  have he := congrFun (completion K hf hm) s
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  intro h
  exact mul_ne_zero (neg_ne_zero.mpr hn) (PrimeEdge.closed_right K hf hm hs)
    (he.symm.trans (by simp [h]))

theorem nonzero_squared {a : ℝ} (ha : 1/4 ≤ a) : D K a ≠ 0 := by
  have hr : 1/2 ≤ Real.sqrt a :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs : 1 ≤ (1/2 + (Real.sqrt a:ℂ)).re := by
    norm_num [Complex.div_re]
    linarith
  have h := nonzero_right K hs
  simp only [factorD,add_sub_cancel_left,← Complex.ofReal_pow,Real.sq_sqrt (show 0 ≤ a by linarith)] at h
  exact h

def atTwo := sequence (D K) (9/4)

theorem field_two (h : Triangles (9/4) (atTwo K)) : DedekindZetaRH K :=
  field_at K (by norm_num : (1:ℝ)/4 ≤ 9/4) (nonzero_squared K (by norm_num)) h

theorem statement_two
    (h : ∀ (L : Type) [Field L] [NumberField L], Triangles (9/4) (atTwo L)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  fun L _ _ => (PaintBlock.entire_iff_field L).mpr (field_two L (h L))

theorem gram_two (h : Triangles (9/4) (atTwo K)) (B : ℕ → ℕ) (j : ℕ) :
    Newton.GramLists K B (Newton.center j) (Newton.radius j) := by
  obtain ⟨F,hf,hm,hz⟩ := (PaintBlock.entire_iff_field K).mpr (field_two K h)
  obtain ⟨ha,hR,_,hu⟩ := Newton.geometry j
  apply (Newton.lists_iff_gram K B ha hR).mp
  apply Newton.lists_of_closed K B hf hm ha hR (by linarith)
  intro s hs h0
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hs
  have hr := (Complex.re_le_norm _).trans hs
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  have hh := hz s (by linarith) h0
  linarith

theorem value_two : atTwo K 0 = logDeriv (mixedThetaEntireReading K) 2 / 3 := by
  have hs := slopeD K (3/2)
  rw [show (1/2:ℂ) + 3/2 = 2 by norm_num, show (3/2:ℂ)^2 = 9/4 by norm_num] at hs
  simp [atTwo,sequence,slope,hs]
  ring

end FieldTarget.NewtonReview.SquareTest
end


#print axioms FieldTarget.NewtonReview.SquareTest.completion
#print axioms FieldTarget.NewtonReview.SquareTest.statement_two
#print axioms FieldTarget.NewtonReview.SquareTest.value_two
#print axioms FieldTarget.NewtonReview.SquareTest.gram_two
