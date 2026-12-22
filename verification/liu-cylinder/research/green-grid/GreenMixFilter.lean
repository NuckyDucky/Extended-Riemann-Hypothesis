import GreenMixBasic

/-! A causal positive filter cancels any finite set of nonreal poles
strictly to the right of the inherited one. -/
noncomputable section
namespace GreenMix
open Complex Filter Set
open scoped Topology

theorem Delay.entire {A : ℂ → ℂ} (h : Delay A) : Differentiable ℂ A := by
  induction h with
  | one => exact differentiable_const _
  | step h hc ht ih => fun_prop

theorem Delay.positive {A : ℂ → ℂ} (h : Delay A) {z : ℂ} (hz : z.im = 0) :
    0 < (A z).re ∧ (A z).im = 0 := by
  induction h with
  | one => simp
  | @step A _ c t hc _ ih =>
    have he : (-(t:ℂ) * z) = ((-t * z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hz]
    dsimp only
    rw [he,← Complex.ofReal_exp]
    simp only [add_re,add_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im,ih.2,
      mul_zero,zero_mul,add_zero,sub_zero]
    exact ⟨mul_pos (by positivity) ih.1,trivial⟩

private theorem atom {p z : ℂ} (hp : p.im ≠ 0) (hz : z.re < p.re) :
    ∃ c t : ℝ, 0 ≤ c ∧ 0 ≤ t ∧ 1 + (c:ℂ) * cexp (-(t:ℂ)*p) = 0 ∧
      1 + (c:ℂ) * cexp (-(t:ℂ)*z) ≠ 0 := by
  let t := Real.pi / |p.im|
  have ht : 0 < t := div_pos Real.pi_pos (abs_pos.mpr hp)
  refine ⟨Real.exp (t*p.re),t,(Real.exp_pos _).le,ht.le,?_,?_⟩
  · rw [Complex.ofReal_exp,← Complex.exp_add]
    rcases lt_or_gt_of_ne hp with hn|hn
    · have he : t*p.im = -Real.pi := by
        dsimp [t]; rw [abs_of_neg hn]; field_simp
      have he' : ((t*p.re:ℝ):ℂ) + -(t:ℂ)*p = (Real.pi:ℂ)*I := by
        apply Complex.ext <;> simp
        linarith
      rw [he',Complex.exp_pi_mul_I,add_neg_cancel]
    · have he : t*p.im = Real.pi := by
        dsimp [t]; rw [abs_of_pos hn]; field_simp
      have he' : ((t*p.re:ℝ):ℂ) + -(t:ℂ)*p = -((Real.pi:ℂ)*I) := by
        apply Complex.ext <;> simp
        linarith
      rw [he',Complex.exp_neg,Complex.exp_pi_mul_I]; norm_num
  · intro he
    have eq := congrArg norm (eq_neg_of_add_eq_zero_right he)
    rw [Complex.ofReal_exp,← Complex.exp_add,Complex.norm_exp,norm_neg,norm_one] at eq
    rw [← Real.exp_zero] at eq
    have hh := Real.exp_injective eq
    simp only [add_re,ofReal_re,mul_re,neg_re,neg_im,ofReal_im,neg_zero,zero_mul,sub_zero] at hh
    nlinarith only [hh,mul_lt_mul_of_pos_left hz ht]

theorem cancel_set {z : ℂ} (S : Set ℂ) (hs : S.Finite)
    (he : ∀ p ∈ S, p.im ≠ 0 ∧ z.re < p.re) :
    ∃ A : ℂ → ℂ, Delay A ∧ A z ≠ 0 ∧ ∀ p ∈ S, A p = 0 := by
  classical
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨_,Delay.one,one_ne_zero,by simp⟩
  | @insert p S _ _ ih =>
    obtain ⟨A,hA,hz,h⟩ := ih (fun q hq => he q (mem_insert_of_mem _ hq))
    obtain ⟨hp,hr⟩ := he p (mem_insert _ _)
    obtain ⟨c,t,hc,ht,hp,hz'⟩ := atom hp hr
    refine ⟨_,Delay.step hA hc ht,mul_ne_zero hz' hz,fun q hq => ?_⟩
    rcases mem_insert_iff.mp hq with rfl|hq
    · rw [hp,zero_mul]
    · rw [h q hq,mul_zero]

#print axioms Delay.positive
#print axioms cancel_set
end GreenMix
