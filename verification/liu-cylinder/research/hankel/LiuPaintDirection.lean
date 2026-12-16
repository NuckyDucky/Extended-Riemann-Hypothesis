import LiuPaintMotion

/-! The three centered cyclic comparisons are the three directional derivatives
of one tilted squared length, up to the same positive factor on the strip. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion
open PrimeHorn.InnerPaint.Opening AreaReview.Scale StripCover
open scoped ComplexConjugate

def gap (x y : Row) (i : Fin 3) : ℝ :=
  matched x (fun k => y (k+i)) - independent x y

def ray : Fin 3 → ℂ :=
  ![1,⟨-1/2,Real.sqrt 3/2⟩,⟨-1/2,-Real.sqrt 3/2⟩]

theorem balance (x y : Row) : ∑ i, gap x y i = 0 := by
  rw [show (∑ i, gap x y i) =
    (∑ i : Fin 3, matched x (fun k => y (k+i))) - 3*independent x y by
      simp only [gap,Fin.sum_univ_three]; ring]
  rw [three_rotations]
  ring

theorem signed_turn (x y : Row) : gap x y 1 - gap x y 2 = pair D x y / 3 := by
  norm_num [gap,matched,pair,act,D,Fin.sum_univ_three]
  ring

theorem three_gaps (z u : ℂ) (i : Fin 3) :
    gap (positive z) (positive u) i = 2 * (ray i * (conj z * u)).re := by
  have ha := difference (positive z) (positive u)
  have hb := signed_turn (positive z) (positive u)
  have hc := balance (positive z) (positive u)
  have hz : gap (positive z) (positive u) 0 =
      matched (positive z) (positive u) - independent (positive z) (positive u) := by
    simp only [gap,add_zero]
  rw [← hz] at ha
  unfold positive at *
  rw [PaintBlock.radial] at ha
  rw [PaintBlock.angular] at hb
  rw [Fin.sum_univ_three] at hc
  fin_cases i
  · change gap (probe ‖z‖ z) (probe ‖u‖ u) 0 = 2 * ((1:ℂ) * (conj z * u)).re
    rw [one_mul]; linarith only [ha]
  · change _ = 2 * ((⟨-1/2,Real.sqrt 3/2⟩:ℂ) * (conj z * u)).re
    rw [Complex.mul_re]; dsimp; linarith only [ha,hb,hc]
  · change _ = 2 * ((⟨-1/2,-Real.sqrt 3/2⟩:ℂ) * (conj z * u)).re
    rw [Complex.mul_re]; dsimp; linarith only [ha,hb,hc]

theorem squared_gaps (z u : ℂ) :
    ∑ i, gap (positive z) (positive u) i ^ 2 = 6 * ‖conj z * u‖^2 := by
  simp only [three_gaps,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]
  generalize conj z * u = v
  norm_num [ray,Complex.mul_re]
  linear_combination 2*v.im^2 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

/-- A step t along v starting at the anchor w. -/
def lengthSq (P : ℂ → ℂ) (w v : ℂ) (C t : ℝ) : ℝ :=
  ‖Complex.exp ((C:ℂ) * ((t:ℂ) * v)) * P (w+(t:ℂ)*v)‖^2

theorem length_derivative {P : ℂ → ℂ} {w : ℂ} (hp : DifferentiableAt ℂ P w)
    (v : ℂ) (C : ℝ) :
    deriv (lengthSq P w v C) 0 = 2 * (v * (conj (P w) * (deriv P w + (C:ℂ)*P w))).re := by
  have hP : HasDerivAt (fun t : ℂ => P (w+t*v)) (deriv P w*v) ((0:ℝ):ℂ) := by
    have hw : HasDerivAt (fun t : ℂ => w+t*v) v ((0:ℝ):ℂ) := by
      simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const v).const_add w)
    have hd : HasDerivAt P (deriv P w) (w+((0:ℝ):ℂ)*v) := by
      simpa using hp.hasDerivAt
    exact hd.comp (h := fun t : ℂ => w+t*v) ((0:ℝ):ℂ) hw
  have he := (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const v).const_mul (C:ℂ)).cexp
  have hd := (he.fun_mul hP).comp_ofReal.norm_sq.deriv
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply'] at hd
  unfold lengthSq
  rw [hd]
  simp only [Complex.ofReal_zero,zero_mul,mul_zero,add_zero,Complex.exp_zero,one_mul,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,RCLike.re_to_complex]
  ring

variable (K : Type) [Field K] [NumberField K]

theorem directions (j : ℕ) (w : ℂ) (C : ℝ) (i : Fin 3) :
    gap (leftRow K j w) (rightRow K j w C) i =
      ‖w-1/2‖^2 * deriv (lengthSq (paired K j) w (ray i) C) 0 := by
  unfold leftRow rightRow
  rw [three_gaps, weighted_eq, length_derivative (paired_diff K j w)]
  change 2 * (ray i * (conj ((w-1/2)*paired K j w) *
    ((w-1/2) * deriv (paired K j) w + (C:ℂ)*((w-1/2)*paired K j w)))).re = _
  generalize w-1/2 = a
  have key (b p d : ℂ) :
      b * (conj (a*p) * (a*d + (C:ℂ)*(a*p))) =
      (Complex.normSq a:ℂ) * (b * (conj p * (d + (C:ℂ)*p))) := by
    rw [map_mul,Complex.normSq_eq_conj_mul_self]
    ring
  rw [key,Complex.re_ofReal_mul,Complex.sq_norm]
  ring

end FieldTarget.PaintBlock.Motion
end
#print axioms FieldTarget.PaintBlock.Motion.directions
#print axioms FieldTarget.PaintBlock.Motion.squared_gaps
