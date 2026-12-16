import LiuAverageSeries

/-!
A bounded rectangle suffices for one exponential rate.
The high-frequency part stays on the original line of convergence.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open MeasureTheory Real Filter
open Complex hiding exp log

def rectangle (r a H : ℝ) : Set ℂ :=
  Complex.reProdIm (Set.Icc (-r) a) (Set.Icc (-H) H)

theorem point_rect {r a H x t : ℝ} (hx : x ∈ Set.Icc (-r) a)
    (ht : t ∈ Set.Icc (-H) H) : point x t ∈ rectangle r a H := by
  simpa [rectangle,point,Complex.mem_reProdIm] using And.intro hx ht

theorem edges {r a H B : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hH : 0 ≤ H)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (rectangle r a H))
    (hl : ∀ t ∈ Set.Icc (-H) H, ‖f (point (-r) t)‖ ≤ B)
    (hh : ∀ x ∈ Set.Icc (-r) a, ∀ t : ℝ, t^2 = H^2 → ‖f (point x t)‖ ≤ B) :
    ‖∫ t in -H..H, f (point a t)‖ ≤ (2*H + 2*(a+r))*B := by
  let h (t : ℝ) := ∫ x in -r..a, f (point x t)
  let j (x : ℝ) := ∫ t in -H..H, f (point x t)
  have hx : -r ≤ a := by linarith
  have ht : -H ≤ H := by linarith
  have he : h (-H) - h H + I * j a - I * j (-r) = 0 := by
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-r,-H⟩ ⟨a,H⟩
      (by change DifferentiableOn ℂ f
            (Complex.reProdIm (Set.uIcc (-r) a) (Set.uIcc (-H) H))
          rw [Set.uIcc_of_le hx,Set.uIcc_of_le ht]
          exact hf)
  have hm (t : ℝ) (ht' : t^2 = H^2) : ‖h t‖ ≤ B*(a+r) := by
    have hh' := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun x => f (point x t)) (a:=-r) (b:=a) (C:=B)
      (fun x hx' => hh x (by rw [Set.uIoc_of_le hx] at hx'; exact ⟨hx'.1.le,hx'.2⟩) t ht')
    simpa only [abs_of_nonneg (add_nonneg ha hr),sub_neg_eq_add,h] using hh'
  have hj : ‖j (-r)‖ ≤ B*(2*H) := by
    have hj' := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t => f (point (-r) t)) (a:=-H) (b:=H) (C:=B)
      (fun t ht' => hl t (by rw [Set.uIoc_of_le ht] at ht'; exact ⟨ht'.1.le,ht'.2⟩))
    simpa only [abs_of_nonneg (add_nonneg hH hH), sub_neg_eq_add, two_mul,j] using hj'
  have hz : I * j a = I * j (-r) - (h (-H) - h H) := by
    rw [eq_sub_iff_add_eq,add_comm,← sub_eq_zero]
    exact he
  change ‖j a‖ ≤ _
  have hle : ‖I * j a‖ ≤ ‖I * j (-r)‖ + (‖h (-H)‖ + ‖h H‖) := by
    rw [hz]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  rw [norm_mul,norm_I,one_mul,norm_mul,norm_I,one_mul] at hle
  linarith only [hle,hj,hm (-H) (by ring),hm H rfl]

theorem shift {u v r a H B D : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hv : 0 ≤ v) (hu : v*r ≤ u)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (rectangle r a H))
    (hB : ∀ z ∈ rectangle r a H, ‖F z‖ ≤ B)
    (hl : -u*r + v/2*r^2 ≤ -D)
    (ht : u*a + v/2*a^2 - (v/2-1)*H^2 ≤ -D) :
    ‖∫ t in -H..H, W u v (point a t) * F (point a t)‖ ≤
      (2*H+2*(a+r))*(exp (-D)*B) := by
  apply edges (f:=fun z => W u v z * F z) hr ha hH
  · exact DifferentiableOn.mul (by unfold W; fun_prop) hF
  · intro t h
    rw [norm_mul,norm_W]
    have hx : -r ∈ Set.Icc (-r) a := ⟨le_rfl,by linarith⟩
    refine mul_le_mul (exp_monotone ?_) (hB _ (point_rect hx h)) (norm_nonneg _) (exp_pos _).le
    linarith [mul_nonneg hv (sq_nonneg t)]
  · intro x hx t he
    have ht' : t ∈ Set.Icc (-H) H := by
      constructor <;> nlinarith [sq_nonneg (t+H),sq_nonneg (t-H)]
    rw [norm_mul,norm_W]
    refine mul_le_mul (exp_monotone ?_) (hB _ (point_rect hx ht')) (norm_nonneg _) (exp_pos _).le
    have hc : 0 ≤ u + v/2*(a+x) := by
      linarith [mul_le_mul_of_nonneg_left hx.1 hv,mul_nonneg hv ha, mul_nonneg hv hr]
    rw [he]
    linarith only [ht,mul_nonneg (sub_nonneg.mpr hx.2) hc,sq_nonneg H]

theorem tail {u v a H B D : ℝ} (hv : 4 ≤ v) (hH : 0 ≤ H)
    {F : ℂ → ℂ} (hB : ∀ t, ‖F (point a t)‖ ≤ B)
    (ht : u*a + v/2*a^2 - (v/2-1)*H^2 ≤ -D) :
    ‖∫ t in (Set.Ioc (-H) H)ᶜ, W u v (point a t) * F (point a t)‖ ≤
      exp (-D) * B * √π := by
  let g (t : ℝ) := exp (-D) * B * exp (-(1:ℝ) * t^2)
  have hg : Integrable g :=
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul _
  have hb := (norm_nonneg _).trans (hB 0)
  apply (norm_integral_le_of_norm_le (hg.integrableOn (s:=(Set.Ioc (-H) H)ᶜ)) ?_).trans
  · refine (setIntegral_le_integral hg (Eventually.of_forall (fun t => ?_))).trans ?_
    · unfold g
      positivity
    · rw [show (∫ t : ℝ, g t) = exp (-D)*B*(∫ t : ℝ, exp (-(1:ℝ)*t^2)) by
        unfold g; rw [integral_const_mul], integral_gaussian,div_one]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=-H) (b:=H)).compl] with t h
  have ht' : H^2 ≤ t^2 := by
    change ¬(-H < t ∧ t ≤ H) at h
    by_cases h' : -H < t
    · exact pow_le_pow_left₀ hH (le_of_not_ge (fun he => h ⟨h',he⟩)) 2
    have hle : t ≤ -H := le_of_not_gt h'
    nlinarith [mul_nonneg (show 0 ≤ -t-H by linarith) (show 0 ≤ -t+H by linarith)]
  rw [norm_mul,norm_W]
  unfold g
  rw [mul_right_comm,← Real.exp_add]
  refine mul_le_mul (exp_monotone ?_) (hB t) (norm_nonneg _) (exp_pos _).le
  have hv' : 0 ≤ v/2-1 := by linarith
  linarith only [ht,mul_le_mul_of_nonneg_left ht' hv']

def extendsOn (c : ℕ → ℝ) (r a H : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (rectangle r a H) ∧
    ∀ t ∈ Set.Icc (-H) H, F (point a t) = regular c (point a t)

theorem rectangle_bound {c : ℕ → ℝ} {r a H : ℝ} (hr : 0 < r) (ha : 0 < a) (hH : 0 < H)
    (hc : Summable (lineMass c a)) (he : extendsOn c r a H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v D : ℝ, 4 ≤ v → v*r ≤ u →
      -u*r + v/2*r^2 ≤ -D → u*a + v/2*a^2 - (v/2-1)*H^2 ≤ -D →
      ‖vert (regular c) u v a‖ ≤ C * exp (-D) := by
  obtain ⟨F,hF,hag⟩ := he
  have hcomp : IsCompact (rectangle r a H) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
  let B' := (∑' m, lineMass c a m) + a⁻¹
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB _ (point_rect
    (show (0:ℝ) ∈ Set.Icc (-r) a from ⟨by linarith,ha.le⟩)
    (show (0:ℝ) ∈ Set.Icc (-H) H from ⟨by linarith,hH.le⟩)))
  have hb' : ∀ t, ‖regular c (point a t)‖ ≤ B' := by
    intro t
    apply (norm_sub_le _ _).trans
    refine add_le_add (norm_series hc t) ?_
    rw [norm_inv]
    apply inv_anti₀ ha
    simpa [point] using re_le_norm (point a t)
  have hb0 := (norm_nonneg _).trans (hb' 0)
  refine ⟨(2*H+2*(a+r))*B+B'*√π,by positivity,?_⟩
  intro u v D hv hu hl ht
  have hv' : 0 < v := by linarith
  have hpos : -H ≤ H := by linarith
  have hi : Integrable fun t => W u v (point a t) * regular c (point a t) := by
    simp only [regular,mul_sub]
    exact (int_series u hv' hc).sub (pole_integral u ha hv').1
  have hi' : (∫ t in Set.Ioc (-H) H, W u v (point a t) * regular c (point a t)) =
      ∫ t in -H..H, W u v (point a t) * F (point a t) := by
    rw [← intervalIntegral.integral_of_le hpos]
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [Set.uIcc_of_le hpos] at ht'
    simp only [hag t ht']
  rw [vert,← integral_add_compl measurableSet_Ioc hi,hi']
  apply (norm_add_le _ _).trans
  refine (add_le_add (shift hr.le ha.le hH.le hv'.le hu hF hB hl ht)
    (tail hv hH.le hb' ht)).trans ?_
  exact le_of_eq (by ring)

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.shift
#print axioms FieldTarget.LiuAverage.rectangle_bound
