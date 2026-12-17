import LiuAreaEven
import SuperZeta.Ray

/-! Reuse the Super Zeta angular estimate at the squared offset of the
new test. Areas are still taken in the original input coordinate. -/
noncomputable section
namespace FieldTarget.AreaReview.Scale
open Complex Set MeasureTheory StripCover ArtinPrimitiveRootsConjecture

theorem square_inj : Set.InjOn (fun z : ℂ => (z-1/2)^2) right := by
  intro z hz w hw h
  rcases ((Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg).mp h with e|e
  · exact sub_left_inj.mp e
  · have hh := congrArg Complex.re e
    simp only [sub_re,neg_re,div_ofNat_re,one_re] at hh
    linarith [hz.1,hw.1]

theorem axis_iff (z : ℂ) : (z-1/2)^2 ∉ Complex.slitPlane ↔ z.re = 1/2 := by
  rw [Complex.mem_slitPlane_iff]
  simp only [pow_two,mul_re,mul_im,sub_re,sub_im,div_ofNat_re,div_ofNat_im,one_re,one_im,
    zero_div,sub_zero,not_or,not_lt,not_not]
  constructor
  · rintro ⟨hr,hi⟩
    have hp : (z.re-1/2) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp hp with h | h
    · exact sub_eq_zero.mp h
    · rw [h] at hr
      nlinarith
  · intro h
    rw [h]
    constructor <;> nlinarith [sq_nonneg z.im]

def ratio (u : ℂ) : ℝ := u.re / ‖u‖

/-- The constant for a translated square is the cosine of its unsquared angle. -/
theorem ray_margin {u : ℂ} (hu : 0 < u.re) {r : ℝ} (hr : 0 ≤ r) :
    ratio u * (r + ‖u^2‖) ≤ ‖(r:ℂ) + u^2‖ := by
  have hp : 0 < ‖u‖ := hu.trans_le (Complex.re_le_norm u)
  apply SuperZeta.Ray.margin_of_angle (div_nonneg hu.le hp.le)
    ((div_le_one hp).mpr (Complex.re_le_norm u)) hr
  rw [norm_pow, div_pow, sub_mul, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne'), Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, Complex.mul_re]
  exact le_of_eq (by ring)

/-- Equality is attained by taking the ray parameter equal to the squared radius. -/
theorem ray_sharp {u : ℂ} (hu : 0 < u.re) :
    ratio u * (‖u‖^2 + ‖u^2‖) = ‖((‖u‖^2:ℝ):ℂ) + u^2‖ := by
  have hp : 0 < ‖u‖ := hu.trans_le (Complex.re_le_norm u)
  have he : ((‖u‖^2:ℝ):ℂ) + u^2 = ((2*u.re:ℝ):ℂ) * u := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*u.re),
    norm_pow,ratio]
  field_simp
  ring

/-- A freely chosen comparison product, with every root on the nonpositive real
axis of the squared coordinate. No factorization of the field is assumed. -/
def model {d : ℕ} (c : ℂ) (r : Fin d → ℝ) (u : ℂ) : ℂ :=
  c * ∏ j, ((r j:ℂ) + u^2)

def floorValue {d : ℕ} (c : ℂ) (r : Fin d → ℝ) (u : ℂ) : ℝ :=
  ‖c‖ * ∏ j, (ratio u * (r j + ‖u^2‖))

theorem product_bound {d : ℕ} (c : ℂ) {r : Fin d → ℝ} (hr : ∀ j, 0 ≤ r j)
    {u : ℂ} (hu : 0 < u.re) : floorValue c r u ≤ ‖model c r u‖ := by
  rw [model, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (norm_nonneg _)
  · intro j _
    exact mul_nonneg (div_nonneg hu.le (norm_nonneg _)) (add_nonneg (hr j) (norm_nonneg _))
  · exact fun j _ => ray_margin hu (hr j)

/-- Outside an exceptional region, a comparison product provides a certificate.
Only the exceptional area is charged. -/
theorem ray_cover {F : ℂ → ℂ} {n d : ℕ} {t : ℝ} {c : ℂ} {r : Fin d → ℝ}
    (hr : ∀ j, 0 ≤ r j) {E : Set ℂ}
    (h : ∀ z ∈ rightBox n, z ∉ E →
       t + ‖model c r (z-1/2) - F z‖ ≤ floorValue c r (z-1/2)) :
    low F (rightBox n) t ⊆ E := by
  intro z hz
  by_contra he
  have hu : 0 < (z-1/2).re := by
    simpa using (rightBox_subset hz.1).1
  have hs := (h z hz.1 he).trans (product_bound c hr hu)
  have ha := norm_add_le (model c r (z-1/2) - F z) (F z)
  rw [sub_add_cancel] at ha
  linarith [hz.2]

/-- One sufficient use of the old Super Zeta estimate. -/
theorem field_of_ray_covers (K : Type) [Field K] [NumberField K]
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∃ (E : Set ℂ) (d : ℕ) (c : ℂ) (r : Fin d → ℝ), (∀ j, 0 ≤ r j) ∧
      volume E < ENNReal.ofReal (budget n t) ∧
      ∀ z ∈ rightBox n, z ∉ E →
        t + ‖model c r (z-1/2) - mixedThetaEntireReading K z‖ ≤ floorValue c r (z-1/2)) :
    DedekindZetaRH K := by
  apply (field_iff_sparse K).mpr
  apply (sparse_iff (mixedThetaEntireReading_differentiable K).differentiableOn).mpr
  apply thin_of_one_scale
  intro N
  obtain ⟨n,hn,t,ht,h1,E,d,c,r,hr,hE,hc⟩ := h N
  exact ⟨n,hn,t,ht,h1,(measure_mono (ray_cover hr hc)).trans_lt hE⟩

end FieldTarget.AreaReview.Scale
end
#print axioms FieldTarget.AreaReview.Scale.square_inj
#print axioms FieldTarget.AreaReview.Scale.axis_iff
#print axioms FieldTarget.AreaReview.Scale.ray_margin
#print axioms FieldTarget.AreaReview.Scale.ray_sharp
#print axioms FieldTarget.AreaReview.Scale.ray_cover
#print axioms FieldTarget.AreaReview.Scale.field_of_ray_covers
