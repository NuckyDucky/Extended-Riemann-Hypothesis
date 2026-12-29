import DottieWords
import DottieMarks

/-! Exact observation of the current state of an ordered reciprocal pair. -/
noncomputable section
namespace FieldTarget.Spire.OrbitRead
open NormedSpace

def sample (L : H) (t : ℝ) (x : H × H) :=
  (reading L x, reading (L + t • axisJ) x)

theorem sees {L : H} {t : ℝ} (ht : t ≠ 0) {x y : H × H}
    (h : sample L t x = sample L t y) :
    (L*x.2).re = (L*y.2).re ∧ (-L*x.1).re = (-L*y.1).re ∧
    x.1.imJ = y.1.imJ ∧ x.2.imJ = y.2.imJ := by
  have e : reading L x = reading L y := congrArg Prod.fst h
  have f : reading (L + t • axisJ) x = reading (L + t • axisJ) y := congrArg Prod.snd h
  have j := response L x t
  rw [e,f,response] at j
  simp only [Prod.mk.injEq,neg_inj] at j
  simp only [reading,step,log_norm,Prod.mk.injEq] at e
  exact ⟨e.1,e.2,mul_left_cancel₀ ht j.2.symm,mul_left_cancel₀ ht j.1.symm⟩

theorem radius {u v : H} (hr : u.re = v.re) (hn : ‖u‖ = ‖v‖) :
    ‖u.im‖ = ‖v.im‖ := by
  have decomp (a : H) : ‖a.im‖ * ‖a.im‖ = ‖a‖ * ‖a‖ - a.re^2 := by
    simp [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    ring
  have e := decomp u
  rw [hn,hr,← decomp] at e
  nlinarith [norm_nonneg u.im, norm_nonneg v.im]

theorem transverse (L : ℂ) (x : H) :
    L.im * (exp (put L * x)).imK + L.re * (exp (put L * x)).imJ =
      gain (put L * x) * (L.re^2 + L.im^2) * x.imJ := by
  have h := normal_exp (put L*x)
  rw [normal_left] at h
  have j := congrArg Complex.re h
  have k := congrArg Complex.im h
  simp [normal] at j k ⊢
  rw [j,k]
  ring

theorem leg (L M : ℂ) (hl : L.im ≠ 0) (hm : M.im ≠ 0) (x y : H)
    (hn : ‖x‖ = ‖y‖) (hr : (put L*x).re = (put L*y).re) (hj : x.imJ = y.imJ)
    (ha : (put M * exp (put L*x)).re = (put M * exp (put L*y)).re)
    (hb : (exp (put L*x)).imJ = (exp (put L*y)).imJ) :
    exp (put L*x) = exp (put L*y) := by
  have he := radius hr (by rw [norm_mul,norm_mul,hn])
  have hg : gain (put L*x) = gain (put L*y) := by rw [gain,gain,hr,he]
  have hc : (exp (put L*x)).re = (exp (put L*y)).re := by
    have re_exp (u : H) : (exp u).re = exp u.re * Real.cos ‖u.im‖ := by
      simp [Quaternion.exp_eq]
    rw [re_exp,re_exp,hr,he]
  apply Quaternion.ext
  · exact hc
  · simp [put] at ha
    apply mul_left_cancel₀ hm
    simp [put] at hc
    rw [hc] at ha
    exact sub_right_inj.mp ha
  · exact hb
  · have hk := transverse L x
    rw [hg,hj,hb,← transverse L y] at hk
    exact mul_left_cancel₀ hl (add_right_cancel hk)

/-- Only ordinary observations are needed in the first round. -/
theorem three_rounds (L : ℂ) (hl : L.im ≠ 0) {t : ℝ} (ht : t ≠ 0) (x y : H × H)
    (h₀ : reading (put L) x = reading (put L) y)
    (h₁ : sample (put L) t (step (put L) x) = sample (put L) t (step (put L) y))
    (h₂ : sample (put L) t (step (put L) (step (put L) x)) =
          sample (put L) t (step (put L) (step (put L) y))) :
    step (put L) (step (put L) x) = step (put L) (step (put L) y) := by
  have ht' : (-L).im ≠ 0 := by simpa using hl
  obtain ⟨a,b,c,d⟩ := sees ht h₁
  obtain ⟨e,f,g,h⟩ := sees ht h₂
  simp only [reading,step,log_norm,Prod.mk.injEq] at h₀
  have first : ‖(step (put L) x).1‖ = ‖(step (put L) y).1‖ := by
    simp only [step,Quaternion.norm_exp,h₀.1]
  have second : ‖(step (put L) x).2‖ = ‖(step (put L) y).2‖ := by
    simp only [step,Quaternion.norm_exp,h₀.2]
  apply Prod.ext
  · apply leg L (-L) hl ht' _ _ second a d
    · rw [map_neg]
      exact f
    · exact g
  · have m := leg (-L) L ht' hl _ _ first
    simp only [map_neg] at m
    exact m b c e h

theorem fixed (L : ℂ) (hl : L.im ≠ 0) {t : ℝ} (ht : t ≠ 0) (x y : H × H)
    (hx : step (put L) x = x) (hy : step (put L) y = y)
    (h : sample (put L) t x = sample (put L) t y) : x = y := by
  have z := three_rounds L hl ht x y (congrArg Prod.fst h)
  simpa only [hx,hy] using z (by rw [hx,hy,h]) (by rw [hx,hy,hx,hy,h])

#print axioms three_rounds
#print axioms fixed
end FieldTarget.Spire.OrbitRead
