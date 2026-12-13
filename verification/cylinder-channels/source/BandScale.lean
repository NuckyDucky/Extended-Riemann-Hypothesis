import PairOverlap

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

theorem tangent {y a : ℝ} (hy : a ≤ y) (B k z : ℝ) :
    (2*B*k*exp (a/2))*z ≤ B^2*(exp y*z^2) + k^2 := by
  have he : exp (a/2)^2 ≤ exp y := by
    rw [pow_two, ← exp_add,show a/2+a/2=a by ring]
    exact exp_le_exp.mpr hy
  nlinarith only [sq_nonneg (B * exp (a/2) * z - k),
    mul_le_mul_of_nonneg_right he (sq_nonneg (B*z))]

theorem forced_energy {E : Set ℝ} {B g : ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Icc a b)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hg : 0 ≤ g) (hB : 0 < B) (hb : volume.real E ≤ B)
    (h : ∀ u ∈ Icc 0 l, B*c+g ≤ dilation S w l E u) :
    (exp (a/2)*(l*g))^2 ≤ B * energy S w a b l c := by
  let k := exp (a/2)*(l*g)
  let f := residual S w l c
  let G := fun y => exp y*(f y)^2
  have hf : IntegrableOn f E := (residual_int S w l c a b).mono_set hsub
  have hi : IntegrableOn G (Icc a b) := energy_int S w a b l c
  have hvol : volume E ≠ ⊤ := ne_of_lt ((measure_mono hsub).trans_lt measure_Icc_lt_top)
  have hv : Integrable (fun _ : ℝ => k^2) (volume.restrict E) := integrableOn_const hvol
  have hm : (∫ y in E, (2*B*k*exp (a/2))*f y) ≤ ∫ y in E, B^2*G y + k^2 := by
    apply setIntegral_mono_on (Integrable.const_mul hf _)
      ((Integrable.const_mul (hi.mono_set hsub) _).add hv) hE
    exact fun y hy => tangent (hsub hy).1 B k (f y)
  rw [integral_const_mul,integral_add (Integrable.const_mul (hi.mono_set hsub) _) hv,
    integral_const_mul,setIntegral_const,smul_eq_mul] at hm
  have h0 : l*g ≤ ∫ y in E, f y :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hl hc) (sub_nonneg.mpr hb))).trans
      (centered S w hE hsub hl h)
  have hu : (∫ y in E, G y) ≤ energy S w a b l c :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun y =>
      mul_nonneg (exp_pos _).le (sq_nonneg _)) (Filter.Eventually.of_forall fun _ => @hsub _)
  have hk : 0 ≤ k := by unfold k; positivity
  have hz : (2*B*k*exp (a/2))*(l*g) = 2*B*k^2 := by unfold k; ring
  apply le_of_mul_le_mul_left _ hB
  change B * k^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2*B*k*exp (a/2)),
    hm,hz,mul_le_mul_of_nonneg_right hb (sq_nonneg k),mul_le_mul_of_nonneg_left hu (sq_nonneg B)]

/-- Logarithmic parameters. T = log X, r = ξ log m, log m = T/2 - δT. -/
def gap (T r δ : ℝ) := exp (-(T/2 - δ*T) + r)
theorem scale_cancel (T r δ l : ℝ) :
    exp ((T-2*r)/2)*(l*gap T r δ) = l*exp (δ*T) := by
  unfold gap
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

theorem forced_scale (T r δ : ℝ) {E : Set ℝ} {B : ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Icc (T-2*r) (T+2*r))
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hB : 0 < B) (hb : volume.real E ≤ B)
    (h : ∀ u ∈ Icc 0 l, B*c+gap T r δ ≤ dilation S w l E u) :
    l*exp (δ*T) ≤ (∫ y in Icc (T-2*r) (T+2*r), areaFn (residual S w l c) y) ∧
    l^2 * exp (2*δ*T) ≤ B * energy S w (T-2*r) (T+2*r) l c := by
  have h1 := positive_transfer S w hE hsub hl hc hb h
  have h2 := forced_energy S w _ _ l c (g := gap T r δ) hE hsub hl hc (exp_pos _).le hB hb h
  rw [scale_cancel] at h1 h2
  rw [mul_pow, pow_two (exp _), ← exp_add, show δ*T+δ*T=2*δ*T by ring] at h2
  exact ⟨h1,h2⟩

end
end CylinderBand

#print axioms CylinderBand.tangent
#print axioms CylinderBand.forced_energy
#print axioms CylinderBand.scale_cancel
#print axioms CylinderBand.forced_scale
