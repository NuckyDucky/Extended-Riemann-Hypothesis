import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
noncomputable section
namespace OrbTilt
open Real MeasureTheory

/-- A global rational envelope bypasses the small/medium/large frequency split. -/
theorem sine (x : ℝ) : Real.sin x ^ 2 * (1+x^2/4) ≤ x^2 := by
  have h : Real.sin x ^ 2 = 4*Real.sin (x/2)^2*Real.cos (x/2)^2 := by
    have h' := Real.sin_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at h'
    rw [h'];ring
  have hu : 4*Real.sin (x/2)^2 ≤ x^2 := by
    have h2 : Real.sin (x/2)^2 ≤ (x/2)^2 := Real.sin_sq_le_sq
    linarith
  have hv : Real.sin x ^ 2 ≤ 4*Real.sin (x/2)^2 := by
    rw [h,Real.cos_sq']
    nlinarith [sq_nonneg (Real.sin (x/2)^2)]
  have hw := mul_le_mul_of_nonneg_right hu (sq_nonneg (Real.cos (x/2)))
  rw [←h,Real.cos_sq'] at hw
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg x)]

theorem hyperbolic (x : ℝ) (hx : 0 ≤ x) :
    x^2*(1+x^2/4) ≤ Real.sinh x ^ 2 := by
  have h := Real.sinh_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at h
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ x/2)
    (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ x/2)) 2
  rw [h,mul_pow,mul_pow,Real.cosh_sq']
  apply mul_le_mul _ _ (by positivity) (by positivity) <;> linarith

def U (b : ℝ) := if b = 0 then 1 else (b/2)^2 / (Real.sinh (b/2))^2

theorem ratio (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) : U b ≤ 1 - b^2/32 := by
  unfold U
  split
  · subst b;norm_num
  rename_i h
  have hp : 0 < b/2 := by positivity
  have hs : 0 < Real.sinh (b/2) := hp.trans_le (Real.self_le_sinh_iff.mpr hp.le)
  apply (div_le_iff₀ (by positivity)).mpr
  have he := hyperbolic (b/2) hp.le
  have h1 : b^2 ≤ 1 := by nlinarith
  have h2 : 0 ≤ 1-b^2/32 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he h2)
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ b^4 by positivity)]

theorem tilted (b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) :
    (b^2 + U b * (4 * Real.sin (t/2)^2)) * (1+t^2/32) ≤ b^2+t^2 := by
  have ht : 4 * Real.sin (t/2)^2 * (1+t^2/32) ≤ t^2 := by
    nlinarith [sine (t/2),mul_nonneg (sq_nonneg t) (sq_nonneg (Real.sin (t/2)))]
  have h1 : 0 ≤ 1-b^2/32 := by nlinarith
  rw [add_mul,mul_assoc]
  have he := mul_le_mul (ratio b hb hu) ht (by positivity) h1
  linarith
#print axioms sine
#print axioms hyperbolic
#print axioms tilted
end OrbTilt

namespace OrbTilt
open Real MeasureTheory
def z (b t : ℝ) := (b:ℂ)+(t:ℂ)*Complex.I
def H (w : ℂ) := if w=0 then 1 else Complex.exp w * (2*Complex.sinh (w/2))/w

theorem norm_z (b t : ℝ) : ‖z b t‖^2 = b^2+t^2 := by
  simp [z,Complex.sq_norm,Complex.normSq_apply,sq]

theorem norm_sinh (b t : ℝ) : ‖Complex.sinh (z b t / 2)‖^2 =
    Real.sinh (b/2)^2 + Real.sin (t/2)^2 := by
  rw [show z b t / 2 = ↑(b/2:ℝ) + ↑(t/2:ℝ)*Complex.I by unfold z; push_cast;ring,
    Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring_nf
  simp only [Real.cosh_sq,Real.cos_sq']
  ring

theorem square (b t : ℝ) (hne : z b t ≠ 0) :
    ‖H (z b t)‖^2 = Real.exp b ^2 * (4*(Real.sinh (b/2)^2 + Real.sin (t/2)^2))/(b^2+t^2) := by
  rw [H,if_neg hne,norm_div,norm_mul,norm_mul,div_pow,mul_pow,mul_pow,
    norm_z,norm_sinh,Complex.norm_exp]
  norm_num [z]

theorem stretch (b : ℝ) (hb : 0 ≤ b) :
    Real.exp b ^2 / ‖H b‖^2 = U b := by
  rcases hb.eq_or_lt with h|h
  · subst b; norm_num [U,H]
  have hn : z b 0 ≠ 0 := by simp [z,h.ne']
  have e := square b 0 hn
  simp [z] at e
  rw [e,U,if_neg h.ne']
  have hp : 0 < b/2 := by positivity
  have hs : 0 < Real.sinh (b/2) := hp.trans_le (Real.self_le_sinh_iff.mpr hp.le)
  field_simp
  <;> ring

theorem uniform (b t : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) :
    ‖H (z b t) / H b‖^2 * (1+t^2/32) ≤ 1 := by
  by_cases h : z b t=0
  · have e := norm_z b t
    rw [h,norm_zero] at e
    have hb' : b=0 := by nlinarith [sq_nonneg t]
    have ht : t=0 := by nlinarith [sq_nonneg b]
    simp [hb',ht,H,z]
  have hd : 0 < b^2+t^2 := by rw [← norm_z];exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)
  have hv : U b * (4*Real.sinh (b/2)^2) = b^2 := by
    rcases hb.eq_or_lt with q|q
    · subst b; simp
    have hp : 0 < b/2 := by positivity
    have hs : 0 < Real.sinh (b/2) := hp.trans_le (Real.self_le_sinh_iff.mpr hp.le)
    rw [U,if_neg q.ne']
    field_simp
    <;> ring
  rw [norm_div,div_pow,square b t h,div_right_comm,mul_div_right_comm,stretch b hb,
    mul_add,mul_add,hv,div_mul_eq_mul_div,div_le_iff₀ hd,one_mul]
  exact tilted b t hb hu
#print axioms uniform
end OrbTilt
namespace OrbTilt
open Real MeasureTheory
def envelope (N : ℕ) (t : ℝ) := (1+(Real.sqrt ((N:ℝ)/96)*t)^2)⁻¹

theorem powers (b t : ℝ) (N : ℕ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hn : 2 ≤ N) :
    ‖H (z b t) / H b‖^N ≤ envelope N t := by
  let x := ‖H (z b t) / H b‖
  let u := t^2/32
  have hx : 0 ≤ x := norm_nonneg _
  have hu' : 0 ≤ u := by unfold u; positivity
  have hc : x^2*(1+u) ≤ 1 := uniform b t hb hu
  have hx1 : x ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg x) hu']
  have bern (k : ℕ) : 1+k*u ≤ (1+u)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+u),
        show 0 ≤ (k:ℝ)*u^2 by positivity]
  have he : 1+(Real.sqrt ((N:ℝ)/96)*t)^2 ≤ (1+u)^(N/2) := by
    refine le_trans ?_ (bern _)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hq : (N:ℝ) ≤ 3*↑(N/2:ℕ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg t)]
  have hm : x^N ≤ (x^2)^(N/2) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hx hx1 (by omega)
  unfold envelope
  rw [← one_div,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul hm he (by positivity) (by positivity)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) hc

theorem integral_bound (b : ℝ) (N : ℕ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (hn : 2 ≤ N) :
    Integrable (fun t => ‖H (z b t) / H b‖^N) ∧
    (∫ t : ℝ, ‖H (z b t) / H b‖^N) ≤ π * Real.sqrt 96 / Real.sqrt N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have he : Integrable (envelope N) := integrable_inv_one_add_mul_sq (by positivity)
  have hf : Measurable (fun t => H (z b t)) := by
    unfold H z
    apply Measurable.ite
    · exact measurableSet_eq_fun (by fun_prop) measurable_const
    · exact measurable_const
    fun_prop
  have hi : Integrable (fun t => ‖H (z b t) / H b‖^N) := by
    apply he.mono' (by fun_prop)
    exact ae_of_all _ fun t => by simpa using powers b t N hb hu hn
  refine ⟨hi,(integral_mono hi he (fun t => powers b t N hb hu hn)).trans ?_⟩
  unfold envelope
  rw [integral_univ_inv_one_add_mul_sq,abs_of_nonneg (by positivity),
    Real.sqrt_div (by positivity),div_div_eq_mul_div]
#print axioms powers
#print axioms integral_bound
end OrbTilt
