import LiuNewtonRadius
import LiuNewtonExponential
import EulerFactorLogDerivative
import LiuPrimeRight

/-! Dedekind's prime ideals give the actual real coefficients at the centre.
All series identities here use the absolutely convergent Euler product. -/
noncomputable section
namespace FieldTarget.Newton
open Complex Filter Topology Metric NumberField IsDedekindDomain
open DedekindZetaZeroFree.Odlyzko EulerFactorLogDerivative

variable (K : Type) [Field K] [NumberField K]

abbrev Powers := HeightOneSpectrum (𝓞 K) × ℕ

def rate (p : Powers K) : ℝ :=
  ((p.2:ℝ)+1)*Real.log (primeIdealNorm K p.1)

def mass (a : ℝ) (p : Powers K) : ℝ :=
  Real.log (primeIdealNorm K p.1) * Real.exp (-a * rate K p)

def b (a : ℝ) (n : ℕ) := moment (mass K a) (rate K) n

def error (a : ℝ) (n : ℕ) := b K a n - 1/(a-1)^(n+1)

theorem rate_pos (p : Powers K) : 0 ≤ rate K p :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (one_lt_primeIdealNorm K p.1).le))

theorem mass_pos (a : ℝ) (p : Powers K) : 0 ≤ mass K a p :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast (one_lt_primeIdealNorm K p.1).le))
    (Real.exp_pos _).le

theorem prime_sum (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun P => (primeIdealNorm K P:ℝ) ^ (-σ)) :=
  (summable_ideal_absNorm_rpow K hσ).comp_injective HeightOneSpectrum.asIdeal_injective

theorem euler {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P => factor (primeIdealNorm K) (fun _ => 1) P s) (dedekindZeta K s) := by
  simpa only [factor,term,one_mul,primeIdealFactor,localFactor,inverseNormPower] using
    dedekindZeta_primeIdeal_eulerProduct_hasProd K hs

theorem power_eq (a : ℝ) (z : ℂ) (p : Powers K) :
    -powerTerm (primeIdealNorm K) (fun _ => 1) (a-z) p =
      (mass K a p:ℂ) * Complex.exp (z * rate K p) := by
  have hp : 0 < primeIdealNorm K p.1 := Nat.zero_lt_of_lt (one_lt_primeIdealNorm K p.1)
  have hn : (primeIdealNorm K p.1:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hl : Complex.log (primeIdealNorm K p.1:ℂ) = (Real.log (primeIdealNorm K p.1):ℂ) := by
    simpa only [ofReal_natCast] using
      (Complex.ofReal_log (x:=(primeIdealNorm K p.1:ℝ)) (by positivity)).symm
  simp only [powerTerm,term,one_mul,neg_mul,neg_neg,Complex.cpow_def_of_ne_zero hn,
    hl,← Complex.exp_natCast_mul,mass,rate,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem mass_sum {a t : ℝ} (h : 1 < a-t) :
    Summable (fun p => mass K a p * Real.exp (t * rate K p)) := by
  have hs : 1 < ((a:ℂ)-(t:ℂ)).re := by simpa using h
  have hn := summable_norm_powerTerm (primeIdealNorm K) (fun _ => 1)
    (one_lt_primeIdealNorm K) (fun _ => (norm_one (α:=ℂ)).le) (prime_sum K) hs
  refine hn.congr fun p => ?_
  rw [← norm_neg, power_eq K a (t:ℂ), ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.norm_of_nonneg (mul_nonneg (mass_pos K a p) (Real.exp_pos _).le)]

theorem prime_moment {a : ℝ} (ha : 1 < a) (n : ℕ) :
    HasSum (fun p => mass K a p * (rate K p ^ n / n.factorial)) (b K a n) :=
  (summable_entry (mass_pos K a) (rate_pos K) (t:=(a-1)/2) (by linarith)
    (mass_sum K (by linarith)) n).hasSum

theorem prime_series {a : ℝ} (ha : 1 < a) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => (b K a n:ℂ) * z^n)
      (-logDeriv (dedekindZeta K) (a-z)) := by
  filter_upwards [ball_mem_nhds (0:ℂ) (sub_pos.mpr ha)] with z hz
  rw [mem_ball,dist_zero_right] at hz
  have hs : 1 < ((a:ℂ)-z).re := by
    rw [sub_re,ofReal_re]
    linarith [re_le_norm z]
  have he := (ne_zero_and_hasSum_logDeriv (primeIdealNorm K) (fun _ => 1)
    (one_lt_primeIdealNorm K) (fun _ => (norm_one (α:=ℂ)).le) (prime_sum K)
    (dedekindZeta K) (fun _ hy => euler K hy) hs).2.neg
  have hm := exponential_sum (mass_pos K a) (rate_pos K) z (mass_sum K (by linarith))
  rw [← he.tsum_eq]
  simpa only [Pi.neg_apply,power_eq,b] using hm

theorem pole_removed {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv F s = -logDeriv (dedekindZeta K) s - 1/(s-1) := by
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have he : (fun w : ℂ => F w / (w-1)) =ᶠ[𝓝 s] dedekindZeta K := by
    filter_upwards [(continuous_re.continuousAt (x:=s)).eventually (lt_mem_nhds hs)] with w hw
    have hn' : w-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hw)
    rw [hm w hw,mul_div_cancel_left₀ _ hn']
  have hlog : logDeriv (dedekindZeta K) s =
      logDeriv (fun w : ℂ => F w / (w-1)) s := by
    rw [logDeriv_apply,logDeriv_apply,he.deriv.eq_of_nhds,he.eq_of_nhds]
  have hd := (hasDerivAt_id' s).sub_const (1:ℂ)
  rw [hlog,logDeriv_fun_div s (PrimeEdge.closed_right K hf hm hs.le) hn
    (hf _) hd.differentiableAt,logDeriv_apply (fun w : ℂ => w-1),hd.deriv]
  ring

theorem expansion {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s)
    {a : ℝ} (ha : 1 < a) : Expansion F a (error K a) := by
  filter_upwards [prime_series K ha,geom (sub_pos.mpr ha) 1,
    ball_mem_nhds (0:ℂ) (sub_pos.mpr ha)] with z h₁ h₂ hz
  rw [mem_ball,dist_zero_right] at hz
  have hs : 1 < ((a:ℂ)-z).re := by
    rw [sub_re,ofReal_re]
    linarith [re_le_norm z]
  rw [pole_removed K hf hm hs, show (a:ℂ)-z-1 = (a:ℂ)-1-z by ring]
  simpa only [error,ofReal_sub,ofReal_one,sub_mul] using h₁.sub h₂

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.expansion
#print axioms FieldTarget.Newton.prime_moment
#print axioms FieldTarget.Newton.prime_series
