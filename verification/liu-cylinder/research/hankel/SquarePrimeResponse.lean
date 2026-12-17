import SquareFreshSeries
import LiuNewtonPrimes

/-! Pull the prime-ideal series at s = 2 through the same squared
coordinate that defines the arithmetic Hankel entries. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open Complex Filter Topology NumberField
open DedekindZetaZeroFree.AbelianQuotient

def u (z : ℂ) := 2-rightPoint (9/4-z)
def w (z : ℂ) := (3-2*u z)⁻¹

theorem right_center : rightPoint (9/4) = 2 := by
  have he : (rightPoint (9/4)-1/2)^2 = (3/2:ℂ)^2 :=
    (rightPoint_sq _).trans (by norm_num)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · linear_combination h
  · have hr := rightPoint_re (x:=(9/4:ℂ)) (by norm_num)
    have hx : rightPoint (9/4) = -1 := by linear_combination h
    rw [hx] at hr
    norm_num at hr

@[simp] theorem u_zero : u 0 = 0 := by simp [u,right_center]
@[simp] theorem w_zero : w 0 = (3:ℂ)⁻¹ := by simp [w]

theorem right_analytic : AnalyticAt ℂ rightPoint (9/4) := by
  unfold rightPoint
  exact analyticAt_const.add (analyticAt_id.cpow analyticAt_const
    (by change (9/4:ℂ) ∈ slitPlane; left; norm_num))

theorem u_analytic : AnalyticAt ℂ u 0 := by
  have h : AnalyticAt ℂ (fun z : ℂ => 9/4-z) 0 := by fun_prop
  have he : AnalyticAt ℂ rightPoint ((9/4:ℂ)-0) := by rw [sub_zero]; exact right_analytic
  exact analyticAt_const.sub (he.comp h)

theorem w_analytic : AnalyticAt ℂ w 0 :=
  (analyticAt_const.sub (analyticAt_const.mul u_analytic)).inv (by simp)

theorem quadr : (fun z => 3*u z - u z^2) = id := by
  funext z
  change 3*u z - u z^2 = z
  unfold u
  linear_combination -(rightPoint_sq (9/4-z))

theorem u_deriv : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt u (w z) z := by
  have h : ∀ᶠ z in 𝓝 (0:ℂ), 3-2*u z ≠ 0 :=
    (continuousAt_const.sub (continuousAt_const.mul u_analytic.continuousAt)).eventually_ne
      (by simp)
  filter_upwards [u_analytic.eventually_analyticAt,h] with z hz he
  have hd := hz.differentiableAt.hasDerivAt
  have hv := (hd.const_mul 3).sub (hd.fun_pow 2)
  change HasDerivAt (fun z => 3*u z - u z^2) _ z at hv
  rw [quadr] at hv
  have hh := hv.unique (hasDerivAt_id z)
  have hh' : deriv u z * (3-2*u z) = 1 := by
    norm_num at hh
    linear_combination hh
  rw [show w z = deriv u z by rw [w,eq_comm,← one_div,eq_div_iff he]; exact hh']
  exact hd

theorem w_deriv : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt w (2*w z^3) z := by
  have h : ∀ᶠ z in 𝓝 (0:ℂ), 3-2*u z ≠ 0 :=
    (continuousAt_const.sub (continuousAt_const.mul u_analytic.continuousAt)).eventually_ne
      (by simp)
  filter_upwards [u_deriv,h] with z hz he
  have hd := ((hz.const_mul 2).const_sub (3:ℂ)).inv he
  change HasDerivAt ((fun x : ℂ => 3-2*u x)⁻¹) _ _
  convert hd using 1
  rw [div_eq_mul_inv,← inv_pow]
  unfold w
  ring

def piece (f : ℂ → ℂ) (r j : ℕ) (z : ℂ) :=
  w z ^ r * iteratedDeriv j f (u z)

theorem analytic_iterate {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j f) 0 := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem piece_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (r j : ℕ) :
    AnalyticAt ℂ (piece f r j) 0 := by
  have hi := analytic_iterate hf j
  exact (w_analytic.pow r).mul ((show AnalyticAt ℂ (iteratedDeriv j f) (u 0) by
    rw [u_zero]; exact hi).comp u_analytic)

theorem piece_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (r j : ℕ) :
    deriv (piece f r j) =ᶠ[𝓝 0] fun z =>
      2*(r:ℂ) * piece f (r+2) j z + piece f (r+1) (j+1) z := by
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa only [u_zero] using u_analytic.continuousAt.tendsto
  filter_upwards [hu.eventually (analytic_iterate hf j).eventually_analyticAt,
    u_deriv,w_deriv] with z hz hd hw
  have ht := (hw.fun_pow r).mul (hz.differentiableAt.hasDerivAt.comp z hd)
  change deriv ((fun x => w x ^ r) * (iteratedDeriv j f ∘ u)) z = _
  rw [ht.deriv]
  simp only [piece,Function.comp_def,iteratedDeriv_succ]
  cases r with
  | zero => simp [mul_comm]
  | succ r => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring

theorem recurrence {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n r j : ℕ) :
    iteratedDeriv (n+1) (piece f r j) 0 =
      2*(r:ℂ) * iteratedDeriv n (piece f (r+2) j) 0 +
      iteratedDeriv n (piece f (r+1) (j+1)) 0 := by
  have h1 := piece_analytic hf (r+2) j
  have h2 := piece_analytic hf (r+1) (j+1)
  rw [iteratedDeriv_succ', (piece_deriv hf r j).iteratedDeriv_eq n,
    iteratedDeriv_fun_add (f:=fun z => 2*(r:ℂ)*piece f (r+2) j z)
      (analyticAt_const.mul h1).contDiffAt h2.contDiffAt,
    iteratedDeriv_const_mul _ h1.contDiffAt]

/-- Differentiating the local exponential contribution n times with
initial factor w^r gives this real polynomial in its logarithmic rate. -/
def response : ℕ → ℕ → ℝ → ℝ
  | 0, r, _ => (3:ℝ)⁻¹^r
  | n+1, r, t => 2*r*response n (r+2) t + t*response n (r+1) t

def coeffWeight (n : ℕ) (t : ℝ) := response n 1 t / n.factorial

variable (K : Type) [Field K] [NumberField K]

def primeSlope (z : ℂ) := -logDeriv (dedekindZeta K) (2-z)

theorem prime_coeff : AnalyticAt ℂ (primeSlope K) 0 ∧
    ∀ n, Newton.coeff (primeSlope K) n = (Newton.b K 2 n:ℂ) := by
  apply Newton.from_series
  simpa only [primeSlope,Complex.ofReal_ofNat] using
    Newton.prime_series K (by norm_num : (1:ℝ) < 2)

theorem prime_deriv (n r j : ℕ) :
    HasSum (fun p : Newton.Powers K =>
      ((Newton.mass K 2 p * (Newton.rate K p)^j * response n r (Newton.rate K p) : ℝ) : ℂ))
      (iteratedDeriv n (piece (primeSlope K) r j) 0) := by
  induction n generalizing r j with
  | zero =>
    rw [iteratedDeriv_zero,piece,u_zero,w_zero,Newton.raw_coeff,(prime_coeff K).2]
    have h := (Complex.hasSum_ofReal.mpr
      (Newton.prime_moment K (by norm_num : (1:ℝ) < 2) j))
    refine ((h.mul_left (j.factorial:ℂ)).mul_left ((3:ℂ)⁻¹^r)).congr_fun fun p => ?_
    have hj : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simp only [response]
    push_cast
    field_simp
  | succ n ih =>
    rw [recurrence (prime_coeff K).1]
    refine (((ih (r+2) j).mul_left (2*(r:ℂ))).add (ih (r+1) (j+1))).congr_fun fun p => ?_
    rw [response]
    push_cast
    ring

theorem prime_weight (n : ℕ) :
    HasSum (fun p : Newton.Powers K => Newton.mass K 2 p * coeffWeight n (Newton.rate K p))
      (Newton.coeff (piece (primeSlope K) 1 0) n).re := by
  have h := Complex.hasSum_re ((prime_deriv K n 1 0).mul_left ((n.factorial:ℂ)⁻¹))
  refine h.congr_fun fun p => ?_
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [coeffWeight,pow_zero]
  ring

#print axioms recurrence
#print axioms prime_weight

end FieldTarget.NewtonReview.SquareTest.PrimeExpansion
end
