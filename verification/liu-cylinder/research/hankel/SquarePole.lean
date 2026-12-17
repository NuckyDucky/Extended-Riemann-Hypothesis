import SquareConverse

/-! Arithmetic coefficients in the absolutely convergent half-plane.
Taking the logarithmic derivative in x = (s-1/2)² removes any need to
differentiate a branch at x = 0. All local expansions use x = 9/4. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Complex Filter Topology NumberField
open scoped ComplexConjugate
open DedekindZetaZeroFree.AbelianQuotient

def rightPoint (x : ℂ) : ℂ := 1/2 + x ^ ((2:ℂ)⁻¹)

theorem rightPoint_sq (x : ℂ) : (rightPoint x-1/2)^2 = x := by
  rw [rightPoint,add_sub_cancel_left]
  simp

theorem rightPoint_re {x : ℂ} (h : 1/4 < x.re) : 1 < (rightPoint x).re := by
  have hn : 1/2 < Real.sqrt ((‖x‖ + x.re)/2) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1/2)).mpr
    linarith [Complex.re_le_norm x]
  rw [rightPoint,add_re,Complex.cpow_inv_two_re]
  rw [show (1/2:ℂ).re = 1/2 by norm_num]
  linarith

variable (K : Type) [Field K] [NumberField K]

/-- Completed Euler product without the clearing factor s(1-s). -/
def eulerGamma (x : ℂ) : ℂ :=
  zetaGammaFactor K (rightPoint x) * dedekindZeta K (rightPoint x)

def arithmetic := sequence (eulerGamma K) (9/4)

theorem product_right {x : ℂ} (h : 1/4 < x.re) :
    D K x = (1/4-x) * eulerGamma K x := by
  have he := reading_right K (rightPoint_re h)
  rw [factorD] at he
  change D K ((rightPoint x-1/2)^2) = _ at he
  rw [rightPoint_sq] at he
  rw [he, eulerGamma]
  congr 1
  linear_combination -(rightPoint_sq x)

theorem slope_right {x : ℂ} (h : 1/4 < x.re) :
    logDeriv (eulerGamma K) x = logDeriv (D K) x - 1/(x-1/4) := by
  let g := fun z : ℂ => 1/4-z
  have hn (z : ℂ) (hz : 1/4 < z.re) : g z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have he := congrArg Complex.re e
    norm_num at he
    linarith
  have he : eulerGamma K =ᶠ[𝓝 x] D K / g := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h)] with z hz
    rw [Pi.div_apply,product_right K hz]
    exact (mul_div_cancel_left₀ _ (hn z hz)).symm
  have hd : D K x ≠ 0 := by
    intro hx
    linarith [parabolic K hx,Complex.re_le_norm x]
  have hg : HasDerivAt g (-1) x := (hasDerivAt_id' x).const_sub _
  rw [(logDeriv_congr_nhds he).eq_of_nhds,logDeriv_div x hd (hn x h) (entireD K x)
    hg.differentiableAt,logDeriv_apply g,hg.deriv]
  rw [show g x = -(x-1/4) by unfold g; ring, neg_div_neg_eq]

theorem arithmetic_eq (n : ℕ) :
    arithmetic K n = atTwo K n - (1/2:ℂ)^(n+1) := by
  let a : ℝ := 9/4
  have hs : Germ (D K) a (atTwo K) :=
    germ_of_entire (entireD K) (nonzero_squared K (by norm_num))
  apply (Newton.from_series (L := slope (eulerGamma K) a)
    (c := fun k => atTwo K k - (1/2:ℂ)^(k+1)) ?_).2
  have hg := Newton.geom (by norm_num : (0:ℝ)<2) 1
  have hp : ∀ᶠ z : ℂ in 𝓝 0, 1/4 < ((a:ℂ)-z).re := by
    have hc : Continuous (fun z : ℂ => ((a:ℂ)-z).re) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num [a]))
  filter_upwards [hs,hg,hp] with z hx hy hz
  rw [slope,slope_right K hz,show (a:ℂ)-z-1/4=2-z by unfold a; push_cast; ring]
  push_cast at hy
  refine (hx.sub hy).congr_fun fun k => ?_
  simp [sub_mul]

theorem adjustment (N : ℕ) (p : ℕ → ℝ) (t : ℕ) :
    Q (9/4) (arithmetic K) N p t =
    Q (9/4) (atTwo K) N p t + (1/2)^t * (read N p (1/2)).re^2 / 16 := by
  have he : arithmetic K = fun n => atTwo K n - 1 * (1/2:ℂ)^(n+1) := by
    funext n
    rw [arithmetic_eq,one_mul]
  have cr : conj (read N p (1/2)) = read N p (1/2) := by
    rw [← read_conj,show conj (1/2:ℂ) = 1/2 by rw [map_div₀,map_one,map_ofNat]]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp cr
  rw [he,Q,Q,block_sub,geometric,hr,one_mul,
    show weight (9/4) (1/2) = (↑((-1:ℝ)/16):ℂ) by norm_num [weight],
    show (1/2:ℂ)^t = (↑(((1:ℝ)/2)^t):ℂ) by push_cast; rfl]
  rw [← ofReal_pow,← ofReal_mul,← ofReal_mul,sub_re,ofReal_re,ofReal_re]
  ring

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.arithmetic_eq
#print axioms FieldTarget.NewtonReview.SquareTest.adjustment
