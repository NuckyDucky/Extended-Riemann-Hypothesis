import PrefixCut

/-!
# A thin sequence of approximate measurements determines the entire function

The approximation uses one finite prefix in each of the two conjugate
branches, the Dottie square, the given entire correction at the same point
and two finite sums over ideal norms. The error constant can depend on
the candidate and the field. Even an unbounded subsequence suffices.
-/
noncomputable section
namespace FieldTarget.Prefix
open Filter Topology NumberField SuperZeta Asymptotics
open OAI.NumberTheory.ExtendedRiemannHypothesis

def value (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (roots n / ideals ℚ n) ^ Module.finrank ℚ K * ((2*x n-1) * ideals K n)

def Matches (K : Type) [Field K] [NumberField K] (H : ℂ → ℂ) : Prop :=
  Differentiable ℂ H ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∃ᶠ n : ℕ in atTop, ‖H (x n) - value K n‖ ≤ C * rate n

theorem bound (K : Type) [Field K] [NumberField K] :
    (fun n => value K n - Series.sample K (x n)) =O[atTop] rate := by
  have hQ : dedekindZeta ℚ 2 ≠ 0 := by
    have h : 1 < (2:ℂ).re := by norm_num
    rw [dedekindZeta_rat h]
    exact riemannZeta_ne_zero_of_one_lt_re h
  have hw := (root_approx.mul ((ideal_approx ℚ).inv hQ)).pow (Module.finrank ℚ K)
  have ht : Tendsto (fun n => 2*x n-1) atTop (𝓝 (2*1-1)) :=
    (x_one.const_mul 2).sub tendsto_const_nhds
  have h := (hw.mul ((Approx.exact_values ht).mul (ideal_approx K))).error
  simpa only [value,Series.sample,div_eq_mul_inv] using h

variable {K : Type} [Field K] [NumberField K] {f g H : ℂ → ℂ}

theorem precision (hf : IsContinuation K f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖Series.model K f (x n) - value K n‖ ≤ C * rate n := by
  obtain ⟨C,h⟩ := (bound K).bound
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [h,eventually_ge_atTop 8] with n he hn
  rw [Series.on_strip hf (by linarith [(strip hn).1] : 1/2 < (x n).re) (strip hn).2,
    norm_sub_rev]
  rw [Real.norm_of_nonneg (rate_pos n).le] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rate_pos n).le)

theorem distance (n : ℕ) : ‖x n - 1‖ = (n:ℝ)⁻¹ := by
  rw [x,← Complex.ofReal_one,← Complex.ofReal_sub,point,sub_right_comm,
    sub_self,zero_sub,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]

/-- A nonzero analytic germ only gives polynomial decay at these points. -/
theorem rigidity (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {C : ℝ} (hits : ∃ᶠ n : ℕ in atTop, ‖f (x n) - g (x n)‖ ≤ C * rate n) :
    f = g := by
  let h : ℂ → ℂ := fun z => f z-g z
  have ha : AnalyticAt ℂ h 1 := (hf.analyticAt 1).sub (hg.analyticAt 1)
  by_cases ht : analyticOrderAt h 1 = ⊤
  · apply AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (1:ℂ))
      (fun u _ => hf.analyticAt u) (fun u _ => hg.analyticAt u)
    exact (analyticOrderAt_eq_top.mp ht).mono fun _ he => sub_eq_zero.mp he
  obtain ⟨r,hr,hne,hfac⟩ := ha.analyticOrderAt_ne_top.mp ht
  let k := analyticOrderNatAt h 1
  have hp : 0 < ‖r 1‖/2 := half_pos (norm_pos_iff.mpr hne)
  have lower : ∀ᶠ n : ℕ in atTop, ‖r 1‖/2 < ‖r (x n)‖ :=
    (hr.continuousAt.tendsto.comp x_one).norm.eventually (lt_mem_nhds (by linarith))
  have zero : Tendsto (fun n : ℕ => C * ((n:ℝ)^k * rate n)) atTop (𝓝 0) := by
    simpa only [rate,mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one k
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C
  obtain ⟨n,good,hn,low,small,eq⟩ := (hits.and_eventually
    ((eventually_ge_atTop 1).and (lower.and ((zero.eventually (gt_mem_nhds hp)).and
      (x_one.eventually hfac))))).exists
  change ‖h (x n)‖ ≤ _ at good
  change h (x n) = (x n-1)^k • r (x n) at eq
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [eq,smul_eq_mul,norm_mul,norm_pow,distance,inv_pow,inv_mul_le_iff₀
    (by positivity)] at good
  exfalso
  exact (low.trans_le (good.trans_eq (mul_left_comm _ _ _))).not_ge small.le

theorem iff_series (K : Type) [Field K] [NumberField K] (H : ℂ → ℂ) :
    Matches K H ↔ Series.Fits K H := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨B,hB,good⟩ := precision hf
  constructor
  · rintro ⟨hd,C,_,hits⟩
    have he : H = Series.model K f := by
      apply rigidity hd (Series.entire hf) (C := C+B)
      apply (hits.and_eventually good).mono
      intro n hn
      have tri := dist_triangle (H (x n)) (value K n) (Series.model K f (x n))
      simp only [dist_eq_norm] at tri
      refine tri.trans ?_
      rw [norm_sub_rev (value K n),add_mul]
      exact add_le_add hn.1 hn.2
    rw [he]
    exact Series.model_fits hf
  · intro h
    rw [Series.identify hf h]
    exact ⟨Series.entire hf,B,hB,good.frequently⟩

theorem unique (K : Type) [Field K] [NumberField K] : ∃! H, Matches K H := by
  simp only [iff_series]
  exact Series.unique K

end FieldTarget.Prefix
end

#print axioms FieldTarget.Prefix.bound
#print axioms FieldTarget.Prefix.precision
#print axioms FieldTarget.Prefix.distance
#print axioms FieldTarget.Prefix.rigidity
#print axioms FieldTarget.Prefix.iff_series
#print axioms FieldTarget.Prefix.unique
