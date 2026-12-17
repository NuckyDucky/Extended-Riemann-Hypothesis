import SquarePrimeResponse
import SquareVanishing

/-! A comparison involving only the discriminant, archimedean factors and
prime ideal powers. Both sides use convergent expansions at s = 2. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open Complex Filter Topology NumberField Finset
open DedekindZetaZeroFree.AbelianQuotient
open ArtinPrimitiveRootsConjecture SpectralReview EndpointReview

variable (K : Type) [Field K] [NumberField K]

def archBase (x : ℂ) := zetaGammaFactor K (rightPoint x)

theorem arch_analytic : AnalyticAt ℂ (archBase K) (9/4) ∧ archBase K (9/4) ≠ 0 := by
  have h := zetaGammaReciprocal_mul_factor K 2 (by norm_num)
  have hr : zetaGammaReciprocal K 2 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hg : AnalyticAt ℂ (zetaGammaFactor K) 2 := by
    apply (((zetaGammaReciprocal_differentiable K).analyticAt 2).inv hr).congr
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1 < (2:ℂ).re))] with s hs
    have hr' := zetaGammaReciprocal_mul_factor K s hs
    change (zetaGammaReciprocal K s)⁻¹ = zetaGammaFactor K s
    rw [← one_div,div_eq_iff (left_ne_zero_of_mul_eq_one hr'),mul_comm]
    exact hr'.symm
  constructor
  · have hh : AnalyticAt ℂ (zetaGammaFactor K) (rightPoint (9/4)) := by
      rw [right_center]; exact hg
    exact hh.comp right_analytic
  · rw [archBase,right_center]
    exact right_ne_zero_of_mul_eq_one h

theorem zeta_analytic : AnalyticAt ℂ (dedekindZeta K) 2 := by
  obtain ⟨F,hf,hm⟩ := PaintBlock.entire_solution K
  have h : AnalyticAt ℂ (fun s : ℂ => s - 1) 2 := by fun_prop
  apply ((hf.analyticAt 2).div h (by norm_num)).congr
  filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1 < (2:ℂ).re))] with s hs
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  simp only [Pi.div_apply,hm s hs,mul_div_cancel_left₀ _ hn]

theorem arch_slope : AnalyticAt ℂ (slope (archBase K) (9/4)) 0 := by
  let g := fun z : ℂ => ((9/4:ℝ):ℂ)-z
  have hg : AnalyticAt ℂ g 0 := by unfold g; fun_prop
  have hx : AnalyticAt ℂ (logDeriv (archBase K)) (g 0) := by
    simp only [g,ofReal_div,ofReal_ofNat,sub_zero]
    obtain ⟨ha,hn⟩ := arch_analytic K
    exact ha.deriv.div ha hn
  exact hx.comp hg

theorem split_slope : slope (eulerGamma K) (9/4) =ᶠ[𝓝 0]
    slope (archBase K) (9/4) - piece (primeSlope K) 1 0 := by
  have hd : Tendsto (fun z : ℂ => 9/4-z) (𝓝 0) (𝓝 (9/4)) := by
    have ht : ContinuousAt (fun z : ℂ => 9/4-z) 0 := by fun_prop
    simpa only [sub_zero] using ht.tendsto
  have hh : Tendsto (fun z : ℂ => rightPoint (9/4-z)) (𝓝 0) (𝓝 2) := by
    rw [← right_center]
    exact right_analytic.continuousAt.tendsto.comp hd
  obtain ⟨ha,hn⟩ := arch_analytic K
  have hz := zeta_analytic K
  filter_upwards [hd.eventually right_analytic.eventually_analyticAt,
    hd.eventually ha.eventually_analyticAt, hd.eventually (ha.continuousAt.eventually_ne hn),
    hh.eventually hz.eventually_analyticAt,
    hh.eventually (hz.continuousAt.eventually_ne (PrimeEdge.zeta_right K (by norm_num))),
    u_deriv] with z hr hg hne hZ hZn hu
  have he : deriv rightPoint (9/4-z) = w z := by
    have ht := ((hr.differentiableAt.hasDerivAt.comp z
      ((hasDerivAt_id' z).const_sub (9/4:ℂ))).const_sub 2).unique hu
    simpa using ht
  simp only [slope,ofReal_div,ofReal_ofNat,Pi.sub_apply]
  change logDeriv (archBase K * (dedekindZeta K ∘ rightPoint)) (9/4-z) = _
  rw [logDeriv_mul _ hne hZn hg.differentiableAt (hZ.differentiableAt.comp _ hr.differentiableAt),
    logDeriv_comp hZ.differentiableAt hr.differentiableAt,he]
  simp only [piece,iteratedDeriv_zero,pow_one,primeSlope,u,sub_sub_cancel]
  ring

def archCoeff (n : ℕ) : ℝ := (sequence (archBase K) (9/4) n).re

theorem arithmetic_primes (n : ℕ) :
    HasSum (fun p : Newton.Powers K => Newton.mass K 2 p * coeffWeight n (Newton.rate K p))
      (archCoeff K n - (arithmetic K n).re) := by
  have h := Newton.coeff_eq (split_slope K) n
  rw [Newton.coeff,Newton.coeff,
    iteratedDeriv_sub (arch_slope K).contDiffAt
      (piece_analytic (prime_coeff K).1 1 0).contDiffAt,mul_sub] at h
  change arithmetic K n = sequence (archBase K) (9/4) n -
    Newton.coeff (piece (primeSlope K) 1 0) n at h
  rw [h,sub_re,archCoeff,sub_sub_cancel]
  exact prime_weight K n

def stencil (d : ℕ → ℝ) (m : ℕ) : ℝ :=
  d m - 25/4 * d (m+1) + 13 * d (m+2) - 9 * d (m+3)

def primeKernel (m : ℕ) (t : ℝ) := stencil (fun n => coeffWeight n t) m

theorem difference_primes (m : ℕ) :
    HasSum (fun p : Newton.Powers K => Newton.mass K 2 p * primeKernel m (Newton.rate K p))
      (stencil (archCoeff K) m - difference K m) := by
  have h := ((((arithmetic_primes K m).sub
    ((arithmetic_primes K (m+1)).mul_left (25/4))).add
      ((arithmetic_primes K (m+2)).mul_left 13)).sub ((arithmetic_primes K (m+3)).mul_left 9))
  have he : stencil (archCoeff K) m - difference K m =
      (archCoeff K m - (arithmetic K m).re) -
      25/4 * (archCoeff K (m+1) - (arithmetic K (m+1)).re) +
      13 * (archCoeff K (m+2) - (arithmetic K (m+2)).re) -
      9 * (archCoeff K (m+3) - (arithmetic K (m+3)).re) := by
    unfold stencil difference
    ring
  rw [he]
  refine h.congr_fun fun p => ?_
  unfold primeKernel stencil
  ring

def reading (N : ℕ) (p : ℕ → ℝ) (b : ℕ → ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, p i * p j * b (i+j)

def primeValue (N : ℕ) (p : ℕ → ℝ) (t : ℝ) :=
  reading N p (fun m => primeKernel m t)

def archValue (N : ℕ) (p : ℕ → ℝ) := reading N p (stencil (archCoeff K))

def total (N : ℕ) (p : ℕ → ℝ) :=
  ∑' v : Newton.Powers K, Newton.mass K 2 v * primeValue N p (Newton.rate K v)

theorem difference_value (N : ℕ) (p : ℕ → ℝ) :
    reading N p (difference K) = PoleShift.fresh K N p := by
  unfold PoleShift.fresh
  rw [← fresh_value,fresh_form]
  simp only [reading,← Fin.sum_univ_eq_sum_range, Matrix.mulVec, dotProduct, Finset.mul_sum,
    freshMatrix, Matrix.of_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem prime_comparison (N : ℕ) (p : ℕ → ℝ) :
    HasSum (fun v : Newton.Powers K => Newton.mass K 2 v * primeValue N p (Newton.rate K v))
      (archValue K N p - PoleShift.fresh K N p) := by
  have h := hasSum_sum (s:=range N) fun i _ =>
    hasSum_sum (s:=range N) fun j _ =>
      (difference_primes K (i+j)).mul_left (p i * p j)
  rw [← difference_value,archValue,reading,reading,← sum_sub_distrib]
  simp only [← sum_sub_distrib,← mul_sub]
  refine h.congr_fun fun v => ?_
  simp only [primeValue,reading,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem prime_balance (N : ℕ) (p : ℕ → ℝ) :
    PoleShift.fresh K N p = archValue K N p - total K N p := by
  rw [total,(prime_comparison K N p).tsum_eq,sub_sub_cancel]

def Comparison : Prop := ∀ (N : ℕ) (p : ℕ → ℝ), total K N p ≤ archValue K N p

theorem field_iff_prime : DedekindZetaRH K ↔ Comparison K := by
  rw [field_iff_fresh]
  unfold Comparison
  refine forall_congr' fun N => forall_congr' fun p => ?_
  rw [fresh_value]
  change 0 ≤ PoleShift.fresh K N p ↔ _
  rw [prime_balance,sub_nonneg]

theorem statement_iff_prime :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L], Comparison L :=
  ⟨fun h L _ _ => (field_iff_prime L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_prime L).mpr (h L))⟩

#print axioms prime_comparison
#print axioms statement_iff_prime

end FieldTarget.NewtonReview.SquareTest.PrimeExpansion
end
