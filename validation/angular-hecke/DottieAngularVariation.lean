import DottieAngularMellinTest
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace GaussianAngular73.DottieOrbit.DepthSix.Mellin

open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

/-- The two Gaussian representatives actually occurring at norm 73. -/
theorem raw_at_73 : raw 73 = 10560 * I := by
  have hs : ∀ j : Fin 73, (j.val+1)^2 + (Nat.sqrt (73-(j.val+1)^2))^2 = 73 ↔
      j.val = 2 ∨ j.val = 7 := by decide +kernel
  have hsum : raw 73 = ∑ j ∈ ({2,7} : Finset ℕ), representative 73 j := by
    unfold raw
    symm
    apply Finset.sum_subset (by decide)
    intro j hj hnot
    have ha := (hs ⟨j, Finset.mem_range.mp hj⟩).1
    have h : ¬ ((j+1)^2 + (Nat.sqrt (73-(j+1)^2))^2 = 73) := by
      intro he
      apply hnot
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ha he
    simp [representative, h]
  rw [hsum]
  have a : Nat.sqrt (73-(2+1)^2) = 8 := by decide +kernel
  have b : Nat.sqrt (73-(7+1)^2) = 3 := by decide +kernel
  simp only [Finset.sum_insert (show (2:ℕ) ∉ ({7}:Finset ℕ) by decide),
    Finset.sum_singleton, representative, a, b]
  apply Complex.ext <;> norm_num [conductor, Complex.mul_re, Complex.mul_im, pow_succ]

private def coeff (n : ℕ) := raw n / (n:ℂ)^2

private theorem value_neg_nat (N k : ℕ) :
    angularPolynomial N (-(k:ℂ)) =
      ∑ j : Fin N, coeff (j.val+1) * (((j.val+1:ℕ):ℂ))^k := by
  unfold angularPolynomial
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h : Complex.exp (Real.log ((j.val+1:ℕ):ℝ):ℂ) = ((j.val+1:ℕ):ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]
    norm_cast
  simp only [neg_neg, Complex.exp_nat_mul, h, coeff]

private theorem globally_nonconstant {N : ℕ} (hN : 73 ≤ N) (v : ℂ) :
    ¬ ∀ w, angularPolynomial N w = v := by
  intro flat
  let f (j : Fin N) : ℂ := ((j.val+1:ℕ):ℂ)
  let a (j : Fin N) : ℂ := coeff (j.val+1)*(f j-1)
  have injective : Function.Injective f := by
    intro j k h
    dsimp only [f] at h
    have e : j.val+1 = k.val+1 := by exact_mod_cast h
    exact Fin.ext (by omega)
  have cancel (k : Fin N) : (∑ j : Fin N, a j * f j ^ (k:ℕ)) = 0 := by
    have h0 := flat (-((k:ℕ):ℂ))
    have h1 := flat (-((k.val+1:ℕ):ℂ))
    rw [value_neg_nat] at h0 h1
    calc
      _ = ∑ j : Fin N, (coeff (j.val+1)* f j ^ (k.val+1) -
          coeff (j.val+1)* f j ^ k.val) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [a]
        rw [pow_succ]; ring
      _ = 0 := by rw [Finset.sum_sub_distrib, show (∑ j : Fin N, coeff (j.val+1)*f j^(k.val+1)) = v from h1,
                  show (∑ j : Fin N, coeff (j.val+1)*f j^k.val) = v from h0, sub_self]
  have allzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero injective cancel
  let i : Fin N := ⟨72, by omega⟩
  have hh := congrFun allzero i
  change (raw 73/(73:ℂ)^2)*((73:ℂ)-1) = 0 at hh
  rw [raw_at_73] at hh
  norm_num [Complex.ext_iff, Complex.mul_im, Complex.mul_re, Complex.div_im, Complex.div_re,
    Complex.normSq_apply] at hh

/-- The nonzero norm-73 coefficient forces the real projection to vary
on every open disk of positive radius as soon as the cutoff includes 73. -/
theorem real_part_varies {N : ℕ} (hN : 73 ≤ N) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ Metric.ball c r, ∃ v ∈ Metric.ball c r,
      (angularPolynomial N u).re ≠ (angularPolynomial N v).re := by
  by_contra! flat
  have ha : AnalyticOnNhd ℂ (angularPolynomial N) univ := by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
    unfold angularPolynomial
    fun_prop
  have hc := Metric.mem_ball_self hr (x := c)
  have hre (w : ℂ) (hw : w ∈ Metric.ball c r) :
      (angularPolynomial N w).re = (angularPolynomial N c).re := flat w hw c hc
  obtain ⟨v,hv⟩ := (ha.mono (subset_univ (Metric.ball c r))).eq_const_of_re_eq_const
    hre Metric.isOpen_ball (Metric.isConnected_ball hr)
  have he : angularPolynomial N =ᶠ[𝓝 c] (fun _ => v) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds c hr) hv
  have hglobal := ha.eq_of_eventuallyEq analyticOnNhd_const he
  exact globally_nonconstant hN v (congrFun hglobal)

theorem depth_six_real_varies : ∃ u ∈ Metric.ball center radius,
    ∃ v ∈ Metric.ball center radius,
      (angularPolynomial 262144 u).re ≠ (angularPolynomial 262144 v).re :=
  real_part_varies (by norm_num) center (disk_parameters.2.2 ▸ by norm_num)

private theorem distinct_of_varies (P : ℂ → ℂ) (hdiff : Differentiable ℂ P)
    (varies : ∃ u ∈ Metric.ball center radius, ∃ v ∈ Metric.ball center radius, (P u).re ≠ (P v).re)
    (N : ℕ) : ∃ j ≥ N, ∃ k ≥ N, (P (point (primeMark^j))).re ≠ (P (point (primeMark^k))).re := by
  by_contra! flat
  let b := (P (point (primeMark^N))).re
  have same (k : ℕ) : (P (point (primeMark^(N+k)))).re = b :=
    flat _ (Nat.le_add_right N k) _ le_rfl
  have pin (z : ℂ) (hz : z ∈ Metric.ball center radius) : (P z).re = b := by
    let F (w : ℂ) := P w-P z
    have hF : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0:ℝ) 1) :=
      (hdiff.sub_const (P z)).differentiableOn
    have zero : F z = 0 := sub_self _
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · apply (dottie_disk_from_prime_tail (axis := -I) N hF (sub_pos.mpr h) _
        (Metric.ball_subset_closedBall hz)) zero
      intro k
      change (-I * (P (point (primeMark^(N+k))) - P z)).im ≤ -(b-(P z).re)
      simp [Complex.mul_im, same]
    · apply (dottie_disk_from_prime_tail (axis := I) N hF (sub_pos.mpr h) _
        (Metric.ball_subset_closedBall hz)) zero
      intro k
      change (I * (P (point (primeMark^(N+k))) - P z)).im ≤ -((P z).re-b)
      simp [Complex.mul_im, same]
  obtain ⟨u,hu,v,hv,hd⟩ := varies
  exact hd ((pin u hu).trans (pin v hv).symm)

/-- Every tail of the actual norm-73 angular orbit detects a change in the
real reading. A constant projected boundary would pin every interior point,
by applying Dottie's signed theorem to P(w)-P(u) at its known zero u. -/
theorem distinct_power_readings (N : ℕ) :
    ∃ j ≥ N, ∃ k ≥ N, (angularPolynomial 262144 (point (primeMark^j))).re ≠
      (angularPolynomial 262144 (point (primeMark^k))).re := by
  exact distinct_of_varies (angularPolynomial 262144) (by unfold angularPolynomial; fun_prop)
    depth_six_real_varies N

/-- In the project's one-complex-slot reading, the quaternion algebra map
preserves every multiplication and sum of the finite polynomial. -/
theorem painted_polynomial (N : ℕ) (w : ℂ) :
    Quaternion.ofComplex (angularPolynomial N w) =
      ∑ j ∈ Finset.range N, let n := j+1
        Quaternion.ofComplex (raw n/(n:ℂ)^2) *
        Quaternion.ofComplex (Complex.exp (-w*(Real.log (n:ℝ):ℂ))) := by
  simp only [angularPolynomial, map_sum, map_mul]

theorem painted_readout (N : ℕ) (w : ℂ) :
    let z := angularPolynomial N w
    let q := Quaternion.ofComplex z
    q.re = z.re ∧ q.imI = z.im ∧ q.imJ = 0 ∧ q.imK = 0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def slotJ : Quaternion ℝ := ⟨0,0,1,0⟩

/-- Store the two signed angular contributions in the two original complex
slots. Multiplying both place values by the same spectral factor t keeps
them separately readable. -/
theorem ordered_quaternion_73 (t : ℂ) :
    let a := (primeMark:ℂ) * t
    let b := (-conj (primeMark:ℂ)) * t
    let q : Quaternion ℝ := Quaternion.ofComplex a + Quaternion.ofComplex b * slotJ
    (⟨q.re,q.imI⟩:ℂ) = a ∧ (⟨q.imJ,q.imK⟩:ℂ) = b ∧
      a+b = (10560*I/5329)*t := by
  have hslots (x y : ℂ) :
      Quaternion.ofComplex x + Quaternion.ofComplex y * slotJ =
        (⟨x.re,x.im,y.re,y.im⟩ : Quaternion ℝ) := by
    apply Quaternion.ext
    · rw [Quaternion.re_add, Quaternion.re_mul]
      change x.re + (y.re*0-y.im*0-0*1-0*0) = x.re
      ring
    · rw [Quaternion.imI_add, Quaternion.imI_mul]
      change x.im + (y.re*0+y.im*0+0*0-0*1) = x.im
      ring
    · rw [Quaternion.imJ_add, Quaternion.imJ_mul]
      change 0 + (y.re*1-y.im*0+0*0+0*0) = y.re
      ring
    · rw [Quaternion.imK_add, Quaternion.imK_mul]
      change 0 + (y.re*0+y.im*1-0*0+0*0) = y.im
      ring
  dsimp only
  rw [hslots]
  refine ⟨rfl,rfl,?_⟩
  rw [show (primeMark:ℂ) = (721+5280*I)/5329 from fourth_value]
  simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I]
  ring

#print axioms raw_at_73
#print axioms real_part_varies
#print axioms depth_six_real_varies
#print axioms distinct_power_readings
#print axioms painted_polynomial
#print axioms painted_readout
#print axioms ordered_quaternion_73

end
end GaussianAngular73.DottieOrbit.DepthSix.Mellin
