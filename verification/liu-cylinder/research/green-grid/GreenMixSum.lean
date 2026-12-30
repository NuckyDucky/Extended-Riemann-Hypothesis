import GreenMixBasic

noncomputable section
namespace GreenMix
open Complex MeasureTheory Set Filter Topology Deduction

theorem Signal.coeff {g : ℝ → ℝ} {Φ : ℂ → ℂ} (hP : Signal g Φ) (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    cf Φ s k =
      ∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-s * u) / (k.factorial : ℂ) := by
  unfold cf
  obtain ⟨C, hC⟩ := hP.growth
  have hev : Φ =ᶠ[𝓝 s] (fun z => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-z * u)) := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hP.laplace z hz
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_laplace g hP.meas C hC k s hs, ← integral_const_mul,
    ← integral_div]
  congr 1
  funext u
  push_cast
  have e : ((-1 : ℂ)) ^ k * (-(u : ℂ)) ^ k = (u : ℂ) ^ k := by
    rw [← mul_pow]
    ring
  calc (-1 : ℂ) ^ k * ((g u : ℂ) * (-(u : ℂ)) ^ k * cexp (-s * u)) / (k.factorial : ℂ)
      = (g u : ℂ) * ((-1 : ℂ) ^ k * (-(u : ℂ)) ^ k) * cexp (-s * u) / (k.factorial : ℂ) := by ring
    _ = (g u : ℂ) * (u : ℂ) ^ k * cexp (-s * u) / (k.factorial : ℂ) := by rw [e]

variable {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ) (Φ : ι → ℂ → ℂ)
    (h : ∀ j ∈ S, Signal (g j) (Φ j)) (l : ι → ℝ)

include h in
private theorem moment_sum (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    (∫ u in Ioi (0 : ℝ), ((∑ j ∈ S, l j * g j u : ℝ) : ℂ) * (u : ℂ)^k * cexp (-s * u)) =
    ∑ j ∈ S, (l j : ℂ) * ∫ u in Ioi (0 : ℝ), (g j u : ℂ) * (u : ℂ)^k * cexp (-s * u) := by
  have hi (j) (hj : j ∈ S) : IntegrableOn
      (fun u : ℝ => (g j u : ℂ) * (u : ℂ)^k * cexp (-s * u)) (Ioi 0) := by
    obtain ⟨C,hC⟩ := (h j hj).growth
    have hm := (h j hj).meas
    refine Integrable.mono' (Integrable.const_mul
      (iteratedDeriv_laplace_int k (s.re-2) (by linarith)) C)
      (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg] using
      iteratedDeriv_laplace_bound (g j) C hC k (s.re-2) s (by linarith) u hu
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  · intro j hj
    simpa only [mul_assoc] using (hi j hj).const_mul (l j : ℂ)

include h in
theorem signal_sum :
    Signal (fun x => ∑ j ∈ S, l j * g j x) (fun s => ∑ j ∈ S, (l j : ℂ) * Φ j s) := by
  constructor
  · exact Finset.measurable_sum S fun j hj => measurable_const.mul (h j hj).meas
  · choose! C hC using fun j hj => (h j hj).growth
    refine ⟨∑ j ∈ S, |l j| * C j, fun u hu => ?_⟩
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC j hj u hu) (abs_nonneg _)
  · intro s hs
    have he := moment_sum S g Φ h l 0 hs
    simp only [pow_zero, mul_one] at he
    exact (Finset.sum_congr rfl fun j hj => congrArg ((l j : ℂ) * ·)
      ((h j hj).laplace s hs)).trans he.symm

include h in
theorem cf_sum (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    cf (fun z => ∑ j ∈ S, (l j : ℂ) * Φ j z) s k = ∑ j ∈ S, (l j : ℂ) * cf (Φ j) s k := by
  rw [(signal_sum S g Φ h l).coeff k hs, integral_div, moment_sum S g Φ h l k hs,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(h j hj).coeff k hs, integral_div, mul_div_assoc]

include h in
theorem read_sum {σ : ℝ} (hs : 2 < σ) (γ : ℝ) (η : ℂ) (k : ℕ) :
    read (fun s => ∑ j ∈ S, (l j : ℂ) * Φ j s) σ γ η k =
      ∑ j ∈ S, l j * read (Φ j) σ γ η k := by
  have h₁ : 2 < (σ : ℂ).re := hs
  have h₂ : 2 < ((σ : ℂ) + γ * I).re := by simpa using hs
  unfold read
  rw [cf_sum S g Φ h l k h₁, cf_sum S g Φ h l k h₂, Finset.mul_sum,
    Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm η (l j : ℂ)]
  simp [Complex.mul_re, mul_add]

#print axioms Signal.coeff
#print axioms signal_sum
#print axioms cf_sum
#print axioms read_sum
end GreenMix
