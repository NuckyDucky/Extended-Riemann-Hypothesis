import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-! Mellin transform of a prime-box cell. The prime-cylinder files use u=log x
and signed density b exp(-u/2) for a cell with raw sextic score b. -/
namespace SuperZeta.PrimeCylinderMellin
noncomputable section
open Complex MeasureTheory
open scoped Interval

def spectral (T : ℝ) : ℂ := ⟨1/2,2*T⟩

/-- Signed volume modulated by the phase at ordinary spectral input w=2s. -/
def cell (b l r T : ℝ) : ℂ :=
  ∫ u in l..r, (b:ℂ)*Complex.exp (-(spectral T)*(u:ℂ))

private lemma spectral_ne (T : ℝ) : spectral T ≠ 0 := by
  intro e
  have h := congrArg Complex.re e
  norm_num [spectral] at h

theorem cell_closed (b l r T : ℝ) :
    cell b l r T = (b:ℂ)*(Complex.exp (-(spectral T)*(l:ℂ)) -
      Complex.exp (-(spectral T)*(r:ℂ))) / spectral T := by
  let w := spectral T
  have hw : w ≠ 0 := spectral_ne T
  let F (z : ℂ) := -(b:ℂ)*Complex.exp (-w*z)/w
  have df (u : ℝ) : HasDerivAt (fun x : ℝ => F (x:ℂ))
      ((b:ℂ)*Complex.exp (-w*(u:ℂ))) u := by
    have hd := ((((hasDerivAt_id (u:ℂ)).const_mul (-w)).cexp.const_mul (-(b:ℂ))).div_const w).comp_ofReal
    simp only [id_eq] at hd
    convert hd using 1
    field_simp [hw]
  change (∫ u in l..r, (b:ℂ)*Complex.exp (-w*(u:ℂ))) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => df u)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  dsimp only [F,w]
  ring

/-- At frequency zero each signed cell agrees with the difference of the
positive and negative disk volumes, in the cylinder's log-cutoff coordinates. -/
theorem zero_height (b l r : ℝ) :
    cell b l r 0 = ((2*b*(Real.exp (-l/2) - Real.exp (-r/2)) : ℝ):ℂ) := by
  have h (u : ℝ) : -(spectral 0)*(u:ℂ) = ((-u/2:ℝ):ℂ) := by
    apply Complex.ext <;> norm_num [spectral, mul_re,mul_im]
    ring
  have hz : spectral 0 = (1/2:ℂ) := by apply Complex.ext <;> norm_num [spectral]
  rw [cell_closed,h l,h r,hz,← Complex.ofReal_exp,← Complex.ofReal_exp]
  push_cast
  ring

/-- One prime of raw weight b occupies the whole cutoff interval p < x ≤ 2p. -/
theorem complete_prime_cell (b p T : ℝ) (hp : 0 < p) :
    cell b (Real.log p) (Real.log (2*p)) T =
      (b:ℂ)*(p:ℂ)^(-(spectral T))*(1-(2:ℂ)^(-(spectral T)))/spectral T := by
  have power (x : ℝ) (hx : 0 < x) :
      Complex.exp (-(spectral T)*(Real.log x:ℂ)) = (x:ℂ)^(-(spectral T)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.ofReal_log hx.le,mul_comm]
  rw [cell_closed,power _ hp,power _ (by positivity),Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.le]
  push_cast
  ring

theorem finite_prime_transform {ι : Type*} (P : Finset ι) (weight prime : ι → ℝ)
    (positive : ∀ j ∈ P, 0 < prime j) (T : ℝ) :
    (∑ j ∈ P, cell (weight j) (Real.log (prime j)) (Real.log (2*prime j)) T) =
      ((1-(2:ℂ)^(-(spectral T)))/spectral T) *
      ∑ j ∈ P, (weight j:ℂ)*(prime j:ℂ)^(-(spectral T)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [complete_prime_cell _ _ _ (positive j hj)]
  ring

#print axioms cell_closed
#print axioms zero_height
#print axioms complete_prime_cell
#print axioms finite_prime_transform
end
end SuperZeta.PrimeCylinderMellin
