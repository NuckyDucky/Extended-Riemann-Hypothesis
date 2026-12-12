import DottieModulusStrip
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact local replay of stable-ports/lean/SuperZeta/PrimeCylinderMellin.lean,
with fully qualified audit names. Mellin transform of a prime-box cell. The prime-cylinder files use u=log x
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

#print axioms SuperZeta.PrimeCylinderMellin.cell_closed
#print axioms SuperZeta.PrimeCylinderMellin.zero_height
#print axioms SuperZeta.PrimeCylinderMellin.complete_prime_cell
#print axioms SuperZeta.PrimeCylinderMellin.finite_prime_transform
end
end SuperZeta.PrimeCylinderMellin

/-! Phase normalization. The Dottie clock H is read at T = H/2 when
the ordinary Mellin frequency is H. Feeding H directly to spectral
squares the phase. This is a statement about the log-step d. -/
namespace FieldTarget.PrimePairs.Spire
open Finset SuperZeta.StirlingCorrection SuperZeta.PrimeCylinderMellin
open scoped Classical
noncomputable section

def phase (T d : ℝ) : ℂ := Complex.exp (-(((spectral T).im * d : ℝ) : ℂ) * Complex.I)
def clock (p k : ℕ) (d : ℝ) := phase (dottieModulusHeight p k d / 2) d

theorem phase_double (T d : ℝ) : phase T d = (phase (T/2) d)^2 := by
  unfold phase spectral
  rw [sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem clock_returns {p : ℕ} (hp : p ≠ 0) (k n : ℕ) {d : ℝ} (hd : d ≠ 0) :
    (clock p k d)^n = 1 ↔ p ∣ n*k := by
  have hi : (spectral (dottieModulusHeight p k d / 2)).im * d =
      2*Real.pi*(k:ℝ)/(p:ℝ) := by
    change 2 * (dottieModulusHeight p k d / 2) * d = _
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),dottieModulusHeight,div_mul_cancel₀ _ hd]
  rw [clock,phase,hi,← Complex.exp_nat_mul]
  have he : (n:ℂ) * (-((2*Real.pi*(k:ℝ)/(p:ℝ) : ℝ):ℂ) * Complex.I) =
      -(2 * (Real.pi:ℂ) * Complex.I * ((n*k:ℕ):ℂ) / (p:ℂ)) := by
    push_cast
    ring
  rw [he,Complex.exp_neg,inv_eq_one]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp

theorem clock_pair {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {d : ℝ} (hd : d ≠ 0)
    (j : ℕ) : ((clock m 1 d)^j = 1 ∧ (clock n 1 d)^j = 1) ↔ Nat.lcm m n ∣ j := by
  rw [clock_returns hm _ _ hd,clock_returns hn _ _ hd,mul_one,Nat.lcm_dvd_iff]

theorem alias_two_three {d : ℝ} (hd : d ≠ 0) :
    clock 2 1 d ≠ 1 ∧ phase (dottieModulusHeight 2 1 d) d = 1 ∧
    clock 3 1 d ≠ 1 ∧ phase (dottieModulusHeight 3 1 d) d * clock 3 1 d = 1 := by
  have ht : (clock 2 1 d)^1 ≠ 1 :=
    mt (clock_returns (by decide : 2 ≠ 0) 1 1 hd).mp (by decide)
  have hr : (clock 3 1 d)^1 ≠ 1 :=
    mt (clock_returns (by decide : 3 ≠ 0) 1 1 hd).mp (by decide)
  rw [pow_one] at ht hr
  refine ⟨ht,?_,hr,?_⟩
  · rw [phase_double]
    exact (clock_returns (by decide : 2 ≠ 0) 1 2 hd).mpr (by decide)
  · rw [phase_double]
    change (clock 3 1 d)^2 * clock 3 1 d = 1
    rw [← pow_succ]
    exact (clock_returns (by decide : 3 ≠ 0) 1 3 hd).mpr (by decide)

theorem dottie_320_alias {d : ℝ} (hd : d ≠ 0) :
    (clock 320 1 d)^160 ≠ 1 ∧ (clock 320 1 d)^320 = 1 ∧
    (phase (dottieModulusHeight 320 1 d) d)^160 = 1 := by
  refine ⟨mt (clock_returns (by decide : 320 ≠ 0) 1 160 hd).mp (by decide),
    (clock_returns (by decide : 320 ≠ 0) 1 320 hd).mpr (by decide),?_⟩
  rw [phase_double,← pow_mul]
  exact (clock_returns (by decide : 320 ≠ 0) 1 (2*160) hd).mpr (by decide)

/-- Two arbitrary binary tests. Only the signs enter. This does not
require the moduli to be relatively prime or the tests independent. -/
def signOf (P : Prop) : ℝ := if P then 1 else -1

theorem four_cell (P Q : Prop) (b l r T : ℝ) :
    cell b l r T + cell (b*signOf P) l r T + cell (b*signOf Q) l r T +
      cell (b*signOf P*signOf Q) l r T =
    if P ∧ Q then 4 * cell b l r T else 0 := by
  by_cases h : P <;> by_cases k : Q <;>
    simp [signOf,h,k,cell_closed] <;> ring

theorem arbitrary_moduli (s : Finset ℕ) (m n a b : ℕ)
    (w l r : ℕ → ℝ) (T : ℝ) :
    ∑ p ∈ s, (cell (w p) (l p) (r p) T +
      cell (w p*signOf (p%m=a)) (l p) (r p) T +
      cell (w p*signOf (p%n=b)) (l p) (r p) T +
      cell (w p*signOf (p%m=a)*signOf (p%n=b)) (l p) (r p) T) =
    4 * ∑ p ∈ s.filter (fun p => p%m=a ∧ p%n=b), cell (w p) (l p) (r p) T := by
  rw [mul_sum,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [four_cell]
  split_ifs <;> rfl

theorem dottie_filtered_prime_transform (s : Finset ℕ) (m n a b P k : ℕ) (x y : ℝ)
    (w : ℕ → ℝ) (hs : ∀ p ∈ s, 0 < p) :
    let T := dottieModulusHeight P k (dottieLogModulus x y) / 2
    let B := fun p : ℕ => Real.log (p:ℝ)
    let E := fun p : ℕ => Real.log (2*(p:ℝ))
    ∑ p ∈ s, (cell (w p) (B p) (E p) T +
      cell (w p*signOf (p%m=a)) (B p) (E p) T +
      cell (w p*signOf (p%n=b)) (B p) (E p) T +
      cell (w p*signOf (p%m=a)*signOf (p%n=b)) (B p) (E p) T) =
    4 * (((1-(2:ℂ)^(-(spectral T)))/spectral T) *
      ∑ p ∈ s.filter (fun p => p%m=a ∧ p%n=b), (w p:ℂ)*(p:ℂ)^(-(spectral T))) := by
  intro T B E
  rw [arbitrary_moduli]
  exact congrArg (fun z : ℂ => 4*z)
    (finite_prime_transform _ w (fun p : ℕ => (p:ℝ))
      (fun p hp => Nat.cast_pos.mpr (hs p (mem_filter.mp hp).1)) T)

end
end FieldTarget.PrimePairs.Spire

#print axioms FieldTarget.PrimePairs.Spire.phase_double
#print axioms FieldTarget.PrimePairs.Spire.clock_returns
#print axioms FieldTarget.PrimePairs.Spire.clock_pair
#print axioms FieldTarget.PrimePairs.Spire.alias_two_three
#print axioms FieldTarget.PrimePairs.Spire.dottie_320_alias
#print axioms FieldTarget.PrimePairs.Spire.four_cell
#print axioms FieldTarget.PrimePairs.Spire.arbitrary_moduli
#print axioms FieldTarget.PrimePairs.Spire.dottie_filtered_prime_transform
