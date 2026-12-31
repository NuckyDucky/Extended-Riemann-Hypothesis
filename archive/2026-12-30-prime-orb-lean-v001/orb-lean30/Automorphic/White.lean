import Mathlib.Analysis.Complex.Poisson
import Mathlib.Tactic

noncomputable section
open Complex Real Metric MeasureTheory Finset
open scoped ComplexConjugate
namespace OrbFlat

abbrev q : ℂ := 0
abbrev K := poissonKernel 0 q

theorem inside : q ∈ ball (0:ℂ) 1 := by
  norm_num [q,mem_ball]
theorem cont : ContinuousOn K (sphere 0 |(1:ℝ)|) := by
  apply continuousOn_poissonKernel_sphere
  norm_num [q,mem_sphere]

theorem monomial (n : ℕ) :
    circleAverage (fun z => K z • z^n) 0 1 = q^n := by
  have h : Differentiable ℂ (fun z : ℂ => z^n) := by fun_prop
  exact h.diffContOnCl.circleAverage_poissonKernel_smul inside

def pair (i j : ℕ) (z : ℂ) := K z • (z^i * conj (z^j))

theorem integrable (i j : ℕ) : CircleIntegrable (pair i j) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  exact cont.smul (show ContinuousOn (fun z : ℂ => z^i * conj (z^j)) (sphere 0 |(1:ℝ)|) by fun_prop)

theorem moment_ge (i j : ℕ) (h : j ≤ i) :
    circleAverage (pair i j) 0 1 = q^(i-j) := by
  rw [← monomial]
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have hu : z * conj z = 1 := by rw [mul_conj',hn]; norm_num
  unfold pair
  rw [show z^i = z^(i-j)*z^j by rw [← pow_add,Nat.sub_add_cancel h],
    mul_assoc, map_pow, ← mul_pow, hu, one_pow,mul_one]

theorem moment (i j : ℕ) :
    circleAverage (pair i j) 0 1 = q^(i-j+(j-i)) := by
  rcases le_total j i with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,moment_ge _ _ h]
  rw [Nat.sub_eq_zero_of_le h,zero_add]
  have he := (conjCLE : ℂ →L[ℝ] ℂ).circleAverage_comp_comm (integrable j i)
  rw [moment_ge _ _ h] at he
  have hf : (conjCLE : ℂ →L[ℝ] ℂ) ∘ pair j i = pair i j := by
    funext z
    simp [pair,Complex.real_smul,mul_comm]
  rw [hf] at he
  simpa [q] using he

theorem weight (z : ℂ) (hz : ‖z‖ = 1) :
    K z = (1-(0:ℝ)^2)/‖1-q*z‖^2 := by
  have hu : z * conj z = 1 := by rw [mul_conj',hz]; norm_num
  have hd : ‖z-q‖ = ‖1-q*z‖ := by
    calc
      _ = ‖z * conj (z-q)‖ := by rw [norm_mul,norm_conj,hz,one_mul]
      _ = _ := by rw [map_sub,mul_sub,hu]; simp [q]
  unfold K
  rw [poissonKernel_def,sub_zero,sub_zero,hz,hd]
  norm_num

def term (a : ℕ → ℂ) (i j : ℕ) := (a i * conj (a j)) • pair i j

theorem energy (a : ℕ → ℂ) (s : Finset ℕ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * conj (a j) * q^(i-j+(j-i))) =
      circleAverage (fun z : ℂ => ((‖∑ i ∈ s, a i * z^i‖^2 *
         ((1-(0:ℝ)^2)/‖1-q*z‖^2) : ℝ) : ℂ)) 0 1 := by
  have ht (i j : ℕ) : CircleIntegrable (term a i j) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    exact ((continuousOn_const (c := a i * conj (a j))).smul (cont.smul (show ContinuousOn (fun z : ℂ => z^i * conj (z^j)) (sphere 0 |(1:ℝ)|) by fun_prop)))
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, circleAverage (term a i j) 0 1 := by
      simp only [term,circleAverage_smul,moment,smul_eq_mul]
    _ = circleAverage (∑ i ∈ s, ∑ j ∈ s, term a i j) 0 1 := by
      rw [circleAverage_sum (fun i _ => CircleIntegrable.sum s (fun j _ => ht i j))]
      simp_rw [circleAverage_sum (fun j _ => ht _ j)]
    _ = _ := by
      apply circleAverage_congr_sphere
      intro z hz
      have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      dsimp only
      rw [← weight z hn,ofReal_mul,ofReal_pow,← mul_conj',map_sum]
      simp only [Finset.sum_apply,term,Pi.smul_apply,pair,Complex.real_smul,smul_eq_mul,
        sum_mul,mul_sum,map_mul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring




end OrbFlat



namespace OrbWhite

def poly (a : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) := ∑ i ∈ s, a i * z^i
theorem parseval (a : ℕ → ℂ) (s : Finset ℕ) :
    circleAverage (fun z => (↑(‖poly a s z‖^2) : ℂ)) 0 1 =
      ∑ i ∈ s, (↑(‖a i‖^2) : ℂ) := by
  have e := OrbFlat.energy a s
  simp only [OrbFlat.q,zero_mul,sub_zero,norm_one,one_pow,div_one,mul_one,
    zero_pow (by decide : (2:ℕ)≠0)] at e
  unfold poly
  rw [← e]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · simp [mul_conj']
  · intro j _ h
    rw [zero_pow (by omega : i-j+(j-i) ≠ 0),mul_zero]

def weight (z : ℂ) := (1-(1/2:ℝ)^2)/‖1-(1/2:ℂ)*z‖^2
theorem cancel (z : ℂ) (hz : ‖z‖=1) :
    ‖z-2‖^2 * weight z = 3 := by
  have hn : z-2 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hz
    norm_num at hz
  unfold weight
  rw [show 1-(1/2:ℂ)*z=(-1/2:ℂ)*(z-2) by ring,norm_mul]
  have hp := norm_ne_zero_iff.mpr hn
  norm_num
  field_simp
  <;> ring

theorem white (a : ℕ → ℂ) (s : Finset ℕ) :
    circleAverage (fun z : ℂ => (↑(‖(z-2)*poly a s z‖^2 * weight z) : ℂ)) 0 1 =
      3 * ∑ i ∈ s, (↑(‖a i‖^2) : ℂ) := by
  rw [← parseval]
  change _ = (3:ℂ) • circleAverage (fun z => (↑(‖poly a s z‖^2) : ℂ)) 0 1
  rw [← circleAverage_smul]
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖=1 := by simpa [mem_sphere] using hz
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  rw [mul_right_comm,cancel z hn,ofReal_mul]
  norm_num
#print axioms parseval
#print axioms cancel
#print axioms white
end OrbWhite

namespace OrbWhite
theorem bounds (z : ℂ) (hz : ‖z‖ = 1) : 1/3 ≤ weight z ∧ weight z ≤ 3 := by
  have hi := norm_sub_le z (2:ℂ)
  have lo := norm_sub_norm_le (2:ℂ) z
  rw [norm_sub_rev] at lo
  norm_num [hz] at hi lo
  have he := cancel z hz
  have ha : 1 ≤ ‖z-2‖^2 := by nlinarith
  have hb : ‖z-2‖^2 ≤ 9 := by nlinarith [norm_nonneg (z-2)]
  have hw : 0 ≤ weight z := by unfold weight; norm_num; positivity
  constructor <;> nlinarith
#print axioms bounds
end OrbWhite
