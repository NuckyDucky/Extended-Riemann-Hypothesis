import Mathlib.Analysis.Complex.Poisson
import Mathlib.Tactic

noncomputable section
open Complex Real Metric MeasureTheory Finset
open scoped ComplexConjugate
namespace OrbFourier

abbrev q : ℂ := 1/2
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
  simpa [q,show conj (2:ℂ) = 2 by rw [one_add_one_eq_two.symm,map_add,map_one]] using he

theorem weight (z : ℂ) (hz : ‖z‖ = 1) :
    K z = (1-(1/2:ℝ)^2)/‖1-q*z‖^2 := by
  have hu : z * conj z = 1 := by rw [mul_conj',hz]; norm_num
  have hd : ‖z-q‖ = ‖1-q*z‖ := by
    calc
      _ = ‖z * conj (z-q)‖ := by rw [norm_mul,norm_conj,hz,one_mul]
      _ = _ := by rw [map_sub,mul_sub,hu]; simp [q,mul_comm,show conj (2:ℂ) = 2 by rw [one_add_one_eq_two.symm,map_add,map_one]]
  unfold K
  rw [poissonKernel_def,sub_zero,sub_zero,hz,hd]
  norm_num [q]

def term (a : ℕ → ℂ) (i j : ℕ) := (a i * conj (a j)) • pair i j

theorem energy (a : ℕ → ℂ) (s : Finset ℕ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * conj (a j) * q^(i-j+(j-i))) =
      circleAverage (fun z : ℂ => ((‖∑ i ∈ s, a i * z^i‖^2 *
         ((1-(1/2:ℝ)^2)/‖1-q*z‖^2) : ℝ) : ℂ)) 0 1 := by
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

#print axioms moment
#print axioms weight
#print axioms energy
end OrbFourier


