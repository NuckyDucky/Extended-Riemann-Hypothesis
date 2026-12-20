import SquarePrimeTail

/-!
The arithmetic input to the pair recurrence. At index n we use all
prime-ideal powers with log norm at most n log 2. The error is uniform
over every Taylor index. The constants do not involve zero locations.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open NewtonReview.SquareTest NewtonReview.SquareTest.PrimeExpansion
open NewtonReview.SquareTest.SpectralReview
open Filter Topology NumberField Finset
open DedekindZetaZeroFree.Odlyzko
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def finiteMoment (T : ℝ) (l : ℕ) : ℝ :=
  stencil (archCoeff K) l -
    ∑ v ∈ throughRate K T, Newton.mass K 2 v * primeKernel l (Newton.rate K v)

theorem one_power {T : ℝ} (j : ℕ) (v : Newton.Powers K) (h : T ≤ Newton.rate K v) :
    |Newton.mass K 2 v * primeKernel j (Newton.rate K v)| ≤
      Newton.mass K (51/50) v * (5 * Real.exp (-(12/25)*T)) := by
  rw [abs_mul,abs_of_nonneg (Newton.mass_pos K _ _)]
  have hv := PrimeExpansion.kernel_bound (Newton.rate_pos K v) j
  have hw := hv.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)))
  refine (mul_le_mul_of_nonneg_left hw (Newton.mass_pos K _ _)).trans ?_
  let t := Newton.rate K v
  let l := Real.log (primeIdealNorm K v.1)
  have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (one_lt_primeIdealNorm K v.1).le)
  have e : Real.exp (-2*t)*Real.exp (t/2) ≤
      Real.exp (-(51/50)*t)*Real.exp (-(12/25)*T) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    dsimp [t]
    linarith only [h]
  unfold Newton.mass
  convert mul_le_mul_of_nonneg_left e (show 0 ≤ l * 5 by positivity)
    using 1 <;> unfold l t <;> ring

theorem finite_error (T : ℝ) (j : ℕ) :
    |finiteMoment K T j - difference K j| ≤
      tailConstant K * Real.exp (-(12/25)*T) := by
  let f := fun v => Newton.mass K 2 v * primeKernel j (Newton.rate K v)
  let g := fun v => if v ∈ throughRate K T then f v else 0
  have hs : HasSum g (∑ v ∈ throughRate K T, g v) :=
    hasSum_sum_of_ne_finset_zero fun v hv => ite_eq_right hv
  have he : (∑ v ∈ throughRate K T, g v) = ∑ v ∈ throughRate K T, f v :=
    sum_congr rfl fun v hv => ite_eq_left hv
  rw [he] at hs
  let c := 5 * Real.exp (-(12/25)*T)
  have hb (v : Newton.Powers K) : |f v - g v| ≤ Newton.mass K (51/50) v * c := by
    unfold g
    split_ifs with h
    · rw [sub_self,abs_zero]
      exact mul_nonneg (Newton.mass_pos K _ v) (by unfold c; positivity)
    · rw [sub_zero]
      exact one_power K j v (le_of_not_ge (mt (mem_throughRate K).mpr h))
  have hm := (mass_series K (by norm_num : (1:ℝ) < 51/50)).mul_right c
  have hf := (difference_primes K j).sub hs
  rw [finiteMoment, sub_right_comm, show tailConstant K * Real.exp (-(12/25)*T) =
    Newton.b K (51/50) 0 * c by unfold tailConstant c; ring]
  exact abs_le.mpr ⟨hasSum_le (fun v => (abs_le.mp (hb v)).1) hm.neg hf,
    hasSum_le (fun v => (abs_le.mp (hb v)).2) hf hm⟩

def dyadic (n : ℕ) := finiteMoment K (n * Real.log 2)

theorem dyadic_rate : Real.exp (-(12/25)*Real.log 2) ≤ 3/4 := by
  have h := Real.exp_pos (-(12/25)*Real.log 2)
  have h25 : Real.exp (-(12/25)*Real.log 2)^25 = 1/4096 := by
    rw [← Real.exp_natCast_mul, show (↑(25:ℕ):ℝ)*(-(12/25)*Real.log 2) =
      -((↑(12:ℕ):ℝ)*Real.log 2) by ring, Real.exp_neg, Real.exp_natCast_mul,
      Real.exp_log (by norm_num)]
    norm_num
  by_contra! hlt
  have hh := pow_lt_pow_left₀ hlt (by norm_num) (by decide : (25:ℕ) ≠ 0)
  rw [h25] at hh
  norm_num at hh

theorem dyadic_error (n j : ℕ) :
    |dyadic K n j - difference K j| ≤ tailConstant K * (3/4)^n := by
  refine (finite_error K (n * Real.log 2) j).trans ?_
  rw [show -(12/25) * ((n : ℝ) * Real.log 2) = n * (-(12/25)*Real.log 2) by ring,
    Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le dyadic_rate _) (tail_nonneg K)

end FieldTarget.CylinderThesis.PairGap
