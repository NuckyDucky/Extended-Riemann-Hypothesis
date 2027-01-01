import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import balance
import WeightedPrimes
import SpinIsometry
import UnitaryWords
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CylinderPrimes
import Mathlib.Analysis.SpecialFunctions.Exp
import Descent31

set_option maxHeartbeats 1200000
attribute [local instance 3000] instDecidableEqFin

/- Modes -/
section
namespace Paper44.Modes

noncomputable section

def C (U V : ℂ) : ℂ := U + V

def F (U V : ℂ) : ℂ := Complex.I * (U - V)

theorem recover_U (U V : ℂ) :
    (C U V - Complex.I * F U V) / 2 = U := by
  unfold C F
  rw [← mul_assoc, Complex.I_mul_I]
  ring

theorem recover_V (U V : ℂ) :
    (C U V + Complex.I * F U V) / 2 = V := by
  unfold C F
  rw [← mul_assoc, Complex.I_mul_I]
  ring

theorem mode_energy (U V : ℂ) :
    Complex.normSq (C U V) + Complex.normSq (F U V) =
      2 * (Complex.normSq U + Complex.normSq V) := by
  unfold C F
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

def countU (n r s : ℝ) : ℂ :=
  ⟨-n + (r + s) / 2, Real.sqrt 3 / 2 * (r - s)⟩

def countV (a b c : ℝ) : ℂ :=
  ⟨-a + (b + c) / 2, Real.sqrt 3 / 2 * (c - b)⟩

def T (n r s : ℝ) : ℝ := -2 * n + r + s

theorem countU_energy (n r s : ℝ) :
    4 * Complex.normSq (countU n r s) =
      T n r s ^ 2 + 3 * (r - s) ^ 2 := by
  rw [Complex.normSq_apply]
  unfold countU T
  change 4 * ((-n + (r + s) / 2) * (-n + (r + s) / 2) +
    (Real.sqrt 3 / 2 * (r - s)) * (Real.sqrt 3 / 2 * (r - s))) = _
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (r - s) ^ 2 * h

theorem countV_energy (a b c : ℝ) :
    4 * Complex.normSq (countV a b c) =
      2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  rw [Complex.normSq_apply]
  unfold countV
  change 4 * ((-a + (b + c) / 2) * (-a + (b + c) / 2) +
    (Real.sqrt 3 / 2 * (c - b)) * (Real.sqrt 3 / 2 * (c - b))) = _
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (c - b) ^ 2 * h

theorem balanced_counts (n r s a b c : ℝ) :
    4 * (Complex.normSq (countU n r s) + Complex.normSq (countV a b c)) =
      T n r s ^ 2 + 3 * (r - s) ^ 2 +
        2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  rw [mul_add, countU_energy, countV_energy]

theorem balanced_mode_energy (n r s a b c : ℝ) :
    2 * (Complex.normSq (C (countU n r s) (countV a b c)) +
      Complex.normSq (F (countU n r s) (countV a b c))) =
      T n r s ^ 2 + 3 * (r - s) ^ 2 +
        2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
  rw [mode_energy, ← balanced_counts]
  ring

theorem balanced_counts_int (n r s a b c : ℤ) :
    4 * (Complex.normSq (countU n r s) + Complex.normSq (countV a b c)) =
      (((-2 * n + r + s) ^ 2 + 3 * (r - s) ^ 2 +
        2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) : ℤ) : ℝ) := by
  rw [balanced_counts]
  unfold T
  push_cast
  <;> ring

theorem balanced_mode_energy_int (n r s a b c : ℤ) :
    2 * (Complex.normSq (C (countU n r s) (countV a b c)) +
      Complex.normSq (F (countU n r s) (countV a b c))) =
      (((-2 * n + r + s) ^ 2 + 3 * (r - s) ^ 2 +
        2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) : ℤ) : ℝ) := by
  rw [mode_energy, ← balanced_counts_int]
  ring

#print axioms recover_U
#print axioms recover_V
#print axioms mode_energy
#print axioms countU_energy
#print axioms countV_energy
#print axioms balanced_counts
#print axioms balanced_mode_energy
#print axioms balanced_counts_int
#print axioms balanced_mode_energy_int

end

end Paper44.Modes
end

/- Group -/
section
namespace Paper44.Group
noncomputable section

abbrev Coeff := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ
abbrev Blocks := ℝ × ℝ × Plane

def convolution (x y : Coeff) : Coeff :=
  let (a, b, c, d, e, f) := x
  let (g, h, i, j, k, l) := y
  (a*g + b*i + c*h + d*j + e*k + f*l,
   a*h + b*g + c*i + d*l + e*j + f*k,
   a*i + b*h + c*g + d*k + e*l + f*j,
   a*j + b*l + c*k + d*g + e*h + f*i,
   a*k + b*j + c*l + d*i + e*g + f*h,
   a*l + b*k + c*j + d*h + e*i + f*g)

def identityCoeff : Coeff := (1, 0, 0, 0, 0, 0)

def forward (x : Coeff) : Blocks :=
  let (a, b, c, d, e, f) := x
  (a + b + c + d + e + f,
   a + b + c - d - e - f,
   !![a - c - e + f, -b + c + d - f;
      b - c + d - e, a - b + e - f])

def backward (y : Blocks) : Coeff :=
  let (t, u, M) := y
  let A := M 0 0
  let B := M 0 1
  let C := M 1 0
  let D := M 1 1
  ((t + u + 2*(A + D)) / 6,
   (t + u + 2*(-A + C - B)) / 6,
   (t + u + 2*(B - C - D)) / 6,
   (t - u + 2*(B + C)) / 6,
   (t - u + 2*(-A - B + D)) / 6,
   (t - u + 2*(A - C - D)) / 6)

theorem backward_forward (x : Coeff) : backward (forward x) = x := by
  rcases x with ⟨a, b, c, d, e, f⟩
  simp [backward, forward, Prod.mk.injEq]
  all_goals repeat' apply And.intro
  all_goals ring

theorem forward_backward (y : Blocks) : forward (backward y) = y := by
  rcases y with ⟨t, u, M⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [forward, backward] <;> ring
  · simp [forward, backward] <;> ring
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [forward, backward] <;> ring

theorem forward_add (x y : Coeff) :
    forward (x + y) = forward x + forward y := by
  rcases x with ⟨a, b, c, d, e, f⟩
  rcases y with ⟨g, h, i, j, k, l⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [forward] <;> ring
  · simp [forward] <;> ring
  · apply Matrix.ext
    intro p q
    fin_cases p <;> fin_cases q <;> simp [forward] <;> ring

theorem forward_smul (r : ℝ) (x : Coeff) :
    forward (r • x) = r • forward x := by
  rcases x with ⟨a, b, c, d, e, f⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [forward, smul_eq_mul] <;> ring
  · simp [forward, smul_eq_mul] <;> ring
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [forward, Matrix.smul_apply, smul_eq_mul] <;> ring

def decomposition : Coeff ≃ₗ[ℝ] Blocks where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward
  map_add' := forward_add
  map_smul' := fun r x => by simpa using forward_smul r x

theorem decomposition_mul (x y : Coeff) :
    decomposition (convolution x y) = decomposition x * decomposition y := by
  change forward (convolution x y) = forward x * forward y
  rcases x with ⟨a, b, c, d, e, f⟩
  rcases y with ⟨g, h, i, j, k, l⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [forward, convolution] <;> ring
  · simp [forward, convolution] <;> ring
  · apply Matrix.ext
    intro p q
    fin_cases p <;> fin_cases q <;>
      simp [forward, convolution, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem decomposition_one : decomposition identityCoeff = 1 := by
  change forward identityCoeff = 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [forward, identityCoeff]
  · simp [forward, identityCoeff]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [forward, identityCoeff, Matrix.one_apply]

#print axioms backward_forward
#print axioms forward_backward
#print axioms forward_add
#print axioms forward_smul
#print axioms decomposition
#print axioms decomposition_mul
#print axioms decomposition_one

end
end Paper44.Group
end

/- Word -/
section
open Matrix Finset
open PaintLaws.UnitaryWords

namespace Paper44.Word

noncomputable section

def Expansion (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ c : ℕ → ℂ, ∀ z : ℂ, f z = ∑ k ∈ range n, c k * z ^ k

theorem Expansion.pad {f : ℂ → ℂ} {n : ℕ} (h : Expansion f n) :
    Expansion f (n + 1) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun k => if k < n then c k else 0, ?_⟩
  intro z
  rw [hc z, sum_range_succ]
  simp only [lt_irrefl, if_false, zero_mul, add_zero]
  apply sum_congr rfl
  intro k hk
  rw [if_pos (mem_range.mp hk)]

theorem Expansion.shift {f : ℂ → ℂ} {n : ℕ} (h : Expansion f n) :
    Expansion (fun z => z * f z) (n + 1) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun k => if k = 0 then 0 else c (k - 1), ?_⟩
  intro z
  change z * f z = _
  rw [hc z, mul_sum, sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
    if_true, zero_mul, add_zero]
  apply sum_congr rfl
  intro k _
  rw [pow_succ]
  ac_rfl

theorem expansion_mul_left (A : Mat3) (B : ℂ → Mat3) (n : ℕ)
    (h : ∀ i j : Fin 3, Expansion (fun z => B z i j) n)
    (i j : Fin 3) :
    Expansion (fun z => (A * B z) i j) n := by
  have hj : ∀ l : Fin 3, ∃ c : ℕ → ℂ, ∀ z : ℂ,
      B z l j = ∑ k ∈ range n, c k * z ^ k :=
    fun l => h l j
  choose c hc using hj
  refine ⟨fun k => ∑ l : Fin 3, A i l * c l k, ?_⟩
  intro z
  simp only [Matrix.mul_apply, hc, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem word_cons_entry (z : ℂ) (R : Real3) (rs : List Real3)
    (i j : Fin 3) :
    word z (R :: rs) i j =
      (if i = 2 then z else 1) * (liftReal R * word z rs) i j := by
  change ((phase z * liftReal R) * word z rs) i j = _
  rw [Matrix.mul_assoc]
  simp only [phase, Matrix.diagonal_mul]

theorem word_expansion (rs : List Real3) (i j : Fin 3) :
    Expansion (fun z => word z rs i j) (rs.length + 1) := by
  induction rs generalizing i j with
  | nil =>
      refine ⟨fun _ => (1 : Mat3) i j, ?_⟩
      intro z
      simp [word]
  | cons R rs ih =>
      have h := expansion_mul_left (liftReal R) (fun z => word z rs)
        (rs.length + 1) ih i j
      rw [List.length_cons]
      by_cases hi : i = 2
      · simpa only [word_cons_entry, hi, if_true] using h.shift
      · simpa only [word_cons_entry, if_neg hi, one_mul] using h.pad

theorem word_upper_expansion (rs : List Real3) (hne : rs ≠ [])
    (i j : Fin 3) (hi : i ≠ 2) :
    Expansion (fun z => word z rs i j) rs.length := by
  cases rs with
  | nil => exact (hne rfl).elim
  | cons R rs =>
      have h := expansion_mul_left (liftReal R) (fun z => word z rs)
        (rs.length + 1) (word_expansion rs) i j
      simpa only [List.length_cons, word_cons_entry, if_neg hi, one_mul] using h

#print axioms Expansion.pad
#print axioms Expansion.shift
#print axioms expansion_mul_left
#print axioms word_cons_entry
#print axioms word_expansion
#print axioms word_upper_expansion

end

end Paper44.Word
end

/- Fourier -/
section
namespace Paper44.Fourier

noncomputable section

open Real
open scoped ComplexConjugate

def poly (n : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, c k * Complex.exp (Complex.I * (t : ℂ)) ^ k

theorem continuous_poly (n : ℕ) (c : ℕ → ℂ) :
    Continuous (poly n c) := by
  unfold poly
  fun_prop

theorem integral_sum_range (n : ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k, Continuous (f k)) :
    (∫ t in (0 : ℝ)..2 * π, ∑ k ∈ Finset.range n, f k t) =
      ∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..2 * π, f k t := by
  have hc (m : ℕ) : Continuous (fun t => ∑ k ∈ Finset.range m, f k t) := by
    induction m with
    | zero => simp; exact continuous_const
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hf m)
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add ((hc n).intervalIntegrable _ _)
      ((hf n).intervalIntegrable _ _), ih]

theorem orthogonality (k l : ℕ) :
    (∫ t in (0 : ℝ)..2 * π,
      Complex.exp (Complex.I * (t : ℂ)) ^ k *
        conj (Complex.exp (Complex.I * (t : ℂ)) ^ l)) =
      if k = l then ((2 * π : ℝ) : ℂ) else 0 := by
  let a : ℂ := ((k : ℂ) - (l : ℂ)) * Complex.I
  have he (t : ℝ) :
      Complex.exp (Complex.I * (t : ℂ)) ^ k *
        conj (Complex.exp (Complex.I * (t : ℂ)) ^ l) =
      Complex.exp (a * (t : ℂ)) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_conj,
      map_mul, map_natCast, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    unfold a
    congr 1
    ring
  simp_rw [he]
  by_cases h : k = l
  · subst l
    simp [a, intervalIntegral.integral_const, Complex.real_smul]
  rw [if_neg h]
  have ha : a ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
  have hd (t : ℝ) :
      HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a)
        (Complex.exp (a * (t : ℂ))) t := by
    have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
    convert ((ht.const_mul a).cexp.div_const a) using 1
    field_simp
  have hc : Continuous (fun t : ℝ => Complex.exp (a * (t : ℂ))) := by
    fun_prop
  have hp (j : ℕ) :
      Complex.exp ((j : ℂ) * (2 * (π : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  have hend : Complex.exp (a * ((2 * π : ℝ) : ℂ)) = 1 := by
    have hx : a * ((2 * π : ℝ) : ℂ) =
        (k : ℂ) * (2 * (π : ℂ) * Complex.I) -
        (l : ℂ) * (2 * (π : ℂ) * Complex.I) := by
      unfold a
      push_cast
      ring
    rw [hx, Complex.exp_sub, hp, hp, div_one]
  rw [hend]
  simp

theorem projection (n : ℕ) (c : ℕ → ℂ) (l : ℕ) (hl : l < n) :
    (∫ t in (0 : ℝ)..2 * π, poly n c t *
      conj (Complex.exp (Complex.I * (t : ℂ)) ^ l)) =
      ((2 * π : ℝ) : ℂ) * c l := by
  simp only [poly, Finset.sum_mul, mul_assoc]
  rw [integral_sum_range n (fun k t => c k *
    (Complex.exp (Complex.I * (t : ℂ)) ^ k *
      conj (Complex.exp (Complex.I * (t : ℂ)) ^ l))) (by intro k; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, orthogonality]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hl)]
  · simp [mul_comm]
  · intro k _ hkl
    simp [hkl]

theorem average (n : ℕ) (c : ℕ → ℂ) (hn : 0 < n) :
    (∫ t in (0 : ℝ)..2 * π, poly n c t) / ((2 * π : ℝ) : ℂ) = c 0 := by
  have h : (∫ t in (0 : ℝ)..2 * π, poly n c t) =
      ((2 * π : ℝ) : ℂ) * c 0 := by
    simpa using projection n c 0 hn
  have hp : ((2 * π : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  rw [h, mul_comm, mul_div_cancel_right₀ _ hp]

theorem parseval (n : ℕ) (c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..2 * π, ‖poly n c t‖ ^ 2) / (2 * π) =
      ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 := by
  have he (t : ℝ) : ((‖poly n c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.range n, (poly n c t *
        conj (Complex.exp (Complex.I * (t : ℂ)) ^ k)) * conj (c k) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [poly, map_sum, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, ← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_sum_range n (fun k t => (poly n c t *
    conj (Complex.exp (Complex.I * (t : ℂ)) ^ k)) * conj (c k))
    (by intro k; exact ((continuous_poly n c).mul (by fun_prop)).mul continuous_const),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_mul_const, projection n c k (Finset.mem_range.mp hk),
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hp : ((2 * π : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  rw [mul_assoc, mul_comm _ (c k * conj (c k)), mul_div_cancel_right₀ _ hp]

#print axioms continuous_poly
#print axioms integral_sum_range
#print axioms orthogonality
#print axioms projection
#print axioms average
#print axioms parseval

end

end Paper44.Fourier
end

/- Discrete -/
section
namespace Paper44.Discrete

noncomputable section

open Finset

theorem sum_primitiveRoot_mode_eq_zero
    {n k : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hk : k < n) (hk0 : k ≠ 0) :
    (∑ j ∈ range n, (ζ ^ j) ^ k) = 0 := by
  have hne : ζ ^ k ≠ 1 := by
    intro heq
    have hdvd : n ∣ k := (hζ.pow_eq_one_iff_dvd k).mp heq
    exact (Nat.not_le_of_lt hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd)
  have hpow : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  have hsum : (∑ j ∈ range n, (ζ ^ k) ^ j) = 0 := by
    have hprod : (∑ j ∈ range n, (ζ ^ k) ^ j) * (ζ ^ k - 1) = 0 := by
      rw [geom_sum_mul, hpow, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne)
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, Nat.mul_comm j k, pow_mul]

theorem sum_primitiveRoot_eq_mul_eval_zero
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (f : ℂ → ℂ) (c : ℕ → ℂ)
    (h : ∀ z, f z = ∑ k ∈ range n, c k * z ^ k) :
    (∑ j ∈ range n, f (ζ ^ j)) = (n : ℂ) * f 0 := by
  have hf0 : f 0 = c 0 := by
    rw [h 0, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · simp
    · intro k _ hk0
      rw [zero_pow hk0, mul_zero]
  rw [hf0]
  simp_rw [h]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp [nsmul_eq_mul]
  · intro k hk hk0
    rw [← Finset.mul_sum,
      sum_primitiveRoot_mode_eq_zero hζ (Finset.mem_range.mp hk) hk0,
      mul_zero]

#print axioms sum_primitiveRoot_mode_eq_zero
#print axioms sum_primitiveRoot_eq_mul_eval_zero

end

end Paper44.Discrete
end

/- Join -/
section
namespace Paper44.Join

open PaintLaws.UnitaryWords

noncomputable section

theorem expansion_at_zero (n : ℕ) (c : ℕ → ℂ) (hn : 0 < n) :
    (∑ k ∈ Finset.range n, c k * (0 : ℂ) ^ k) = c 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp
  · intro k _ hk
    simp [zero_pow hk]

theorem word_upper_average (rs : List Real3) (hne : rs ≠ [])
    (i j : Fin 3) (hi : i ≠ 2) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      word (Complex.exp (Complex.I * (t : ℂ))) rs i j) /
        ((2 * Real.pi : ℝ) : ℂ) = word 0 rs i j := by
  obtain ⟨c, hc⟩ := Paper44.Word.word_upper_expansion rs hne i j hi
  have hn : 0 < rs.length := List.length_pos_iff.mpr hne
  have hcircle :
      (fun t : ℝ => word (Complex.exp (Complex.I * (t : ℂ))) rs i j) =
        Paper44.Fourier.poly rs.length c := by
    funext t
    exact hc (Complex.exp (Complex.I * (t : ℂ)))
  rw [hcircle, Paper44.Fourier.average rs.length c hn]
  exact ((hc 0).trans (expansion_at_zero rs.length c hn)).symm

theorem poly_energy_intervalIntegrable (n : ℕ) (c : ℕ → ℂ) :
    IntervalIntegrable (fun t : ℝ => ‖Paper44.Fourier.poly n c t‖ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  apply Continuous.intervalIntegrable
  unfold Paper44.Fourier.poly
  fun_prop

theorem vector_parseval {ι : Type*} (s : Finset ι) (n : ℕ)
    (c : ι → ℕ → ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ a ∈ s, ‖Paper44.Fourier.poly n (c a) t‖ ^ 2) /
        (2 * Real.pi) =
      ∑ k ∈ Finset.range n, ∑ a ∈ s, ‖c a k‖ ^ 2 := by
  classical
  rw [intervalIntegral.integral_finsetSum
    (fun a _ => poly_energy_intervalIntegrable n (c a))]
  rw [Finset.sum_div]
  simp only [Paper44.Fourier.parseval]
  exact Finset.sum_comm

theorem vector_parseval_fin3 (n : ℕ) (c : Fin 3 → ℕ → ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ a : Fin 3, ‖Paper44.Fourier.poly n (c a) t‖ ^ 2) /
        (2 * Real.pi) =
      ∑ k ∈ Finset.range n, ∑ a : Fin 3, ‖c a k‖ ^ 2 := by
  exact vector_parseval Finset.univ n c

#print axioms expansion_at_zero
#print axioms word_upper_average
#print axioms poly_energy_intervalIntegrable
#print axioms vector_parseval
#print axioms vector_parseval_fin3

end

end Paper44.Join
end

/- Axis -/
section
namespace Paper44.Axis

open PaintLaws PaintLaws.UnitaryWords
open scoped BigOperators

noncomputable section

private theorem castSucc_ne_two (i : Fin 2) :
    i.castSucc ≠ (2 : Fin 3) := by
  intro he
  exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)

#print axioms castSucc_ne_two

theorem word_zero_upper_left_prod (rs : List Real3) (i j : Fin 2) :
    word 0 rs i.castSucc j.castSucc =
      (rs.map (fun R => corner (liftReal R))).prod i j := by
  exact congrArg (fun M => M i j)
    (PaintLaws.UnitaryWords.corner_word_zero rs)

#print axioms word_zero_upper_left_prod

theorem word_upper_left_average_prod
    (rs : List Real3) (hne : rs ≠ []) (i j : Fin 2) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      word (Complex.exp (Complex.I * (t : ℂ))) rs
        i.castSucc j.castSucc) / ((2 * Real.pi : ℝ) : ℂ) =
      (rs.map (fun R => corner (liftReal R))).prod i j := by
  exact (Paper44.Join.word_upper_average rs hne
    i.castSucc j.castSucc (castSucc_ne_two i)).trans
    (word_zero_upper_left_prod rs i j)

#print axioms word_upper_left_average_prod

theorem word_upper_left_primitiveRoot_sum_prod
    (rs : List Real3) (hne : rs ≠ []) (i j : Fin 2)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ rs.length) :
    (∑ k ∈ Finset.range rs.length,
      word (ζ ^ k) rs i.castSucc j.castSucc) =
      (rs.length : ℂ) *
        (rs.map (fun R => corner (liftReal R))).prod i j := by
  have hn : 0 < rs.length := List.length_pos_iff.mpr hne
  obtain ⟨c, hc⟩ := Paper44.Word.word_upper_expansion rs hne
    i.castSucc j.castSucc (castSucc_ne_two i)
  have hs := Paper44.Discrete.sum_primitiveRoot_eq_mul_eval_zero
    hn hζ (fun z => word z rs i.castSucc j.castSucc) c hc
  exact hs.trans (congrArg (fun x : ℂ => (rs.length : ℂ) * x)
    (word_zero_upper_left_prod rs i j))

#print axioms word_upper_left_primitiveRoot_sum_prod

end

end Paper44.Axis
end

/- Memory -/
section
namespace Paper44.Memory

noncomputable section

variable {E H : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup H] [Module ℝ H]

theorem orbit_succ (A : H ≃ₗ[ℝ] H) (x : H) (r : ℕ) :
    (A ^ (r + 1)) x = A ((A ^ r) x) := by
  rw [pow_succ']
  rfl

theorem orbit_linearIndependent
    (P : H →ₗ[ℝ] E) (A : H ≃ₗ[ℝ] H) (x : H)
    (hx : P x ≠ 0) (M : ℕ)
    (hz : ∀ r : ℕ, 1 ≤ r → r ≤ M → P ((A ^ r) x) = 0) :
    LinearIndependent ℝ (fun j : Fin (M + 1) => (A ^ j.val) x) := by
  induction M with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj : j = 0 := by omega
    subst j
    rw [Fin.sum_univ_one] at hc
    change c 0 • (A ^ (0 : ℕ)) x = 0 at hc
    rw [pow_zero] at hc
    have hx' : x ≠ 0 := fun h => hx (by rw [h, map_zero])
    exact (smul_eq_zero.mp hc).resolve_right hx'
  | succ M ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have hp := congrArg P hc
    rw [map_add, map_zero, map_smul, map_sum] at hp
    have ht : (∑ j : Fin (M + 1),
        P (c j.succ • (A ^ j.succ.val) x)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul, hz j.succ.val (Nat.succ_pos _)
        j.isLt, smul_zero]
    rw [ht, add_zero] at hp
    change c 0 • P ((A ^ (0 : ℕ)) x) = 0 at hp
    rw [pow_zero] at hp
    have h0 : c 0 = 0 := (smul_eq_zero.mp hp).resolve_right hx
    rw [h0, zero_smul, zero_add] at hc
    have htail : (∑ j : Fin (M + 1),
        c j.succ • (A ^ j.val) x) = 0 := by
      apply A.injective
      rw [map_zero, map_sum]
      simp only [map_smul, ← orbit_succ]
      exact hc
    have hprev := ih (fun r hr hrM => hz r hr (Nat.le_succ_of_le hrM))
    have hcoeff := Fintype.linearIndependent_iff.mp hprev
      (fun j => c j.succ) htail
    intro j
    exact Fin.cases h0 (fun k => hcoeff k) j

theorem kernel_orbit_linearIndependent
    (i : E →ₗ[ℝ] H) (P : H →ₗ[ℝ] E)
    (hPi : P.comp i = LinearMap.id)
    (A : H ≃ₗ[ℝ] H) (v : E) (hv : v ≠ 0) (M : ℕ)
    (hz : ∀ r : ℕ, 1 ≤ r → r ≤ M → P ((A ^ r) (i v)) = 0) :
    LinearIndependent ℝ (fun j : Fin M =>
      (⟨(A ^ (j.val + 1)) (i v),
        hz (j.val + 1) (Nat.succ_pos _) j.isLt⟩ : LinearMap.ker P)) := by
  have hp : P (i v) = v :=
    congrArg (fun f : E →ₗ[ℝ] E => f v) hPi
  have hind := orbit_linearIndependent P A (i v)
    (by rw [hp]; exact hv) M hz
  have hsub := hind.comp (Fin.succ : Fin M → Fin (M + 1))
    (Fin.succ_injective M)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := congrArg (LinearMap.ker P).subtype hc
  rw [map_sum, map_zero] at h
  simp only [map_smul] at h
  exact Fintype.linearIndependent_iff.mp hsub c h

theorem memory_lower_bound
    [FiniteDimensional ℝ H]
    (i : E →ₗ[ℝ] H) (P : H →ₗ[ℝ] E)
    (hPi : P.comp i = LinearMap.id)
    (A : H ≃ₗ[ℝ] H) (v : E) (hv : v ≠ 0) (M : ℕ)
    (hz : ∀ r : ℕ, 1 ≤ r → r ≤ M → P ((A ^ r) (i v)) = 0) :
    M ≤ Module.finrank ℝ (LinearMap.ker P) := by
  have hind := kernel_orbit_linearIndependent i P hPi A v hv M hz
  simpa only [Fintype.card_fin] using hind.fintype_card_le_finrank

#print axioms orbit_succ
#print axioms orbit_linearIndependent
#print axioms kernel_orbit_linearIndependent
#print axioms memory_lower_bound

end

end Paper44.Memory
end

/- Dilation -/
section
namespace Paper44.Dilation

noncomputable section

abbrev State (E : Type*) (M : ℕ) := E × (Fin M → ℝ)

abbrev Gate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E × ℝ) ≃ₗ[ℝ] (E × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ}

def act (i : Fin M) (g : Gate E) (x : State E M) : State E M :=
  ((g (x.1, x.2 i)).1, Function.update x.2 i (g (x.1, x.2 i)).2)

theorem act_inverse (i : Fin M) (g : Gate E) (x : State E M) :
    act i g.symm (act i g x) = x := by
  apply Prod.ext
  · simp [act]
  · funext j
    by_cases hj : j = i
    · subst j
      simp [act]
    · simp [act, Function.update_of_ne hj]

def step (i : Fin M) (g : Gate E) : State E M ≃ₗ[ℝ] State E M where
  toFun := act i g
  invFun := act i g.symm
  left_inv := act_inverse i g
  right_inv := act_inverse i g.symm
  map_add' := by
    intro x y
    have h : g ((x + y).1, (x + y).2 i) =
        g (x.1, x.2 i) + g (y.1, y.2 i) := g.map_add (x.1, x.2 i) (y.1, y.2 i)
    apply Prod.ext
    · exact congrArg (fun z : E × ℝ => z.1) h
    · funext j
      change (act i g (x + y)).2 j = (act i g x).2 j + (act i g y).2 j
      by_cases hj : j = i
      · subst j
        simp only [act, Function.update_self]
        exact congrArg Prod.snd h
      · simp [act, Function.update_of_ne hj]
  map_smul' := by
    intro c x
    have h : g ((c • x).1, (c • x).2 i) =
        c • g (x.1, x.2 i) := g.map_smul c (x.1, x.2 i)
    apply Prod.ext
    · exact congrArg (fun z : E × ℝ => z.1) h
    · funext j
      change (act i g (c • x)).2 j = c • (act i g x).2 j
      by_cases hj : j = i
      · subst j
        simp only [act, Function.update_self]
        exact congrArg Prod.snd h
      · simp [act, Function.update_of_ne hj]

def Orthogonal (g : Gate E) : Prop :=
  ∀ p : E × ℝ, ‖(g p).1‖ ^ 2 + (g p).2 ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2

def energy (x : State E M) : ℝ := ‖x.1‖ ^ 2 + ∑ j, (x.2 j) ^ 2

def euclideanNorm (x : State E M) : ℝ := Real.sqrt (energy x)

theorem energy_split (i : Fin M) (x : State E M) :
    energy x = (‖x.1‖ ^ 2 + (x.2 i) ^ 2) +
      ∑ j ∈ Finset.univ.erase i, (x.2 j) ^ 2 := by
  unfold energy
  rw [← Finset.add_sum_erase Finset.univ (fun j => (x.2 j) ^ 2)
    (Finset.mem_univ i), ← add_assoc]

theorem step_energy (i : Fin M) (g : Gate E) (hg : Orthogonal g)
    (x : State E M) : energy (step i g x) = energy x := by
  change energy (act i g x) = energy x
  rw [energy_split i (act i g x), energy_split i x]
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · simp only [act, Function.update_self]
    exact hg (x.1, x.2 i)
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [act, Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem step_norm (i : Fin M) (g : Gate E) (hg : Orthogonal g)
    (x : State E M) : euclideanNorm (step i g x) = euclideanNorm x :=
  congrArg Real.sqrt (step_energy i g hg x)

def build : (gs : List (Gate E)) → gs.length ≤ M → State E M ≃ₗ[ℝ] State E M
  | [], _ => LinearEquiv.refl ℝ _
  | g :: gs, h =>
    (build gs (Nat.le_trans (Nat.le_succ gs.length) h)).trans
      (step (M := M) ⟨gs.length, h⟩ g)

def compress (g : Gate E) (p : E) : E := (g (p, 0)).1

theorem build_spec (gs : List (Gate E)) (h : gs.length ≤ M) (p : E) :
    (build gs h (p, 0)).1 = gs.foldr compress p ∧
    ∀ j : Fin M, gs.length ≤ j.val → (build gs h (p, 0)).2 j = 0 := by
  induction gs with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    let ht : gs.length ≤ M := Nat.le_trans (Nat.le_succ gs.length) h
    let i : Fin M := ⟨gs.length, h⟩
    let y := build gs ht (p, 0)
    obtain ⟨hp, hz⟩ := ih ht
    have hi : y.2 i = 0 := hz i le_rfl
    constructor
    · change (g (y.1, y.2 i)).1 = (g (gs.foldr compress p, 0)).1
      change y.1 = gs.foldr compress p at hp
      rw [hi, hp]
    · intro j hj
      have hne : j ≠ i := fun e => by subst j; exact Nat.lt_irrefl gs.length hj
      change Function.update y.2 i (g (y.1, y.2 i)).2 j = 0
      rw [Function.update_of_ne hne]
      exact hz j (Nat.le_of_lt hj)

#print axioms act_inverse
#print axioms step
#print axioms energy_split
#print axioms step_energy
#print axioms step_norm
#print axioms build
#print axioms build_spec

end
end Paper44.Dilation
end

/- Energy -/
section
namespace Paper44.Energy

noncomputable section

abbrev Vec3 := ℝ × ℝ × ℝ

def w (z : ℂ) (v : (ℂ × ℂ × ℂ)) : (ℂ × ℂ × ℂ) :=
  (-v.1, v.2.2, z * v.2.1)

theorem w_pow_even (z x y : ℂ) (r : ℕ) :
    (w z)^[2 * r] (x, y, 0) = (x, z ^ r * y, 0) := by
  induction r with
  | zero =>
      simp
  | succ r ih =>
      rw [Nat.mul_succ, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih]
      simp [w, pow_succ', mul_assoc]

theorem w_pow_odd (z x y : ℂ) (r : ℕ) :
    (w z)^[2 * r + 1] (x, y, 0) =
      (-x, 0, z ^ (r + 1) * y) := by
  rw [Function.iterate_succ_apply', w_pow_even]
  simp [w, pow_succ', mul_assoc]

def rowDot (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def scaleRow (a : ℝ) (u : Vec3) : Vec3 :=
  (a * u.1, a * u.2.1, a * u.2.2)

def frobeniusSq (A : Vec3 × Vec3) : ℝ :=
  rowDot A.1 A.1 + rowDot A.2 A.2

def positiveMode (g : ℕ → ℝ) (u v : Vec3) (r : ℕ) : Vec3 × Vec3 :=
  (scaleRow (g (2 * r + 1)) u, scaleRow (g (2 * r + 2)) v)

theorem rowDot_scale (a b : ℝ) (u v : Vec3) :
    rowDot (scaleRow a u) (scaleRow b v) = a * b * rowDot u v := by
  unfold rowDot scaleRow
  dsimp
  ring

theorem positiveMode_orthogonal (g : ℕ → ℝ) (u v : Vec3)
    (huv : rowDot u v = 0) (r : ℕ) :
    rowDot (positiveMode g u v r).1 (positiveMode g u v r).2 = 0 := by
  simp [positiveMode, rowDot_scale, huv]

theorem positiveMode_frobeniusSq (g : ℕ → ℝ) (u v : Vec3)
    (hu : rowDot u u = 1) (hv : rowDot v v = 1) (r : ℕ) :
    frobeniusSq (positiveMode g u v r) =
      g (2 * r + 1) ^ 2 + g (2 * r + 2) ^ 2 := by
  simp [frobeniusSq, positiveMode, rowDot_scale, hu, hv, pow_two]

theorem sum_positive_pairs (f : ℕ → ℝ) (M : ℕ) :
    (∑ r ∈ Finset.range M, (f (2 * r + 1) + f (2 * r + 2))) =
      ∑ m ∈ Finset.range (2 * M), f (m + 1) := by
  induction M with
  | zero =>
      simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      exact (add_assoc _ _ _).symm

theorem positiveMode_energy (g : ℕ → ℝ) (u v : ℕ → Vec3)
    (hu : ∀ r, rowDot (u r) (u r) = 1)
    (hv : ∀ r, rowDot (v r) (v r) = 1) (M : ℕ) :
    (∑ r ∈ Finset.range M, frobeniusSq (positiveMode g (u r) (v r) r)) =
      ∑ m ∈ Finset.range (2 * M), g (m + 1) ^ 2 := by
  calc
    _ = ∑ r ∈ Finset.range M,
        (g (2 * r + 1) ^ 2 + g (2 * r + 2) ^ 2) := by
          apply Finset.sum_congr rfl
          intro r _
          exact positiveMode_frobeniusSq g (u r) (v r) (hu r) (hv r) r
    _ = _ := sum_positive_pairs (fun m => g m ^ 2) M

def padPositive (g : ℕ → ℝ) (N m : ℕ) : ℝ :=
  if m ≤ N then g m else 0

theorem positiveMode_energy_padded (g : ℕ → ℝ) (u v : ℕ → Vec3)
    (hu : ∀ r, rowDot (u r) (u r) = 1)
    (hv : ∀ r, rowDot (v r) (v r) = 1)
    (N M : ℕ) (hNM : N ≤ 2 * M) :
    (∑ r ∈ Finset.range M,
      frobeniusSq (positiveMode (padPositive g N) (u r) (v r) r)) =
      ∑ m ∈ Finset.range N, g (m + 1) ^ 2 := by
  rw [positiveMode_energy (padPositive g N) u v hu hv M]
  calc
    _ = ∑ m ∈ Finset.range N, padPositive g N (m + 1) ^ 2 := by
          symm
          apply Finset.sum_subset (Finset.range_mono hNM)
          intro m _ hm
          have h : ¬ m + 1 ≤ N := by
            simpa only [Finset.mem_range, Nat.succ_le_iff] using hm
          simp [padPositive, h]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro m hm
          have h : m + 1 ≤ N := Finset.mem_range.mp hm
          simp [padPositive, h]

#print axioms w_pow_even
#print axioms w_pow_odd
#print axioms rowDot_scale
#print axioms positiveMode_orthogonal
#print axioms positiveMode_frobeniusSq
#print axioms sum_positive_pairs
#print axioms positiveMode_energy
#print axioms positiveMode_energy_padded

end

end Paper44.Energy
end

/- Charge -/
section
noncomputable section

namespace Paper44.Charge

open Finset

def Z (B P : ℝ) : ℝ :=
  if B < 0 then -Real.sqrt (max P 0) else Real.sqrt (max P 0)

def adverse (a : ℝ) : ℝ := max (-a) 0

theorem charge_error (B P D : ℝ) (hD : 0 ≤ D) (h : B ^ 2 = P + D) :
    (B - Z B P) ^ 2 ≤ D := by
  have hm : 0 ≤ max P 0 := le_max_right _ _
  have hs := Real.sq_sqrt hm
  have hr := Real.sqrt_nonneg (max P 0)
  have hb : Real.sqrt (max P 0) ≤ |B| := by
    apply (Real.sqrt_le_iff).2
    refine ⟨abs_nonneg _, ?_⟩
    rw [sq_abs]
    exact max_le (by linarith) (sq_nonneg B)
  have hp : P ≤ max P 0 := le_max_left _ _
  unfold Z
  split
  · rename_i hn
    rw [abs_of_neg hn] at hb
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hb)]
  · rename_i hn
    rw [abs_of_nonneg (le_of_not_gt hn)] at hb
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hb)]

theorem adverse_sq_le (a b : ℝ) :
    (adverse a - adverse b) ^ 2 ≤ (a - b) ^ 2 := by
  unfold adverse
  by_cases ha : 0 ≤ -a
  · rw [max_eq_left ha]
    by_cases hb : 0 ≤ -b
    · rw [max_eq_left hb]
      exact le_of_eq (by ring)
    · rw [max_eq_right (le_of_not_ge hb)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (show a ≤ 0 by linarith) (show 0 ≤ b by linarith), sq_nonneg b]
  · rw [max_eq_right (le_of_not_ge ha)]
    by_cases hb : 0 ≤ -b
    · rw [max_eq_left hb]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ a by linarith) (show b ≤ 0 by linarith), sq_nonneg a]
    · rw [max_eq_right (le_of_not_ge hb)]
      simpa using sq_nonneg (a - b)

variable {ι : Type*}

theorem scalar_cauchy (s : Finset ι) (u v : ι → ℝ) :
    |∑ i ∈ s, u i * v i| ≤
      Real.sqrt (∑ i ∈ s, (u i) ^ 2) * Real.sqrt (∑ i ∈ s, (v i) ^ 2) := by
  have hu : 0 ≤ ∑ i ∈ s, (u i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hv : 0 ≤ ∑ i ∈ s, (v i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  exact Finset.sum_mul_sq_le_sq_mul_sq s u v

theorem adverse_cauchy (s : Finset ι) (u v : ι → ℝ) :
    |∑ i ∈ s, adverse (u i) * v i| ≤
      Real.sqrt (∑ i ∈ s, (adverse (u i)) ^ 2) *
        Real.sqrt (∑ i ∈ s, (v i) ^ 2) :=
  scalar_cauchy s (fun i => adverse (u i)) v

theorem sqrt_sum_reverse_triangle (s : Finset ι) (u v : ι → ℝ) :
    |Real.sqrt (∑ i ∈ s, (u i) ^ 2) - Real.sqrt (∑ i ∈ s, (v i) ^ 2)| ≤
      Real.sqrt (∑ i ∈ s, (u i - v i) ^ 2) := by
  have hu : 0 ≤ ∑ i ∈ s, (u i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hv : 0 ≤ ∑ i ∈ s, (v i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hw : 0 ≤ ∑ i ∈ s, (u i - v i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hc := (le_abs_self _).trans (scalar_cauchy s u v)
  have he : (∑ i ∈ s, (u i - v i) ^ 2) =
      (∑ i ∈ s, (u i) ^ 2) - 2 * (∑ i ∈ s, u i * v i) +
        (∑ i ∈ s, (v i) ^ 2) := by
    rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt hw, he, sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

theorem adverse_charge_error (s : Finset ι) (x y p q d e : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hx : ∀ i ∈ s, (x i) ^ 2 = p i + d i)
    (hy : ∀ i ∈ s, (y i) ^ 2 = q i + e i) :
    |Real.sqrt (∑ i ∈ s, (adverse (x i + y i)) ^ 2) -
      Real.sqrt (∑ i ∈ s, (adverse (Z (x i) (p i) + Z (y i) (q i))) ^ 2)| ≤
      Real.sqrt (2 * ∑ i ∈ s, (d i + e i)) := by
  refine (sqrt_sum_reverse_triangle s (fun i => adverse (x i + y i))
    (fun i => adverse (Z (x i) (p i) + Z (y i) (q i)))).trans ?_
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  refine (adverse_sq_le _ _).trans ?_
  have h₁ := charge_error (x i) (p i) (d i) (hd i hi) (hx i hi)
  have h₂ := charge_error (y i) (q i) (e i) (he i hi) (hy i hi)
  nlinarith [sq_nonneg ((x i - Z (x i) (p i)) - (y i - Z (y i) (q i)))]

#print axioms charge_error
#print axioms adverse_sq_le
#print axioms scalar_cauchy
#print axioms adverse_cauchy
#print axioms sqrt_sum_reverse_triangle
#print axioms adverse_charge_error

end Paper44.Charge

end
end

/- Window -/
section
noncomputable section

namespace Paper44.Window

open Paper44.Charge

variable {ι : Type*}

theorem adverse_sum_sq_le (s : Finset ι) (u : ι → ℝ) :
    (adverse (∑ i ∈ s, u i)) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (adverse (u i)) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, adverse (u i) :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  have hsum : adverse (∑ i ∈ s, u i) ≤ ∑ i ∈ s, adverse (u i) := by
    unfold adverse
    refine max_le ?_ hnonneg
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => le_max_left _ _
  have hc := scalar_cauchy s (fun _ => (1 : ℝ)) (fun i => adverse (u i))
  have hc' : (∑ i ∈ s, adverse (u i)) ≤
      Real.sqrt (s.card : ℝ) *
        Real.sqrt (∑ i ∈ s, (adverse (u i)) ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one, abs_of_nonneg hnonneg] using hc
  have hsq : 0 ≤ ∑ i ∈ s, (adverse (u i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  calc
    (adverse (∑ i ∈ s, u i)) ^ 2 ≤
        (Real.sqrt (s.card : ℝ) *
          Real.sqrt (∑ i ∈ s, (adverse (u i)) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (hsum.trans hc') 2
    _ = (s.card : ℝ) * ∑ i ∈ s, (adverse (u i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hsq]

theorem adverse_sq_sum_eq_negative (s : Finset ι) (u C D : ι → ℝ)
    (h : ∀ i ∈ s, (u i) ^ 2 = C i + D i) :
    (∑ i ∈ s, (adverse (u i)) ^ 2) =
      ∑ i ∈ s.filter (fun i => u i < 0), (C i + D i) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases hu : u i < 0
  · rw [if_pos hu]
    unfold adverse
    rw [max_eq_left (neg_nonneg.mpr hu.le), neg_sq, h i hi]
  · rw [if_neg hu]
    unfold adverse
    rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt hu))]
    simp

theorem adverse_sum_sq_transfer (s : Finset ι) (u : ι → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : |Real.sqrt (∑ i ∈ s, (adverse (u i)) ^ 2) - Real.sqrt B| ≤
      Real.sqrt (2 * D)) :
    (adverse (∑ i ∈ s, u i)) ^ 2 ≤
      (s.card : ℝ) * (2 * B + 4 * D) := by
  have hsq : 0 ≤ ∑ i ∈ s, (adverse (u i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2D : 0 ≤ 2 * D := mul_nonneg (by norm_num) hD
  have hroot : Real.sqrt (∑ i ∈ s, (adverse (u i)) ^ 2) ≤
      Real.sqrt B + Real.sqrt (2 * D) := by
    have hu := (abs_le.mp h).2
    linarith
  refine (adverse_sum_sq_le s u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    (∑ i ∈ s, (adverse (u i)) ^ 2) =
        (Real.sqrt (∑ i ∈ s, (adverse (u i)) ^ 2)) ^ 2 :=
      (Real.sq_sqrt hsq).symm
    _ ≤ (Real.sqrt B + Real.sqrt (2 * D)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    _ ≤ 2 * B + 4 * D := by
      nlinarith [sq_nonneg (Real.sqrt B - Real.sqrt (2 * D)),
        Real.sq_sqrt hB, Real.sq_sqrt h2D]

#print axioms Paper44.Window.adverse_sum_sq_le
#print axioms Paper44.Window.adverse_sq_sum_eq_negative
#print axioms Paper44.Window.adverse_sum_sq_transfer

end Paper44.Window

end
end

/- Diagonal -/
section
namespace Paper44.Diagonal

noncomputable section

open Finset

theorem primeDivisor_log_sum_le (S : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ n) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
      rw [Finset.sum_empty]
      exact Real.log_nonneg (by exact_mod_cast hn)
  | @insert p S hp ih =>
      obtain ⟨hpp, hpd⟩ := hS p (Finset.mem_insert_self p S)
      obtain ⟨k, rfl⟩ := hpd
      have hk : 0 < k := Nat.pos_of_ne_zero (by
        intro he
        simp [he] at hn)
      have hrest : ∀ q ∈ S, Nat.Prime q ∧ q ∣ k := by
        intro q hq
        obtain ⟨hqq, hqd⟩ := hS q (Finset.mem_insert_of_mem hq)
        refine ⟨hqq, ?_⟩
        rcases hqq.dvd_mul.mp hqd with hqp | hqk
        · rcases (Nat.dvd_prime hpp).mp hqp with he | he
          · exact (hqq.ne_one he).elim
          · exact (hp (he ▸ hq)).elim
        · exact hqk
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_insert hp, Nat.cast_mul, Real.log_mul hp0 hk0]
      exact add_le_add_right (ih k hk hrest) _

theorem floor_prime_log_sum_le (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ∑ p ∈ S, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (N : ℝ) * Real.log (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
      have hstep : ∀ p ∈ S,
          (((n + 1) / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
          ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) +
            (if p ∣ n + 1 then Real.log (p : ℝ) else 0) := by
        intro p hp
        have hpos := (hS p hp).pos
        have hl : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hpos)
        by_cases hd : p ∣ n + 1
        · rw [if_pos hd]
          have hlt : n < (n / p + 1) * p :=
            (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
          have hdiv : (n + 1) / p ≤ n / p + 1 := by
            apply Nat.le_of_lt_succ
            apply (Nat.div_lt_iff_lt_mul hpos).mpr
            rw [Nat.succ_mul]
            omega
          have hc : (((n + 1) / p : ℕ) : ℝ) ≤ ((n / p : ℕ) : ℝ) + 1 := by
            exact_mod_cast hdiv
          simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hc hl
        · rw [if_neg hd, add_zero]
          have hm := Nat.div_mul_le_self (n + 1) p
          have hne : (n + 1) / p * p ≠ n + 1 := by
            intro he
            exact hd ⟨(n + 1) / p, by rw [Nat.mul_comm, he]⟩
          have hdiv : (n + 1) / p ≤ n / p :=
            (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv) hl
      have hd := primeDivisor_log_sum_le (S.filter (fun p => p ∣ n + 1))
        (n + 1) (Nat.succ_pos _) (by
          intro p hp
          obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
          exact ⟨hS p hm, hd⟩)
      have hmono : (n : ℝ) * Real.log (n : ℝ) ≤
          (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
        by_cases hn : n = 0
        · simp [hn]
        · exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (by push_cast; linarith)) (by positivity)
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      refine (add_le_add (ih.trans hmono) hd).trans ?_
      push_cast
      exact le_of_eq (by ring)

theorem prime_log_div_sum_le (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ N) :
    ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hfloor := floor_prime_log_sum_le S (fun p hp => (hS p hp).1) N
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by exact_mod_cast hN)
  rw [Finset.mul_sum]
  refine le_trans ?_ (show 2 * (∑ p ∈ S, ((N / p : ℕ) : ℝ) *
    Real.log (p : ℝ)) ≤ (N : ℝ) * (2 * Real.log (N : ℝ)) by linarith)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpp, hpN⟩ := hS p hp
  have hq : 1 ≤ N / p := (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa)
  have hr := (Nat.div_lt_iff_lt_mul hpp.pos).mp (Nat.lt_succ_self (N / p))
  have hm := Nat.mul_le_mul_right p hq
  rw [Nat.succ_mul] at hr
  rw [one_mul] at hm
  have hn : N ≤ 2 * (N / p) * p := by rw [mul_assoc]; omega
  have hc : (N : ℝ) ≤ 2 * ((N / p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.pos)
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hpp.pos : (0 : ℝ) < p)]
  nlinarith [mul_le_mul_of_nonneg_right hc hl]

theorem prime_weight_sq_sum_le (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ N) (b w : ℕ → ℝ)
    (hb : ∀ p ∈ S, |b p| ≤ 2)
    (hw : ∀ p ∈ S, |w p| ≤ Real.log (p : ℝ) / Real.sqrt (p : ℝ)) :
    ∑ p ∈ S, (b p * w p) ^ 2 ≤ 8 * Real.log (N : ℝ) ^ 2 := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ ∑ p ∈ S, 4 * (Real.log (p : ℝ) / p) * Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp, hpN⟩ := hS p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.pos)
      have hm := Real.log_le_log hp0 (show (p : ℝ) ≤ N by exact_mod_cast hpN)
      rw [← sq_abs, abs_mul]
      refine (pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hb p hp) (hw p hp) (abs_nonneg _) (by norm_num)) 2).trans ?_
      rw [mul_pow, div_pow, Real.sq_sqrt hp0.le]
      convert mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 4 * (Real.log (p : ℝ) / p) by positivity) using 1 <;> ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_right (prime_log_div_sum_le N hN S hS) hL]

#print axioms primeDivisor_log_sum_le
#print axioms floor_prime_log_sum_le
#print axioms prime_log_div_sum_le
#print axioms prime_weight_sq_sum_le

end

end Paper44.Diagonal
end

/- Spline -/
section
open MeasureTheory Set

namespace Paper44.Spline

noncomputable section

def a : ℝ := Real.log 4

def weight (u : ℝ) : ℝ := 2 * Real.exp (-u / 2)

def h (u : ℝ) : ℝ := if u ∈ Icc a (2 * a) then weight u else 0

def hK : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => h x
  | n + 2, x =>
      ∫ t in Ioc a (2 * a), weight t * hK (n + 1) (x - t)

theorem a_pos : 0 < a := by
  exact Real.log_pos (by norm_num : (1 : ℝ) < 4)

theorem weight_nonneg (u : ℝ) : 0 ≤ weight u := by
  exact mul_nonneg (by norm_num) (Real.exp_pos _).le

theorem weight_continuous : Continuous weight := by
  unfold weight
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_id.neg.div_const 2))

theorem weight_integrable : IntegrableOn weight (Ioc a (2 * a)) := by
  exact weight_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem exp_left : Real.exp (-a / 2) = 1 / 2 := by
  have ha : a = Real.log 2 + Real.log 2 := by
    unfold a
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [show -a / 2 = -Real.log 2 by linarith,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem exp_right : Real.exp (-(2 * a) / 2) = 1 / 4 := by
  rw [show -(2 * a) / 2 = -a by ring, Real.exp_neg]
  unfold a
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  norm_num

theorem weight_mass : (∫ t in Ioc a (2 * a), weight t) = 1 := by
  have hab : a ≤ 2 * a := by linarith [a_pos]
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ => -4 * Real.exp (-u / 2)) (weight t) t := by
    unfold weight
    convert (((hasDerivAt_id' t).neg.div_const (2 : ℝ)).exp.const_mul
      (-4 : ℝ)) using 1 <;> simp only [Pi.neg_apply] <;> ring
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (weight_continuous.intervalIntegrable _ _)]
  rw [exp_left, exp_right]
  norm_num

theorem abs_h_le_one (x : ℝ) : |h x| ≤ 1 := by
  unfold h
  split
  · rename_i hx
    rw [abs_of_nonneg (weight_nonneg x)]
    have he : Real.exp (-x / 2) ≤ Real.exp (-a / 2) :=
      Real.exp_le_exp.mpr (by linarith [hx.1])
    rw [exp_left] at he
    unfold weight
    linarith
  · norm_num

theorem hK_one (x : ℝ) : hK 1 x = h x := by
  rw [hK]

theorem hK_succ (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    hK (k + 1) x =
      ∫ t in a..2 * a, weight t * hK k (x - t) := by
  rw [intervalIntegral.integral_of_le (by linarith [a_pos] : a ≤ 2 * a)]
  cases k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ n => rw [hK]

theorem abs_hK_le_one (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    |hK k x| ≤ 1 := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => rw [hK_one]; exact abs_h_le_one x
  | succ k hk ih =>
    rw [hK_succ k hk, intervalIntegral.integral_of_le
      (by linarith [a_pos] : a ≤ 2 * a), ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le weight_integrable ?_)
      weight_mass.le
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg t)]
      exact mul_le_of_le_one_right (weight_nonneg t) (ih (x - t))

theorem support_hK (k : ℕ) (hk : 1 ≤ k) :
    Function.support (hK k) ⊆ Icc ((k : ℝ) * a) (2 * (k : ℝ) * a) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro x hx
    change hK 1 x ≠ 0 at hx
    rw [hK_one] at hx
    have hm : x ∈ Icc a (2 * a) := by
      by_contra hn
      exact hx (by simp [h, hn])
    simpa using hm
  | succ k hk ih =>
    intro x hx
    change hK (k + 1) x ≠ 0 at hx
    by_contra hout
    apply hx
    rw [hK_succ k hk, intervalIntegral.integral_of_le
      (by linarith [a_pos] : a ≤ 2 * a)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hz : hK k (x - t) = 0 := by
      by_contra hn
      have hm := ih (show x - t ∈ Function.support (hK k) from hn)
      apply hout
      rw [Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith [hm.1, ht.1], by linarith [hm.2, ht.2]⟩
    simp [hz]

#print axioms a_pos
#print axioms weight_nonneg
#print axioms weight_continuous
#print axioms weight_integrable
#print axioms exp_left
#print axioms exp_right
#print axioms weight_mass
#print axioms abs_h_le_one
#print axioms hK_one
#print axioms hK_succ
#print axioms abs_hK_le_one
#print axioms support_hK

end

end Paper44.Spline
end

/- Primes -/
section
section
open PaintLaws.CylinderPrimes PaintLaws.ParityForms
open scoped BigOperators

noncomputable section

namespace Paper44.Pairs

section

variable
  (counts : ∀ n : ℕ, n ≠ 0 →
    (count Q0 (n : ℤ) : ℝ) - count Q1 (n : ℤ) = 2 * b n)
  (h2 : b 2 = -1)

include counts in
theorem R207_one (n : ℕ) (hn : n ≠ 0) (hr : n % 3 = 1) :
    R207 n = 2 * b n := by
  have hz : (n : ℤ) % 3 = 1 := by omega
  unfold R207
  rw [countH hz, countG hz]
  exact counts n hn

theorem R207_two (n : ℕ) (hr : n % 3 = 2) :
    R207 n = 0 := by
  have hz : (n : ℤ) % 3 = 2 := by omega
  unfold R207
  rw [countH_zero hz, countG_zero hz]
  simp

include h2 in
theorem b_double (n : ℕ) (ho : Odd n) :
    b (2 * n) = -b n := by
  have hm : b (2 * n) = b 2 * b n := by
    exact
      (FieldTarget.CylinderThesis.Ellipse.Product.multiplicative true).map_mul_of_coprime
        (Nat.coprime_two_left.mpr ho)
  rw [hm, h2, neg_one_mul]

include counts h2 in
theorem R207_pair (n : ℕ) (hr : n % 3 ≠ 0) (ho : Odd n)
    (hn : n ≠ 0) :
    R207 n - R207 (2 * n) = 2 * b n := by
  rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h
  · rw [R207_one counts n hn h, R207_two (2 * n) (by omega), sub_zero]
  · rw [R207_two n h, R207_one counts (2 * n) (by omega) (by omega),
        b_double h2 n ho]
    ring

include counts h2 in
theorem R207_pair_sum (s : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ n ∈ s, n % 3 ≠ 0 ∧ Odd n ∧ n ≠ 0) :
    (∑ n ∈ s, w n * R207 n) - (∑ n ∈ s, w n * R207 (2 * n)) =
      2 * ∑ n ∈ s, w n * b n := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  obtain ⟨hr, ho, hne⟩ := hs n hn
  rw [← mul_sub, R207_pair counts h2 n hr ho hne]
  ring

end

theorem finite_sum_split {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + (∑ i ∈ s, g i) ∧
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  exact ⟨Finset.sum_add_distrib, Finset.sum_sub_distrib f g⟩

theorem C207_diagonal (B1 B2 B Bh C207 D : ℝ)
    (hB : B = B1 + B2) (hBh : Bh = B1 - B2)
    (h207 : 2 * (C207 + D) = B ^ 2 + Bh ^ 2) :
    C207 + D = B1 ^ 2 + B2 ^ 2 := by
  rw [hB, hBh] at h207
  linarith only [h207]

theorem doubled_identity (B1 B2 B Bh C92 C207 D : ℝ)
    (hB : B = B1 + B2) (hBh : Bh = B1 - B2)
    (h92 : C92 + D = B ^ 2)
    (h207 : 2 * (C207 + D) = B ^ 2 + Bh ^ 2) :
    C207 - C92 = -2 * B1 * B2 := by
  have hd := C207_diagonal B1 B2 B Bh C207 D hB hBh h207
  rw [hB] at h92
  linarith only [hd, h92]

theorem finite_sum_identity {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (C92 C207 D : ℝ)
    (h92 : C92 + D = (∑ i ∈ s, (f i + g i)) ^ 2)
    (h207 : 2 * (C207 + D) =
      (∑ i ∈ s, (f i + g i)) ^ 2 + (∑ i ∈ s, (f i - g i)) ^ 2) :
    C207 + D = (∑ i ∈ s, f i) ^ 2 + (∑ i ∈ s, g i) ^ 2 ∧
    C207 - C92 = -2 * (∑ i ∈ s, f i) * (∑ i ∈ s, g i) := by
  obtain ⟨hB, hBh⟩ := finite_sum_split s f g
  exact ⟨C207_diagonal _ _ _ _ _ _ hB hBh h207,
    doubled_identity _ _ _ _ _ _ _ hB hBh h92 h207⟩

#print axioms R207_one
#print axioms R207_two
#print axioms b_double
#print axioms R207_pair
#print axioms R207_pair_sum
#print axioms finite_sum_split
#print axioms C207_diagonal
#print axioms doubled_identity
#print axioms finite_sum_identity

end Paper44.Pairs

end

end
noncomputable section
namespace Paper44.Primes
open PaintLaws
open ParityForms
open FieldTarget.CylinderThesis.Ellipse (reps shell)
open FieldTarget.CylinderThesis.Ellipse.Product (coeff)
open PrimeOrb.PairEnergy (pairSum)
open Finset

def b (p : ℕ) : ℝ := coeff true p
def χ (p : ℕ) : ℝ := if p % 3 = 1 then 1 else -1
def R92 (n : ℕ) : ℝ := (count A n : ℝ) - count B n
def R207 (n : ℕ) : ℝ := (count H n : ℝ) - count G n
def other207 (n : ℕ) : ℝ := (count A3 n : ℝ) - count B3 n
def Good (p : ℕ) := p.Prime ∧ 3 < p ∧ p ≠ 23

variable {p q : ℕ}

theorem count0 (n : ℤ) :
    reps FieldTarget.CylinderThesis.Ellipse.A n = (count Q0 n : ℤ) := by
  rw [reps, Set.ncard_def, Set.encard, ENat.toNat_card]
  rfl

theorem count1 (n : ℤ) :
    reps FieldTarget.CylinderThesis.Ellipse.B n = (count Q1 n : ℤ) := by
  rw [reps, Set.ncard_def, Set.encard, ENat.toNat_card]
  rfl

theorem odd_int (hp : Good p) : Odd (p : ℤ) := by
  obtain ⟨h,t,z⟩ := hp
  obtain ⟨k,hk⟩ := h.odd_of_ne_two (by omega)
  exact ⟨k, by exact_mod_cast hk⟩

theorem cop (hp : Good p) (hq : Good q) (hlt : q < p) : p.Coprime q :=
  (Nat.coprime_primes hp.1 hq.1).mpr (ne_of_gt hlt)

theorem signed (hp : Good p) (hq : Good q) (hlt : q < p) :
    (count Q0 ↑(p*q : ℕ) : ℝ) - count Q1 ↑(p*q : ℕ) = 2 * b p * b q := by
  have h := Products23.signed hp.1 hq.1 (cop hp hq hlt)
  rw [count0, count1] at h
  simpa only [Int.cast_natCast, b] using h

theorem pure_pair (hp : Good p) (hq : Good q) (hlt : q < p) :
    R92 (p*q) = 2 * b p * b q := by
  have ho : Odd (↑(p*q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (odd_int hp).mul (odd_int hq)
  rw [R92, countA ho, countB ho, signed hp hq hlt]

theorem residue (hp : Good p) : p % 3 = 1 ∨ p % 3 = 2 := by
  obtain ⟨h,t,z⟩ := hp
  have hn : p % 3 ≠ 0 := fun he => by
    have hd := (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  omega

theorem mask (hp : Good p) (hq : Good q) :
    ((↑(p*q : ℕ) : ℤ) % 3 = 1 ∧ χ p * χ q = 1) ∨
    ((↑(p*q : ℕ) : ℤ) % 3 = 2 ∧ χ p * χ q = -1) := by
  have hm := Nat.mul_mod p q 3
  rcases residue hp with a | a <;> rcases residue hq with c | c <;>
    rw [a,c] at hm <;> norm_num [χ,a,c] at hm ⊢ <;> omega

theorem both_pairs (hp : Good p) (hq : Good q) (hlt : q < p) :
    R207 (p*q) = b p * b q * (1 + χ p * χ q) ∧
    other207 (p*q) = b p * b q * (1 - χ p * χ q) := by
  unfold R207 other207
  rcases mask hp hq with ⟨hr,hs⟩ | ⟨hr,hs⟩
  · rw [countH hr, countG hr, countA3_zero hr, countB3_zero hr, signed hp hq hlt, hs]
    push_cast
    constructor <;> ring
  · rw [countH_zero hr, countG_zero hr, countA3 hr, countB3 hr, signed hp hq hlt, hs]
    push_cast
    constructor <;> ring

theorem chi_sq (p : ℕ) : χ p ^ 2 = 1 := by
  unfold χ
  split <;> norm_num

theorem counts_all (n : ℕ) (hn : n ≠ 0) :
    (count Q0 (n : ℤ) : ℝ) - count Q1 (n : ℤ) = 2 * b n := by
  obtain ⟨s,t⟩ := E31.Pair.counts hn
  rw [count0] at s
  rw [count1] at t
  simp only [Int.cast_natCast] at s t
  rw [s,t,b]
  ring

open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product S3Windows in
theorem b_two : b 2 = -1 := by
  have h := (first_regular Nat.prime_two (from_other two_balance)).2
  simpa [b,paint] using h

theorem doubled (n : ℕ) (hr : n % 3 ≠ 0) (ho : Odd n) (hn : n ≠ 0) :
    R207 n - R207 (2*n) = 2 * b n :=
  Paper44.Pairs.R207_pair counts_all b_two n hr ho hn

#print axioms counts_all
#print axioms b_two
#print axioms doubled
#print axioms pure_pair
#print axioms both_pairs
#print axioms FieldTarget.CylinderThesis.Ellipse.Product.multiplicative
end Paper44.Primes
namespace Paper44.Weights
open Finset Paper44.Primes
open PrimeOrb.PairEnergy (square_expand)

variable (S : Finset ℕ) (g : ℕ → ℝ)

def P (R : ℕ → ℝ) : ℝ := ∑ p ∈ S, ∑ q ∈ S with q < p, g p * g q * R (p*q)
def B : ℝ := ∑ p ∈ S, g p * b p
def Bh : ℝ := ∑ p ∈ S, g p * b p * χ p
def D : ℝ := ∑ p ∈ S, (g p * b p)^2
variable (hS : ∀ p ∈ S, Good p)
include hS

theorem pure : P S g R92 + D S g = (B S g)^2 := by
  unfold B D P
  rw [square_expand S (fun p => g p * b p), add_comm]
  congr 1
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  obtain ⟨hq,hlt⟩ := mem_filter.mp hq
  rw [pure_pair (hS p hp) (hS q hq) hlt]
  ring

theorem twisted : 2 * (P S g R207 + D S g) = (B S g)^2 + (Bh S g)^2 := by
  have hd : (∑ p ∈ S, (g p * b p * χ p)^2) = D S g := by
    refine sum_congr rfl fun p _ => ?_
    rw [mul_pow, chi_sq, mul_one]
  have hoff : 2 * P S g R207 =
      (∑ p ∈ S, ∑ q ∈ S with q < p, 2 * (g p * b p) * (g q * b q)) +
      ∑ p ∈ S, ∑ q ∈ S with q < p, 2 * (g p * b p * χ p) * (g q * b q * χ q) := by
    unfold P
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hq,hlt⟩ := mem_filter.mp hq
    rw [(both_pairs (hS p hp) (hS q hq) hlt).1]
    ring
  unfold B Bh
  rw [square_expand S (fun p => g p * b p),
      square_expand S (fun p => g p * b p * χ p), hd, mul_add, hoff]
  unfold D
  ring

theorem doubled_sum : P S g (fun n => R207 (2*n)) = P S g R207 - P S g R92 := by
  unfold P
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq,hlt⟩ := mem_filter.mp hq
  have hs := hS p hp
  have ht := hS q hq
  have hr : p*q % 3 ≠ 0 := by
    rw [Nat.mul_mod]
    rcases residue hs with a|a <;> rcases residue ht with c|c <;> rw [a,c] <;> decide
  have ho := (hs.1.odd_of_ne_two (by have := hs.2.1; omega)).mul
    (ht.1.odd_of_ne_two (by have := ht.2.1; omega))
  have hd := doubled (p*q) hr ho (mul_ne_zero hs.1.ne_zero ht.1.ne_zero)
  have he : b (p*q) = b p * b q :=
    (FieldTarget.CylinderThesis.Ellipse.Product.multiplicative true).map_mul_of_coprime (cop hs ht hlt)
  rw [he] at hd
  rw [pure_pair hs ht hlt]
  linear_combination -g p * g q * hd
#print axioms pure
#print axioms twisted
#print axioms doubled_sum
end Paper44.Weights
end
end

/- Trace -/
section
noncomputable section

namespace Paper44.Trace

open scoped BigOperators

def coeff (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ)
    (u v : ℕ → Fin 2 → ℂ) (a : Fin 3 × Fin 2) : ℕ → ℂ
  | 0 => C a.1 a.2
  | r + 1 =>
    if a.1 = 0 then 0
    else if a.1 = 1 then (g (2 * r + 2) : ℂ) * v r a.2
    else (g (2 * r + 1) : ℂ) * u r a.2

def normSq (C : Fin 3 → Fin 2 → ℂ) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 2, ‖C j i‖ ^ 2

theorem coeff_zero_energy (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ)
    (u v : ℕ → Fin 2 → ℂ) :
    (∑ a : Fin 3 × Fin 2, ‖coeff C g u v a 0‖ ^ 2) = normSq C := by
  rw [Fintype.sum_prod_type]
  rfl

theorem scaled_row_energy (x : ℝ) (w : Fin 2 → ℂ)
    (hw : (∑ i : Fin 2, ‖w i‖ ^ 2) = 1) :
    (∑ i : Fin 2, ‖(x : ℂ) * w i‖ ^ 2) = x ^ 2 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, hw, mul_one]

theorem coeff_succ_energy (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ)
    (u v : ℕ → Fin 2 → ℂ)
    (hu : ∀ r, (∑ i : Fin 2, ‖u r i‖ ^ 2) = 1)
    (hv : ∀ r, (∑ i : Fin 2, ‖v r i‖ ^ 2) = 1) (r : ℕ) :
    (∑ a : Fin 3 × Fin 2, ‖coeff C g u v a (r + 1)‖ ^ 2) =
      g (2 * r + 1) ^ 2 + g (2 * r + 2) ^ 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [coeff, if_pos, if_neg h10, if_neg h20, if_neg h21,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
    zero_add]
  rw [scaled_row_energy _ _ (hv r), scaled_row_energy _ _ (hu r), add_comm]

theorem aggregate_parseval (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ)
    (u v : ℕ → Fin 2 → ℂ)
    (hu : ∀ r, (∑ i : Fin 2, ‖u r i‖ ^ 2) = 1)
    (hv : ∀ r, (∑ i : Fin 2, ‖v r i‖ ^ 2) = 1) (M : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ a : Fin 3 × Fin 2,
        ‖Paper44.Fourier.poly (M + 1) (coeff C g u v a) t‖ ^ 2) /
        (2 * Real.pi) =
      normSq C + ∑ m ∈ Finset.range (2 * M), g (m + 1) ^ 2 := by
  rw [Paper44.Join.vector_parseval Finset.univ (M + 1) (coeff C g u v)]
  rw [Finset.sum_range_succ', coeff_zero_energy, add_comm]
  congr 1
  calc
    (∑ r ∈ Finset.range M,
        ∑ a : Fin 3 × Fin 2, ‖coeff C g u v a (r + 1)‖ ^ 2) =
        ∑ r ∈ Finset.range M,
          (g (2 * r + 1) ^ 2 + g (2 * r + 2) ^ 2) := by
            apply Finset.sum_congr rfl
            intro r _
            exact coeff_succ_energy C g u v hu hv r
    _ = ∑ m ∈ Finset.range (2 * M), g (m + 1) ^ 2 :=
      Paper44.Energy.sum_positive_pairs (fun m => g m ^ 2) M

#print axioms Paper44.Trace.coeff_zero_energy
#print axioms Paper44.Trace.scaled_row_energy
#print axioms Paper44.Trace.coeff_succ_energy
#print axioms Paper44.Trace.aggregate_parseval

end Paper44.Trace

end
end

/- PrimeApply -/
section
namespace Paper44.PrimeApply

noncomputable section

open scoped BigOperators

def primeSupport (k : ℕ) : Finset ℕ :=
  (Finset.Icc (4 ^ k) (16 ^ k)).filter Nat.Prime

def primeWeight (k : ℕ) (ω : ℝ) (p : ℕ) : ℝ :=
  Real.log (p : ℝ) / Real.sqrt (p : ℝ) *
    Spline.hK k (Real.log (p : ℝ)) *
    Real.cos (ω * Real.log (p : ℝ))

theorem mem_primeSupport {k p : ℕ} :
    p ∈ primeSupport k ↔
      (4 ^ k ≤ p ∧ p ≤ 16 ^ k) ∧ p.Prime := by
  simp only [primeSupport, Finset.mem_filter, Finset.mem_Icc]

theorem good_of_mem_primeSupport {k p : ℕ} (hk : 4 ≤ k)
    (hp : p ∈ primeSupport k) : Primes.Good p := by
  obtain ⟨⟨hlo, _⟩, hprime⟩ := mem_primeSupport.mp hp
  have hpow : (4 : ℕ) ^ 4 ≤ 4 ^ k :=
    Nat.pow_le_pow_right (by decide) hk
  have hlarge : 256 ≤ p := le_trans hpow hlo
  exact ⟨hprime, by omega, by omega⟩

theorem abs_b_le_two {p : ℕ} (hp : Primes.Good p) :
    |(Primes.b p : ℝ)| ≤ 2 := by
  rcases PaintLaws.Products23.prime_cases hp.1 hp.2.2 with
    ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;>
    norm_num [Primes.b, he]

theorem abs_primeWeight_le {k p : ℕ} (hk : 1 ≤ k)
    (ω : ℝ) (hp : p.Prime) :
    |primeWeight k ω p| ≤
      Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp.one_le
  have hnonneg : 0 ≤ Real.log (p : ℝ) / Real.sqrt (p : ℝ) :=
    div_nonneg (Real.log_nonneg hp1) (Real.sqrt_nonneg _)
  unfold primeWeight
  rw [abs_mul, abs_mul, abs_of_nonneg hnonneg]
  calc
    _ ≤ Real.log (p : ℝ) / Real.sqrt (p : ℝ) *
          |Spline.hK k (Real.log (p : ℝ))| :=
      mul_le_of_le_one_right
        (mul_nonneg hnonneg (abs_nonneg _))
        (Real.abs_cos_le_one _)
    _ ≤ Real.log (p : ℝ) / Real.sqrt (p : ℝ) :=
      mul_le_of_le_one_right hnonneg
        (Spline.abs_hK_le_one k hk _)

theorem prime_spline_diagonal_le (k : ℕ) (hk : 4 ≤ k) (ω : ℝ) :
    ∑ p ∈ primeSupport k,
      ((Primes.b p : ℝ) * primeWeight k ω p) ^ 2 ≤
        8 * (Real.log 16) ^ 2 * (k : ℝ) ^ 2 := by
  have hN : 1 ≤ (16 : ℕ) ^ k :=
    Nat.one_le_pow k 16 (by decide)
  have hS : ∀ p ∈ primeSupport k, Nat.Prime p ∧ p ≤ 16 ^ k := by
    intro p hp
    obtain ⟨⟨_, hhi⟩, hprime⟩ := mem_primeSupport.mp hp
    exact ⟨hprime, hhi⟩
  have hb : ∀ p ∈ primeSupport k, |(Primes.b p : ℝ)| ≤ 2 := by
    intro p hp
    exact abs_b_le_two (good_of_mem_primeSupport hk hp)
  have hw : ∀ p ∈ primeSupport k,
      |primeWeight k ω p| ≤
        Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
    intro p hp
    exact abs_primeWeight_le (by omega) ω (hS p hp).1
  calc
    _ ≤ 8 * Real.log (((16 : ℕ) ^ k : ℕ) : ℝ) ^ 2 :=
      Diagonal.prime_weight_sq_sum_le (16 ^ k) hN (primeSupport k)
        hS (fun p => (Primes.b p : ℝ)) (primeWeight k ω) hb hw
    _ = 8 * (Real.log 16) ^ 2 * (k : ℝ) ^ 2 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num <;> ring

#print axioms Paper44.PrimeApply.mem_primeSupport
#print axioms Paper44.PrimeApply.good_of_mem_primeSupport
#print axioms Paper44.PrimeApply.abs_b_le_two
#print axioms Paper44.PrimeApply.abs_primeWeight_le
#print axioms Paper44.PrimeApply.prime_spline_diagonal_le

end

end Paper44.PrimeApply
end

/- Limit -/
section
open Filter

namespace Paper44.Limit

noncomputable section

def Upper (F : Filter ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in F, u k ≤ Real.exp (ε * (k : ℝ))

theorem eventually_quadratic_le_exp
    {F : Filter ℕ} (hk : Tendsto (fun k : ℕ => k) F atTop)
    (D δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ (k : ℕ) in F, D * (k : ℝ) ^ 2 ≤ Real.exp (δ * (k : ℝ)) := by
  have hp : 0 < (δ / 3) ^ 3 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (D / (δ / 3) ^ 3)
  filter_upwards [hk.eventually (eventually_ge_atTop N)] with k hNk
  have hcast : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
  have hD : D ≤ (k : ℝ) * (δ / 3) ^ 3 :=
    (div_le_iff₀ hp).mp (le_trans hN.le hcast)
  have hx : 0 ≤ δ / 3 * (k : ℝ) := by positivity
  have he : δ / 3 * (k : ℝ) ≤ Real.exp (δ / 3 * (k : ℝ)) := by
    linarith [Real.add_one_le_exp (δ / 3 * (k : ℝ))]
  calc
    D * (k : ℝ) ^ 2
        ≤ ((k : ℝ) * (δ / 3) ^ 3) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hD (sq_nonneg _)
    _ = (δ / 3 * (k : ℝ)) ^ 3 := by ring
    _ ≤ Real.exp (δ / 3 * (k : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hx he 3
    _ = Real.exp (δ * (k : ℝ)) := by
          rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring

theorem upper_of_sq_le
    {F : Filter ℕ} {b T : ℕ → ℝ} {A C : ℝ}
    (hk : Tendsto (fun k : ℕ => k) F atTop)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : Upper F b)
    (hT : ∀ᶠ k in F,
      T k ^ 2 ≤ (A * (k : ℝ) ^ 2 + 1) *
        (2 * b k + 4 * C * (k : ℝ) ^ 2)) :
    Upper F T := by
  intro ε hε
  let δ : ℝ := 2 * ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [
    hT, hb δ hδ,
    eventually_quadratic_le_exp hk (A + 1) δ hδ,
    eventually_quadratic_le_exp hk (4 * C) δ hδ,
    eventually_quadratic_le_exp hk 3 δ hδ,
    hk.eventually (eventually_ge_atTop 1)
  ] with k ht hb' ha hc hthree hk1
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  let E : ℝ := Real.exp (δ * (k : ℝ))
  have hE : 0 < E := Real.exp_pos _
  have hE3 : 3 ≤ E := by
    unfold E
    linarith
  have hfirst : A * (k : ℝ) ^ 2 + 1 ≤ E := by
    unfold E
    linarith only [ha, hk2]
  have hfirst0 : 0 ≤ A * (k : ℝ) ^ 2 + 1 := by positivity
  have hsecond : 2 * b k + 4 * C * (k : ℝ) ^ 2 ≤ E ^ 2 := by
    have hsum : 2 * b k + 4 * C * (k : ℝ) ^ 2 ≤ 3 * E := by
      unfold E
      linarith only [hb', hc]
    exact hsum.trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hE3 hE.le)
  have hs : T k ^ 2 ≤ Real.exp (ε * (k : ℝ)) ^ 2 := by
    calc
      T k ^ 2
          ≤ (A * (k : ℝ) ^ 2 + 1) *
              (2 * b k + 4 * C * (k : ℝ) ^ 2) := ht
      _ ≤ (A * (k : ℝ) ^ 2 + 1) * E ^ 2 :=
            mul_le_mul_of_nonneg_left hsecond hfirst0
      _ ≤ E * E ^ 2 :=
            mul_le_mul_of_nonneg_right hfirst (sq_nonneg _)
      _ = Real.exp (ε * (k : ℝ)) ^ 2 := by
            unfold E δ
            rw [pow_two, pow_two, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_add]
            congr 1
            ring
  have hpos := Real.exp_pos (ε * (k : ℝ))
  nlinarith

#print axioms Paper44.Limit.Upper
#print axioms Paper44.Limit.eventually_quadratic_le_exp
#print axioms Paper44.Limit.upper_of_sq_le

end

end Paper44.Limit
end

/- BalanceJoin -/
section
namespace Paper44.BalanceJoin

open Paper44.Modes WaveBalance

noncomputable section

theorem quaternion_fourEnergy (n r s a b c : ℤ) :
    4 * (Complex.normSq (countU n r s) + Complex.normSq (countV a b c)) =
      ((fourEnergy (-2 * n + r + s) r s a b c : ℤ) : ℝ) := by
  rw [balanced_counts_int]
  unfold fourEnergy turnCost swapCost
  apply congrArg (fun z : ℤ => (z : ℝ))
  ring

theorem cyclic_quaternion_energy_attains (n u v R W : ℤ) :
    4 * (Complex.normSq
            (countU n (cycleCount 2 u R 0) (cycleCount 2 u R 1)) +
          Complex.normSq
            (countV (cycleCount 3 v W 0) (cycleCount 3 v W 1)
              (cycleCount 3 v W 2))) =
      (((-2 * n + cycleCount 2 u R 0 + cycleCount 2 u R 1) ^ 2 +
          3 * oddIndicator R + 4 * threeIndicator W : ℤ) : ℝ) := by
  rw [quaternion_fourEnergy]
  exact congrArg (fun z : ℤ => (z : ℝ))
    (cyclic_fourEnergy_attains
      (-2 * n + cycleCount 2 u R 0 + cycleCount 2 u R 1) u v R W)

end

#print axioms Paper44.BalanceJoin.quaternion_fourEnergy
#print axioms Paper44.BalanceJoin.cyclic_quaternion_energy_attains

end Paper44.BalanceJoin
end

/- Bridge -/
section
namespace Paper44.Bridge

open Paper44.Primes Paper44.Weights

noncomputable section

variable (S : Finset ℕ) (g : ℕ → ℝ)

def B1 : ℝ := ∑ p ∈ S with p % 3 = 1, g p * b p

def B2 : ℝ := ∑ p ∈ S with p % 3 = 2, g p * b p

variable (hS : ∀ p ∈ S, Good p)

include hS

theorem B_eq : B S g = B1 S g + B2 S g := by
  unfold B B1 B2
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rcases residue (hS p hp) with h | h
  · simp [h]
  · simp [h]

theorem Bh_eq : Bh S g = B1 S g - B2 S g := by
  unfold Bh B1 B2
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rcases residue (hS p hp) with h | h
  · simp [χ, h]
  · simp [χ, h]

theorem pure_eq :
    P S g R92 = (B1 S g + B2 S g) ^ 2 - D S g := by
  have h := Paper44.Weights.pure S g hS
  rw [B_eq S g hS] at h
  exact eq_sub_of_add_eq h

theorem twisted_eq :
    P S g R207 = (B1 S g) ^ 2 + (B2 S g) ^ 2 - D S g := by
  have h := Paper44.Weights.twisted S g hS
  rw [B_eq S g hS, Bh_eq S g hS] at h
  linear_combination h / 2

theorem doubled_eq :
    P S g (fun n => R207 (2 * n)) = -2 * B1 S g * B2 S g := by
  rw [Paper44.Weights.doubled_sum S g hS, twisted_eq S g hS, pure_eq S g hS]
  ring

theorem three_equations :
    P S g R92 = (B1 S g + B2 S g) ^ 2 - D S g ∧
    P S g R207 = (B1 S g) ^ 2 + (B2 S g) ^ 2 - D S g ∧
    P S g (fun n => R207 (2 * n)) = -2 * B1 S g * B2 S g :=
  ⟨pure_eq S g hS, twisted_eq S g hS, doubled_eq S g hS⟩

#print axioms Paper44.Bridge.B_eq
#print axioms Paper44.Bridge.Bh_eq
#print axioms Paper44.Bridge.pure_eq
#print axioms Paper44.Bridge.twisted_eq
#print axioms Paper44.Bridge.doubled_eq
#print axioms Paper44.Bridge.three_equations

end

end Paper44.Bridge
end

/- Roots -/
section
namespace Paper44.Roots
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product

theorem count_eq (p : ℕ) (hp : p.Prime) :
    coeff true p = (discriminant23CubicRootCount p : ℝ) - 1 := by
  have h := PrimeOrb.Descent31.mark_eq p hp
  obtain ⟨u,v⟩ := E31.Pair.counts hp.ne_zero
  rw [u,v] at h
  linarith

#print axioms count_eq
#print axioms PrimeOrb.Descent31.small
#print axioms PrimeOrb.Descent31.counts
#print axioms PrimeOrb.QuatPlane31.realize_recover
#print axioms PrimeOrb.QuatPlane31.axis23
#print axioms PaintLaws.UnitaryWords.word_unitary
#print axioms PaintLaws.UnitaryWords.corner_word_zero
end Paper44.Roots
end

/- Cofinal -/
section
namespace Paper44.Cofinal

open Filter Paper44.Charge Paper44.Limit

noncomputable section

variable {ι : Type*}

theorem upper_posPart {F : Filter ℕ} {b : ℕ → ℝ} (hb : Upper F b) :
    Upper F (fun k => max (b k) 0) := by
  intro ε hε
  filter_upwards [hb ε hε] with k hk
  exact max_le hk (Real.exp_pos _).le

theorem adverse_sum_upper
    {F : Filter ℕ} (s : ℕ → Finset ι)
    (x y p q d e : ℕ → ι → ℝ) {A C : ℝ}
    (hk : Tendsto (fun k : ℕ => k) F atTop)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hcard : ∀ᶠ k in F, ((s k).card : ℝ) ≤ A * (k : ℝ)^2 + 1)
    (hD : ∀ᶠ k in F, (∑ i ∈ s k, (d k i + e k i)) ≤ C * (k : ℝ)^2)
    (hd : ∀ᶠ k in F, ∀ i ∈ s k, 0 ≤ d k i)
    (he : ∀ᶠ k in F, ∀ i ∈ s k, 0 ≤ e k i)
    (hx : ∀ᶠ k in F, ∀ i ∈ s k, (x k i)^2 = p k i + d k i)
    (hy : ∀ᶠ k in F, ∀ i ∈ s k, (y k i)^2 = q k i + e k i)
    (hb :
      Upper F (fun k =>
        ∑ i ∈ (s k).filter (fun i => x k i + y k i < 0),
          (p k i + q k i + 2 * x k i * y k i)) ∨
      Upper F (fun k =>
        ∑ i ∈ s k, (adverse
          (Z (x k i) (p k i) + Z (y k i) (q k i)))^2)) :
    Upper F (fun k => adverse (∑ i ∈ s k, (x k i + y k i))) := by
  classical
  let u : ℕ → ι → ℝ := fun k i => x k i + y k i
  let r : ℕ → ι → ℝ := fun k i => p k i + q k i + 2 * x k i * y k i
  let w : ℕ → ι → ℝ := fun k i => d k i + e k i
  let D : ℕ → ℝ := fun k => ∑ i ∈ s k, w k i
  let T : ℕ → ℝ := fun k => adverse (∑ i ∈ s k, u k i)
  have finish (b : ℕ → ℝ) (hub : Upper F b) (hbn : ∀ k, 0 ≤ b k)
      (hlocal : ∀ᶠ k in F,
        (T k)^2 ≤ ((s k).card : ℝ) * (2 * b k + 4 * D k)) :
      Upper F T := by
    apply upper_of_sq_le hk hA hC hub
    filter_upwards [hlocal, hcard, hD, hd, he] with k ht hc hdk hdk₀ hek₀
    have hDn : 0 ≤ D k :=
      Finset.sum_nonneg fun i hi => add_nonneg (hdk₀ i hi) (hek₀ i hi)
    have hbk := hbn k
    change D k ≤ C * (k : ℝ)^2 at hdk
    calc
      (T k)^2 ≤ ((s k).card : ℝ) * (2 * b k + 4 * D k) := ht
      _ ≤ (A * (k : ℝ)^2 + 1) * (2 * b k + 4 * D k) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (A * (k : ℝ)^2 + 1) * (2 * b k + 4 * C * (k : ℝ)^2) := by
        rw [mul_assoc 4 C]
        exact mul_le_mul_of_nonneg_left
          (by linarith only [hdk])
          (by positivity)
  rcases hb with hs | hz
  · let b : ℕ → ℝ := fun k =>
      ∑ i ∈ (s k).filter (fun i => u k i < 0), r k i
    change Upper F b at hs
    apply finish (fun k => max (b k) 0) (upper_posPart hs)
      (fun k => le_max_right _ _)
    filter_upwards [hd, he, hx, hy] with k hdk hek hxk hyk
    have hw : ∀ i ∈ s k, 0 ≤ w k i :=
      fun i hi => add_nonneg (hdk i hi) (hek i hi)
    have hDn : 0 ≤ D k := Finset.sum_nonneg hw
    have hu : ∀ i ∈ s k, (u k i)^2 = r k i + w k i := by
      intro i hi
      dsimp [u, r, w]
      rw [add_sq, hxk i hi, hyk i hi]
      ring
    have hf : (∑ i ∈ (s k).filter (fun i => u k i < 0), w k i) ≤ D k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => hw i hi)
    refine (Paper44.Window.adverse_sum_sq_le (s k) (u k)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Paper44.Window.adverse_sq_sum_eq_negative (s k) (u k) (r k) (w k) hu,
      Finset.sum_add_distrib]
    change b k + _ ≤ 2 * max (b k) 0 + 4 * D k
    linarith only [hf, hDn, le_max_left (b k) 0, le_max_right (b k) 0]
  · let b : ℕ → ℝ := fun k =>
      ∑ i ∈ s k, (adverse
        (Z (x k i) (p k i) + Z (y k i) (q k i)))^2
    have hbn : ∀ k, 0 ≤ b k :=
      fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
    apply finish b hz hbn
    filter_upwards [hd, he, hx, hy] with k hdk hek hxk hyk
    have hDn : 0 ≤ D k :=
      Finset.sum_nonneg fun i hi => add_nonneg (hdk i hi) (hek i hi)
    exact Paper44.Window.adverse_sum_sq_transfer (s k) (u k) (b k) (D k)
      (hbn k) hDn
      (adverse_charge_error (s k) (x k) (y k) (p k) (q k) (d k) (e k)
        hdk hek hxk hyk)

#print axioms Paper44.Cofinal.upper_posPart
#print axioms Paper44.Cofinal.adverse_sum_upper

end

end Paper44.Cofinal
end
#print axioms WaveBalance.simultaneous_interval_minima
#print axioms WaveBalance.cyclic_fourEnergy_isLeast
#print axioms PrimeOrb.QuatPlane31.normal_image
#print axioms PrimeOrb.QuatPlane31.ham
#print axioms PrimeOrb.QuatPlane31.compose
#print axioms PrimeOrb.QuatPlane31.spin3_formula
#print axioms PrimeOrb.QuatPlane31.fails
#print axioms PrimeOrb.QuatPlane31.adj
#print axioms Paper44.Primes.count0
#print axioms Paper44.Primes.count1
#print axioms Paper44.Primes.odd_int
#print axioms Paper44.Primes.cop
#print axioms Paper44.Primes.signed
#print axioms Paper44.Primes.residue
#print axioms Paper44.Primes.mask
#print axioms Paper44.Primes.chi_sq


/- Shift -/
section
namespace Paper44.Shift

noncomputable section

variable {E : Type*}

abbrev Memory (M : ℕ) := Fin (M + 1) → ℝ

def forward (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (x : E × Memory M) : E × Memory M :=
  let y := g (x.1, x.2 0)
  (y.1, Fin.snoc (fun i : Fin M => x.2 i.succ) y.2)

def backward (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (x : E × Memory M) : E × Memory M :=
  let y := g.symm (x.1, x.2 (Fin.last M))
  (y.1, Fin.cons y.2 (fun i : Fin M => x.2 i.castSucc))

theorem backward_forward (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (x : E × Memory M) :
    backward M g (forward M g x) = x := by
  rcases x with ⟨z, t⟩
  apply Prod.ext
  · simp [backward, forward]
  · funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [backward, forward]
    · simp [backward, forward]

theorem forward_backward (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (x : E × Memory M) :
    forward M g (backward M g x) = x := by
  rcases x with ⟨z, t⟩
  apply Prod.ext
  · simp [forward, backward]
  · funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [forward, backward]
    · simp [forward, backward]

def step (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ)) :
    (E × Memory M) ≃ (E × Memory M) where
  toFun := forward M g
  invFun := backward M g
  left_inv := backward_forward M g
  right_inv := forward_backward M g

def plane (g : (E × ℝ) ≃ (E × ℝ)) (z : E) : E :=
  (g (z, 0)).1

theorem step_plane (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (x : E × Memory M) :
    (step M g x).1 = (g (x.1, x.2 0)).1 := by
  rfl

theorem step_shift (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (x : E × Memory M) (i : Fin M) :
    (step M g x).2 i.castSucc = x.2 i.succ := by
  change (forward M g x).2 i.castSucc = _
  simp [forward]

theorem step_last (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (x : E × Memory M) :
    (step M g x).2 (Fin.last M) = (g (x.1, x.2 0)).2 := by
  change (forward M g x).2 (Fin.last M) = _
  simp [forward]

theorem iterate_memory_zero (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (z : E) (n : ℕ) (j : Fin (M + 1)) (h : j.val + n ≤ M) :
    ((step M g)^[n] (z, (0 : Memory M))).2 j = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hj : j.val < M := by omega
    let i : Fin M := ⟨j.val, hj⟩
    have he : j = i.castSucc := by
      apply Fin.ext
      rfl
    rw [Function.iterate_succ_apply', he, step_shift]
    apply ih
    change j.val + 1 + n ≤ M
    omega

theorem iterate_plane (M : ℕ) (g : (E × ℝ) ≃ (E × ℝ))
    (z : E) (n : ℕ) (h : n ≤ M + 1) :
    ((step M g)^[n] (z, (0 : Memory M))).1 = (plane g)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n ≤ M := by omega
    have hz := iterate_memory_zero M g z n 0 (by simpa using hn)
    rw [Function.iterate_succ_apply', step_plane, hz, ih (by omega)]
    rw [Function.iterate_succ_apply']
    rfl

#print axioms forward
#print axioms backward
#print axioms backward_forward
#print axioms forward_backward
#print axioms step
#print axioms plane
#print axioms step_plane
#print axioms step_shift
#print axioms step_last
#print axioms iterate_memory_zero
#print axioms iterate_plane

end

end Paper44.Shift
end

/- Bilateral -/
section
noncomputable section

namespace Paper44.Bilateral

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def advance (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) (x : E × (ℤ → ℝ)) :
    E × (ℤ → ℝ) :=
  ((g (x.1, x.2 0)).1,
    fun i => if i = 1 then (g (x.1, x.2 0)).2 else x.2 (i - 1))

def retreat (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) (x : E × (ℤ → ℝ)) :
    E × (ℤ → ℝ) :=
  ((g.symm (x.1, x.2 1)).1,
    fun i => if i = 0 then (g.symm (x.1, x.2 1)).2 else x.2 (i + 1))

theorem retreat_advance (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ))
    (x : E × (ℤ → ℝ)) : retreat g (advance g x) = x := by
  apply Prod.ext
  · simp [retreat, advance]
  · funext i
    by_cases h : i = 0
    · subst i
      simp [retreat, advance]
    · have h' : i + 1 ≠ 1 := by omega
      simp [retreat, advance, h, h']

theorem advance_retreat (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ))
    (x : E × (ℤ → ℝ)) : advance g (retreat g x) = x := by
  apply Prod.ext
  · simp [advance, retreat]
  · funext i
    by_cases h : i = 1
    · subst i
      simp [advance, retreat]
    · have h' : i - 1 ≠ 0 := by omega
      simp [advance, retreat, h, h']

def dilation (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) :
    (E × (ℤ → ℝ)) ≃ₗ[ℝ] (E × (ℤ → ℝ)) where
  toFun := advance g
  invFun := retreat g
  left_inv := retreat_advance g
  right_inv := advance_retreat g
  map_add' := by
    intro x y
    have ha : g ((x + y).1, (x + y).2 0) =
        g (x.1, x.2 0) + g (y.1, y.2 0) :=
      map_add g (x.1, x.2 0) (y.1, y.2 0)
    unfold advance
    rw [ha]
    apply Prod.ext
    · rfl
    · funext i
      by_cases h : i = 1 <;> simp [h]
  map_smul' := by
    intro c x
    have hs : g ((c • x).1, (c • x).2 0) = c • g (x.1, x.2 0) :=
      map_smul g c (x.1, x.2 0)
    unfold advance
    rw [hs]
    apply Prod.ext
    · rfl
    · funext i
      by_cases h : i = 1 <;> simp [h]

def clean (x : E × (ℤ → ℝ)) : Prop :=
  ∀ i : ℤ, i ≤ 0 → x.2 i = 0

def compression (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) : E → E :=
  fun x => (g (x, 0)).1

theorem clean_dilation (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ))
    {x : E × (ℤ → ℝ)} (hx : clean x) : clean (dilation g x) := by
  intro i hi
  change (if i = 1 then (g (x.1, x.2 0)).2 else x.2 (i - 1)) = 0
  rw [if_neg (show i ≠ 1 by omega)]
  exact hx (i - 1) (by omega)

theorem clean_pow (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ))
    {x : E × (ℤ → ℝ)} (hx : clean x) (n : ℕ) :
    clean ((dilation g ^ n) x) := by
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih =>
    rw [pow_succ']
    exact clean_dilation g ih

theorem compress_clean_pow (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ))
    {x : E × (ℤ → ℝ)} (hx : clean x) (n : ℕ) :
    ((dilation g ^ n) x).1 = (compression g)^[n] x.1 := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change (g (((dilation g ^ n) x).1, ((dilation g ^ n) x).2 0)).1 =
      compression g ((compression g)^[n] x.1)
    rw [clean_pow g hx n 0 (le_refl 0), ih]
    rfl

theorem compress_pow (g : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) (x : E) (n : ℕ) :
    ((dilation g ^ n) (x, 0)).1 = (compression g)^[n] x :=
  compress_clean_pow g (x := (x, 0)) (by intro i _; rfl) n

#print axioms advance
#print axioms retreat
#print axioms retreat_advance
#print axioms advance_retreat
#print axioms dilation
#print axioms clean
#print axioms compression
#print axioms clean_dilation
#print axioms clean_pow
#print axioms compress_clean_pow
#print axioms compress_pow

end Paper44.Bilateral

end
end

/- PhaseLink -/
section
namespace Paper44.PhaseLink

noncomputable section

def rot (t : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.cos t : ℂ) * v.1 - (Real.sin t : ℂ) * v.2,
   (Real.sin t : ℂ) * v.1 + (Real.cos t : ℂ) * v.2)

def lift (t : ℝ) (z : ℂ) (v : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  ((rot t (v.1, v.2.1)).1, (rot t (v.1, v.2.1)).2, z * v.2.2)

theorem rot_zero (v : ℂ × ℂ) : rot 0 v = v := by
  rcases v with ⟨x, y⟩
  simp [rot]

theorem rot_add (s t : ℝ) (v : ℂ × ℂ) :
    rot s (rot t v) = rot (s + t) v := by
  apply Prod.ext <;>
    simp only [rot, Real.cos_add, Real.sin_add, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul] <;>
    ring

theorem lift_plane (t : ℝ) (z x y : ℂ) :
    lift t z (x, y, 0) =
      ((rot t (x, y)).1, (rot t (x, y)).2, 0) := by
  simp [lift]

theorem lift_pow_plane (t : ℝ) (z x y : ℂ) (m : ℕ) :
    (lift t z)^[m] (x, y, 0) =
      ((rot ((m : ℝ) * t) (x, y)).1,
       (rot ((m : ℝ) * t) (x, y)).2, 0) := by
  induction m with
  | zero => simp [rot_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, lift_plane]
    have h : ((↑(m + 1) : ℝ) * t) = t + (m : ℝ) * t := by
      push_cast
      ring
    rw [h]
    simp only [Prod.mk.eta, rot_add]

theorem ramified_even (t : ℝ) (z x y : ℂ) (m r : ℕ) :
    (Paper44.Energy.w z)^[2 * r] ((lift t z)^[m] (x, y, 0)) =
      ((Real.cos ((m : ℝ) * t) : ℂ) * x -
         (Real.sin ((m : ℝ) * t) : ℂ) * y,
       z ^ r * ((Real.sin ((m : ℝ) * t) : ℂ) * x +
         (Real.cos ((m : ℝ) * t) : ℂ) * y), 0) := by
  rw [lift_pow_plane, Paper44.Energy.w_pow_even]
  rfl

theorem ramified_odd (t : ℝ) (z x y : ℂ) (m r : ℕ) :
    (Paper44.Energy.w z)^[2 * r + 1] ((lift t z)^[m] (x, y, 0)) =
      (-((Real.cos ((m : ℝ) * t) : ℂ) * x -
         (Real.sin ((m : ℝ) * t) : ℂ) * y), 0,
       z ^ (r + 1) * ((Real.sin ((m : ℝ) * t) : ℂ) * x +
         (Real.cos ((m : ℝ) * t) : ℂ) * y)) := by
  rw [lift_pow_plane, Paper44.Energy.w_pow_odd]
  rfl

def unitRow (t : ℝ) (m : ℕ) (i : Fin 2) : ℂ :=
  if i = 0 then (Real.sin ((m : ℝ) * t) : ℂ)
  else (Real.cos ((m : ℝ) * t) : ℂ)

theorem unitRow_apply (t : ℝ) (m : ℕ) (x y : ℂ) :
    unitRow t m 0 * x + unitRow t m 1 * y =
      (rot ((m : ℝ) * t) (x, y)).2 := by
  simp [unitRow, rot]

theorem unitRow_norm_sq (t : ℝ) (m : ℕ) :
    ‖unitRow t m 0‖ ^ 2 + ‖unitRow t m 1‖ ^ 2 = (1 : ℝ) := by
  simp only [unitRow, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact
    Real.sin_sq_add_cos_sq ((m : ℝ) * t)

theorem unitRow_sum_norm_sq (t : ℝ) (m : ℕ) :
    (∑ i : Fin 2, ‖unitRow t m i‖ ^ 2) = (1 : ℝ) := by
  rw [Fin.sum_univ_two]
  exact unitRow_norm_sq t m

theorem unitRow_norm (t : ℝ) (m : ℕ) :
    Real.sqrt (∑ i : Fin 2, ‖unitRow t m i‖ ^ 2) = 1 := by
  rw [unitRow_sum_norm_sq, Real.sqrt_one]

theorem ramified_even_row (t : ℝ) (z x y : ℂ) (m r : ℕ) :
    ((Paper44.Energy.w z)^[2 * r] ((lift t z)^[m] (x, y, 0))).2.1 =
      z ^ r * (unitRow t m 0 * x + unitRow t m 1 * y) := by
  rw [ramified_even, unitRow_apply]
  rfl

theorem ramified_odd_row (t : ℝ) (z x y : ℂ) (m r : ℕ) :
    ((Paper44.Energy.w z)^[2 * r + 1] ((lift t z)^[m] (x, y, 0))).2.2 =
      z ^ (r + 1) * (unitRow t m 0 * x + unitRow t m 1 * y) := by
  rw [ramified_odd, unitRow_apply]
  rfl

#print axioms rot_zero
#print axioms rot_add
#print axioms lift_plane
#print axioms lift_pow_plane
#print axioms ramified_even
#print axioms ramified_odd
#print axioms unitRow_apply
#print axioms unitRow_norm_sq
#print axioms unitRow_sum_norm_sq
#print axioms unitRow_norm
#print axioms ramified_even_row
#print axioms ramified_odd_row

end

end Paper44.PhaseLink
end

/- Partition -/
section
namespace Paper44.Partition

noncomputable section

open Finset

def a : ℝ := Real.log 4

def m (k : ℕ) : ℕ := ⌈a * (k : ℝ) ^ 2⌉₊

def scaled (k p : ℕ) : ℝ :=
  (k : ℝ) * (Real.log (p : ℝ) - (k : ℝ) * a)

def idx (k p : ℕ) : ℕ :=
  min (m k - 1) ⌊scaled k p⌋₊

theorem a_pos : 0 < a :=
  Real.log_pos (by norm_num)

theorem m_pos {k : ℕ} (hk : 4 ≤ k) : 0 < m k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha := a_pos
  have h : 0 < a * (k : ℝ) ^ 2 := by positivity
  have hc : a * (k : ℝ) ^ 2 ≤ (m k : ℝ) := Nat.le_ceil _
  have ht : (0 : ℝ) < (m k : ℝ) := lt_of_lt_of_le h hc
  exact_mod_cast ht

theorem m_bound (k : ℕ) : (m k : ℝ) ≤ a * (k : ℝ) ^ 2 + 1 := by
  have ha := a_pos
  unfold m
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem idx_lt {k : ℕ} (hk : 4 ≤ k) (p : ℕ) : idx k p < m k := by
  have hm := m_pos hk
  unfold idx
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)

theorem log_bounds {k p : ℕ} (hl : 4 ^ k ≤ p) (hu : p ≤ 16 ^ k) :
    (k : ℝ) * a ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ 2 * (k : ℝ) * a := by
  have hl' : (4 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hl
  have hu' : (p : ℝ) ≤ (16 : ℝ) ^ k := by exact_mod_cast hu
  have hp : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hl'
  have h₁ := Real.log_le_log (by positivity) hl'
  have h₂ := Real.log_le_log hp hu'
  have h16 : Real.log 16 = 2 * a := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    norm_num [a]
  rw [Real.log_pow] at h₁
  rw [Real.log_pow, h16] at h₂
  exact ⟨h₁, by linarith⟩

theorem bin_endpoints {k p : ℕ} (hk : 4 ≤ k)
    (hl : 4 ^ k ≤ p) (hu : p ≤ 16 ^ k) :
    idx k p < m k ∧
    (k : ℝ) * a + (idx k p : ℝ) / k ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ (k : ℝ) * a + ((idx k p : ℝ) + 1) / k ∧
    (idx k p + 1 < m k →
      Real.log (p : ℝ) < (k : ℝ) * a + ((idx k p : ℝ) + 1) / k) ∧
    (idx k p + 1 = m k → Real.log (p : ℝ) ≤ 2 * (k : ℝ) * a) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨hlo, hhi⟩ := log_bounds hl hu
  have hi := idx_lt hk p
  have hx : 0 ≤ scaled k p := mul_nonneg hk'.le (sub_nonneg.mpr hlo)
  have hfloor : idx k p ≤ ⌊scaled k p⌋₊ := min_le_right _ _
  have hleft : (idx k p : ℝ) ≤ scaled k p :=
    le_trans (by exact_mod_cast hfloor) (Nat.floor_le hx)
  have hstrict : idx k p + 1 < m k →
      scaled k p < (idx k p : ℝ) + 1 := by
    intro hj
    have he : idx k p = ⌊scaled k p⌋₊ := by
      unfold idx at hj ⊢
      omega
    rw [he]
    exact Nat.lt_floor_add_one _
  have hright : scaled k p ≤ (idx k p : ℝ) + 1 := by
    by_cases hj : idx k p + 1 < m k
    · exact (hstrict hj).le
    · have he : m k = idx k p + 1 := by omega
      have hc : a * (k : ℝ) ^ 2 ≤ (m k : ℝ) := Nat.le_ceil _
      rw [he, Nat.cast_add, Nat.cast_one] at hc
      apply le_trans _ hc
      unfold scaled
      nlinarith [mul_le_mul_of_nonneg_left hhi hk'.le]
  refine ⟨hi, ?_, ?_, ?_, fun _ => hhi⟩
  · have h : (idx k p : ℝ) / k ≤ Real.log (p : ℝ) - (k : ℝ) * a :=
      (div_le_iff₀ hk').mpr (by unfold scaled at hleft; nlinarith)
    linarith
  · have h : Real.log (p : ℝ) - (k : ℝ) * a ≤ ((idx k p : ℝ) + 1) / k :=
      (le_div_iff₀ hk').mpr (by unfold scaled at hright; nlinarith)
    linarith
  · intro hj
    have hs := hstrict hj
    have h : Real.log (p : ℝ) - (k : ℝ) * a < ((idx k p : ℝ) + 1) / k :=
      (lt_div_iff₀ hk').mpr (by unfold scaled at hs; nlinarith)
    linarith

theorem sum_bins {A : Type*} [AddCommMonoid A] {k : ℕ} (hk : 4 ≤ k)
    (s : Finset ℕ) (f : ℕ → A) :
    (∑ j ∈ range (m k), ∑ p ∈ s.filter (fun p => idx k p = j), f p) =
      ∑ p ∈ s, f p := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by simp [idx_lt hk p]

theorem prime_sum_bins {A : Type*} [AddCommMonoid A] {k : ℕ} (hk : 4 ≤ k)
    (f : ℕ → A) :
    let P := (Icc (4 ^ k) (16 ^ k)).filter Nat.Prime
    (∑ j ∈ range (m k), ∑ p ∈ P.filter (fun p => idx k p = j), f p) =
      ∑ p ∈ P, f p := by
  exact sum_bins hk _ f

#print axioms a_pos
#print axioms m_pos
#print axioms m_bound
#print axioms idx_lt
#print axioms log_bounds
#print axioms bin_endpoints
#print axioms sum_bins
#print axioms prime_sum_bins

end

end Paper44.Partition
end

/- Cell -/
section
namespace Paper44.Cell

open Paper44.Primes
open scoped BigOperators

noncomputable section

def Si (i : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => p % 3 = i)

def S1 (S : Finset ℕ) : Finset ℕ := Si 1 S

def S2 (S : Finset ℕ) : Finset ℕ := Si 2 S

def X (i : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  Weights.B (Si i S) g

def E (i : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  Weights.D (Si i S) g

def C (i : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  Weights.P (Si i S) g R207

variable (S : Finset ℕ) (g : ℕ → ℝ)

theorem good_Si (i : ℕ) (hS : ∀ p ∈ S, Good p) :
    ∀ p ∈ Si i S, Good p := by
  intro p hp
  exact hS p (Finset.mem_filter.mp hp).1

theorem mass_eq (hS : ∀ p ∈ S, Good p) :
    Weights.B S g = X 1 S g + X 2 S g := by
  exact Bridge.B_eq S g hS

theorem diagonal_eq (hS : ∀ p ∈ S, Good p) :
    Weights.D S g = E 1 S g + E 2 S g := by
  unfold E Weights.D Si
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rcases Primes.residue (hS p hp) with h | h <;> simp [h]

theorem E_nonneg (i : ℕ) : 0 ≤ E i S g := by
  unfold E Weights.D
  exact Finset.sum_nonneg (fun p _ => sq_nonneg (g p * b p))

theorem B1_zero (i : ℕ) (hi : i ≠ 1) :
    Bridge.B1 (Si i S) g = 0 := by
  unfold Bridge.B1
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpi, hp1⟩ := Finset.mem_filter.mp hp
  exact (hi ((Finset.mem_filter.mp hpi).2.symm.trans hp1)).elim

theorem B2_zero (i : ℕ) (hi : i ≠ 2) :
    Bridge.B2 (Si i S) g = 0 := by
  unfold Bridge.B2
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpi, hp2⟩ := Finset.mem_filter.mp hp
  exact (hi ((Finset.mem_filter.mp hpi).2.symm.trans hp2)).elim

theorem X_sq (i : ℕ) (hS : ∀ p ∈ S, Good p) :
    (X i S g) ^ 2 = C i S g + E i S g := by
  have h := good_Si S i hS
  unfold X C E
  rw [Bridge.B_eq (Si i S) g h, Bridge.twisted_eq (Si i S) g h]
  by_cases hi : i = 1
  · subst i
    rw [B2_zero S g 1 (by decide)]
    ring
  · rw [B1_zero S g i hi]
    ring

theorem X1_sq (hS : ∀ p ∈ S, Good p) :
    (X 1 S g) ^ 2 = C 1 S g + E 1 S g :=
  X_sq S g 1 hS

theorem X2_sq (hS : ∀ p ∈ S, Good p) :
    (X 2 S g) ^ 2 = C 2 S g + E 2 S g :=
  X_sq S g 2 hS

theorem pure_cell_eq (hS : ∀ p ∈ S, Good p) :
    Weights.P S g R92 =
      C 1 S g + C 2 S g + 2 * X 1 S g * X 2 S g := by
  rw [Bridge.pure_eq S g hS, diagonal_eq S g hS]
  change (X 1 S g + X 2 S g) ^ 2 - (E 1 S g + E 2 S g) = _
  calc
    _ = (X 1 S g) ^ 2 + (X 2 S g) ^ 2 -
        (E 1 S g + E 2 S g) + 2 * X 1 S g * X 2 S g := by ring
    _ = _ := by
      rw [X1_sq S g hS, X2_sq S g hS]
      ring

#print axioms good_Si
#print axioms mass_eq
#print axioms diagonal_eq
#print axioms E_nonneg
#print axioms B1_zero
#print axioms B2_zero
#print axioms X_sq
#print axioms X1_sq
#print axioms X2_sq
#print axioms pure_cell_eq

end

end Paper44.Cell
end

/- NumberRows -/
section
namespace Paper44.NumberRows

open Finset
open Paper44.Primes

noncomputable section

def split (S : Finset ℕ) (r : ℕ) : ℕ :=
  (S.filter fun p => p % 3 = r ∧ b p = 2).card

def turn (S : Finset ℕ) (r : ℕ) : ℕ :=
  (S.filter fun p => p % 3 = r ∧ b p = -1).card

def B (S : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ p ∈ S, if p % 3 = r then b p else 0

def D (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (b p) ^ 2

theorem channel (S : Finset ℕ) (hS : ∀ p ∈ S, Good p) (r : ℕ) :
    B S r = 2 * (split S r : ℝ) - (turn S r : ℝ) := by
  classical
  unfold B split turn
  calc
    _ = ∑ p ∈ S, ((if p % 3 = r ∧ b p = 2 then (2 : ℝ) else 0) -
        (if p % 3 = r ∧ b p = -1 then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain hg := hS p hp
      rcases PaintLaws.Products23.prime_cases hg.1 hg.2.2 with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        by_cases hr : p % 3 = r <;> norm_num [b, h, hr]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem channel_sq (S : Finset ℕ) (hS : ∀ p ∈ S, Good p) (r : ℕ) :
    (∑ p ∈ S, if p % 3 = r then (b p) ^ 2 else (0 : ℝ)) =
      4 * (split S r : ℝ) + (turn S r : ℝ) := by
  classical
  unfold split turn
  calc
    _ = ∑ p ∈ S, ((if p % 3 = r ∧ b p = 2 then (4 : ℝ) else 0) +
        (if p % 3 = r ∧ b p = -1 then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain hg := hS p hp
      rcases PaintLaws.Products23.prime_cases hg.1 hg.2.2 with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        by_cases hr : p % 3 = r <;> norm_num [b, h, hr]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem total_sq (S : Finset ℕ) (hS : ∀ p ∈ S, Good p) :
    D S = 4 * ((split S 1 : ℝ) + split S 2) + turn S 1 + turn S 2 := by
  unfold D
  calc
    _ = (∑ p ∈ S, if p % 3 = 1 then (b p) ^ 2 else (0 : ℝ)) +
        (∑ p ∈ S, if p % 3 = 2 then (b p) ^ 2 else (0 : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rcases residue (hS p hp) with h | h <;> norm_num [h]
    _ = _ := by rw [channel_sq S hS 1, channel_sq S hS 2]; ring

theorem four_counts (S : Finset ℕ) (hS : ∀ p ∈ S, Good p)
    (a b' c e : ℕ) (ha : split S 1 = a) (hb : split S 2 = b')
    (hc : turn S 1 = c) (he : turn S 2 = e) :
    B S 1 = 2 * (a : ℝ) - c ∧ B S 2 = 2 * (b' : ℝ) - e ∧
    D S = 4 * ((a : ℝ) + b') + c + e := by
  rw [channel S hS 1, channel S hS 2, total_sq S hS, ha, hb, hc, he]
  exact ⟨rfl, rfl, rfl⟩

def raw (x y d : ℤ) : ℤ := (x + y) ^ 2 - d
def same (x y d : ℤ) : ℤ := x ^ 2 + y ^ 2 - d
def doubled (x y : ℤ) : ℤ := -2 * x * y

theorem decomposition (x y d : ℤ) :
    raw x y d = same x y d - doubled x y := by
  unfold raw same doubled
  ring

theorem summary_630651 (x y d : ℤ)
    (hx : x = -137) (hy : y = 169) (hd : d = 45868) :
    raw x y d = -44844 ∧ same x y d = 1462 ∧ doubled x y = 46306 := by
  norm_num [raw, same, doubled, hx, hy, hd]

theorem power23_cutoff (k : ℕ) :
    (0 < k ∧ 23 ^ k ≤ (2 : ℕ) ^ 20) ↔ k ∈ Finset.Icc 1 4 := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨hk, h⟩
    by_contra hn
    have h5 : 5 ≤ k := by omega
    have hl : (23 : ℕ) ^ 5 ≤ 23 ^ k :=
      pow_le_pow_right₀ (by norm_num) h5
    norm_num at hl h
    omega
  · rintro ⟨hk, hu⟩
    exact ⟨hk, (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 23) hu).trans
      (by norm_num)⟩

theorem power23_values :
    (Finset.Icc 1 4).image (fun k : ℕ => (23 : ℕ) ^ k) =
      {23, 529, 12167, 279841} ∧ (Finset.Icc 1 4 : Finset ℕ).card = 4 := by
  decide

#print axioms channel
#print axioms channel_sq
#print axioms total_sq
#print axioms four_counts
#print axioms decomposition
#print axioms summary_630651
#print axioms power23_cutoff
#print axioms power23_values

end

end Paper44.NumberRows
end

/- S3 -/
section
namespace Paper44.S3

noncomputable section

inductive E where
  | I | R | R2 | S | RS | R2S
  deriving DecidableEq

open E

instance : Fintype E where
  elems := {I, R, R2, S, RS, R2S}
  complete := by
    intro a
    cases a <;> simp

theorem univ_six :
    (Finset.univ : Finset E) = {I, R, R2, S, RS, R2S} := rfl

def rot : E → ℕ
  | I | S => 0
  | R | RS => 1
  | R2 | R2S => 2

def flip : E → Bool
  | I | R | R2 => false
  | S | RS | R2S => true

def encode (i : ℕ) (j : Bool) : E :=
  match i % 3 with
  | 0 => if j then S else I
  | 1 => if j then RS else R
  | _ => if j then R2S else R2

def product (a b : E) : E :=
  encode (rot a + (if flip a then 3 - rot b else rot b))
    (flip a != flip b)

def inverse : E → E
  | R => R2
  | R2 => R
  | a => a

instance : Group E where
  one := I
  mul := product
  inv := inverse
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  inv_mul_cancel := by intro a; cases a <;> rfl

def act (a : E) (x : Fin 3) : Fin 3 :=
  ⟨(rot a + (if flip a then 3 - x.val else x.val)) % 3,
    Nat.mod_lt _ (by decide)⟩

theorem act_one : ∀ x : Fin 3, act 1 x = x := by decide

theorem act_mul (a b : E) :
    ∀ x : Fin 3, act (a * b) x = act a (act b x) := by
  cases a <;> cases b <;> decide

def perm (a : E) : Equiv.Perm (Fin 3) where
  toFun := act a
  invFun := act a⁻¹
  left_inv := by
    intro x
    rw [← act_mul, inv_mul_cancel, act_one]
  right_inv := by
    intro x
    rw [← act_mul, mul_inv_cancel, act_one]

def rho : E →* Equiv.Perm (Fin 3) where
  toFun := perm
  map_one' := by apply Equiv.ext; exact act_one
  map_mul' := by intro a b; apply Equiv.ext; exact act_mul a b

theorem faithful : Function.Injective rho := by
  intro a b h
  have distinguish : act a 0 = act b 0 → act a 1 = act b 1 → a = b := by
    cases a <;> cases b <;> decide
  exact distinguish (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h)
    (congrArg (fun p : Equiv.Perm (Fin 3) => p 1) h)

theorem generated :
    ({1, rho R, rho R * rho R, rho S, rho R * rho S,
      (rho R * rho R) * rho S} : Finset (Equiv.Perm (Fin 3))) =
      Finset.univ := by
  have words : (Finset.univ : Finset E) =
      {1, R, R * R, S, R * S, (R * R) * S} := rfl
  have full : Finset.univ.image rho = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ faithful, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    decide
  rw [words] at full
  simpa only [Finset.image_insert, Finset.image_singleton,
    map_one, map_mul] using full

def conv (f g : E → ℝ) (x : E) : ℝ :=
  ∑ h : E, f h * g (h⁻¹ * x)

def coeff (f : E → ℝ) : Paper44.Group.Coeff :=
  (f I, f R, f R2, f S, f RS, f R2S)

theorem sum_six (f : E → ℝ) :
    (∑ h : E, f h) =
      f I + (f R + (f R2 + (f S + (f RS + f R2S)))) := by
  rw [univ_six]
  simp

theorem coeff_conv (f g : E → ℝ) :
    coeff (conv f g) = Paper44.Group.convolution (coeff f) (coeff g) := by
  simp only [coeff, conv, sum_six, Paper44.Group.convolution]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  all_goals ring!

#print axioms univ_six
#print axioms instGroupE
#print axioms act_one
#print axioms act_mul
#print axioms perm
#print axioms rho
#print axioms faithful
#print axioms generated
#print axioms sum_six
#print axioms coeff_conv

end

end Paper44.S3
end

/- Bound -/
section
namespace Paper44.Bound

open Filter Paper44.Charge Paper44.Limit Paper44.PrimeApply
open Paper44.Primes Paper44.Weights Paper44.Cell

noncomputable section

def primeBin (k j : ℕ) : Finset ℕ :=
  (primeSupport k).filter (fun p => Partition.idx k p = j)

theorem good_of_mem_primeBin {k j p : ℕ} (hk : 4 ≤ k)
    (hp : p ∈ primeBin k j) : Primes.Good p :=
  good_of_mem_primeSupport hk (Finset.mem_filter.mp hp).1

theorem prime_adverse_upper {F : Filter ℕ} (ω : ℝ)
    (hk : Tendsto (fun k : ℕ => k) F atTop)
    (hb :
      (let g := fun k => primeWeight k ω
       let x := fun k j => Cell.X 1 (primeBin k j) (g k)
       let y := fun k j => Cell.X 2 (primeBin k j) (g k)
       let c := fun k j => Cell.C 1 (primeBin k j) (g k)
       let q := fun k j => Cell.C 2 (primeBin k j) (g k)
       Upper F (fun k =>
         ∑ j ∈ (Finset.range (Partition.m k)).filter
             (fun j => x k j + y k j < 0),
           Weights.P (primeBin k j) (g k) R92) ∨
       Upper F (fun k =>
         ∑ j ∈ Finset.range (Partition.m k),
           (adverse (Z (x k j) (c k j) + Z (y k j) (q k j))) ^ 2))) :
    Upper F (fun k =>
      adverse (Weights.B (primeSupport k) (primeWeight k ω))) := by
  classical
  let s := fun k => Finset.range (Partition.m k)
  let g := fun k => primeWeight k ω
  let x := fun k j => Cell.X 1 (primeBin k j) (g k)
  let y := fun k j => Cell.X 2 (primeBin k j) (g k)
  let c := fun k j => Cell.C 1 (primeBin k j) (g k)
  let q := fun k j => Cell.C 2 (primeBin k j) (g k)
  let d := fun k j => Cell.E 1 (primeBin k j) (g k)
  let e := fun k j => Cell.E 2 (primeBin k j) (g k)
  have h4 : ∀ᶠ k in F, 4 ≤ k :=
    hk.eventually (eventually_ge_atTop 4)
  have hgood (k j : ℕ) (h : 4 ≤ k) :
      ∀ p ∈ primeBin k j, Primes.Good p :=
    fun _ hp => good_of_mem_primeBin h hp
  have hcard : ∀ᶠ k in F,
      ((s k).card : ℝ) ≤ Partition.a * (k : ℝ) ^ 2 + 1 := by
    filter_upwards with k
    simpa only [s, Finset.card_range] using Partition.m_bound k
  have hD : ∀ᶠ k in F,
      (∑ j ∈ s k, (d k j + e k j)) ≤
        (8 * (Real.log 16) ^ 2) * (k : ℝ) ^ 2 := by
    filter_upwards [h4] with k h
    calc
      _ = ∑ j ∈ s k, Weights.D (primeBin k j) (g k) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact (Cell.diagonal_eq (primeBin k j) (g k) (hgood k j h)).symm
      _ = ∑ p ∈ primeSupport k, (g k p * Primes.b p) ^ 2 := by
        exact Partition.sum_bins h (primeSupport k)
          (fun p => (g k p * Primes.b p) ^ 2)
      _ = ∑ p ∈ primeSupport k, (Primes.b p * primeWeight k ω p) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro p _
        exact congrArg (fun t : ℝ => t ^ 2) (mul_comm (g k p) (Primes.b p))
      _ ≤ _ := prime_spline_diagonal_le k h ω
  have hd : ∀ᶠ k in F, ∀ j ∈ s k, 0 ≤ d k j := by
    filter_upwards with k
    exact fun j _ => Cell.E_nonneg (primeBin k j) (g k) 1
  have he : ∀ᶠ k in F, ∀ j ∈ s k, 0 ≤ e k j := by
    filter_upwards with k
    exact fun j _ => Cell.E_nonneg (primeBin k j) (g k) 2
  have hx : ∀ᶠ k in F, ∀ j ∈ s k, (x k j) ^ 2 = c k j + d k j := by
    filter_upwards [h4] with k h
    exact fun j _ => Cell.X1_sq (primeBin k j) (g k) (hgood k j h)
  have hy : ∀ᶠ k in F, ∀ j ∈ s k, (y k j) ^ 2 = q k j + e k j := by
    filter_upwards [h4] with k h
    exact fun j _ => Cell.X2_sq (primeBin k j) (g k) (hgood k j h)
  have hupper : Upper F (fun k =>
      adverse (∑ j ∈ s k, (x k j + y k j))) := by
    refine Cofinal.adverse_sum_upper s x y c q d e
      (A := Partition.a) (C := 8 * (Real.log 16) ^ 2)
      hk Partition.a_pos.le (by positivity) hcard hD hd he hx hy ?_
    rcases hb with hactual | hproxy
    · left
      intro ε hε
      filter_upwards [h4, hactual ε hε] with k h hu
      refine le_trans (le_of_eq ?_) hu
      refine Finset.sum_congr rfl ?_
      intro j _
      exact (Cell.pure_cell_eq (primeBin k j) (g k) (hgood k j h)).symm
    · exact Or.inr hproxy
  have hmass : ∀ᶠ k in F,
      Weights.B (primeSupport k) (g k) =
        ∑ j ∈ s k, (x k j + y k j) := by
    filter_upwards [h4] with k h
    calc
      _ = ∑ j ∈ s k, Weights.B (primeBin k j) (g k) := by
        exact (Partition.sum_bins h (primeSupport k)
          (fun p => g k p * Primes.b p)).symm
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact Cell.mass_eq (primeBin k j) (g k) (hgood k j h)
  intro ε hε
  filter_upwards [hmass, hupper ε hε] with k hm hu
  change adverse (Weights.B (primeSupport k) (g k)) ≤ _
  rw [hm]
  exact hu

#print axioms good_of_mem_primeBin
#print axioms prime_adverse_upper

end

end Paper44.Bound
end

/- Physical -/
section
namespace Paper44.Physical

noncomputable section

open scoped BigOperators

def amp (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ) (θ : ℝ)
    (M : ℕ) (a : Fin 3 × Fin 2) (t : ℝ) : ℂ :=
  C a.1 a.2 +
    ∑ r ∈ Finset.range M,
      Complex.exp (Complex.I * (t : ℂ)) ^ (r + 1) *
        (if a.1 = 0 then 0
         else if a.1 = 1 then
           (g (2 * r + 2) : ℂ) * PhaseLink.unitRow θ (2 * r + 2) a.2
         else
           (g (2 * r + 1) : ℂ) * PhaseLink.unitRow θ (2 * r + 1) a.2)

theorem amp_eq_poly (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ) (θ : ℝ)
    (M : ℕ) (a : Fin 3 × Fin 2) (t : ℝ) :
    amp C g θ M a t =
      Paper44.Fourier.poly (M + 1)
        (Trace.coeff C g
          (fun r => PhaseLink.unitRow θ (2 * r + 1))
          (fun r => PhaseLink.unitRow θ (2 * r + 2)) a) t := by
  unfold amp Paper44.Fourier.poly
  rw [Finset.sum_range_succ']
  simp only [Trace.coeff, pow_zero, mul_one]
  rw [add_comm (C a.1 a.2)]
  apply congrArg (fun x : ℂ => x + C a.1 a.2)
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

theorem amp_parseval (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ)
    (θ : ℝ) (M : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ a : Fin 3 × Fin 2, ‖amp C g θ M a t‖ ^ 2) /
        (2 * Real.pi) =
      Trace.normSq C + ∑ m ∈ Finset.range (2 * M), g (m + 1) ^ 2 := by
  simp only [amp_eq_poly]
  exact Trace.aggregate_parseval C g
    (fun r => PhaseLink.unitRow θ (2 * r + 1))
    (fun r => PhaseLink.unitRow θ (2 * r + 2))
    (fun r => PhaseLink.unitRow_sum_norm_sq θ (2 * r + 1))
    (fun r => PhaseLink.unitRow_sum_norm_sq θ (2 * r + 2)) M

theorem amp_energy_independent (C : Fin 3 → Fin 2 → ℂ) (g : ℕ → ℝ)
    (θ φ : ℝ) (M : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ a : Fin 3 × Fin 2, ‖amp C g θ M a t‖ ^ 2) /
        (2 * Real.pi) =
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ∑ a : Fin 3 × Fin 2, ‖amp C g φ M a t‖ ^ 2) /
        (2 * Real.pi) := by
  rw [amp_parseval, amp_parseval]

def block (P : ℂ × ℂ → ℂ × ℂ) (z : ℂ)
    (w : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ :=
  (P w.1, z * w.2)

theorem block_iterate_zero_height (P : ℂ × ℂ → ℂ × ℂ)
    (z : ℂ) (p : ℂ × ℂ) (n : ℕ) :
    (block P z)^[n] (p, 0) = (P^[n] p, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [block, mul_zero]

theorem unramified_phase_independent (P : ℂ × ℂ → ℂ × ℂ)
    (z w : ℂ) (p : ℂ × ℂ) (n : ℕ) :
    (block P z)^[n] (p, 0) = (block P w)^[n] (p, 0) := by
  rw [block_iterate_zero_height, block_iterate_zero_height]

theorem unramified_rot_phase_independent (θ : ℝ)
    (z w x y : ℂ) (n : ℕ) :
    (block (PhaseLink.rot θ) z)^[n] ((x, y), 0) =
      (block (PhaseLink.rot θ) w)^[n] ((x, y), 0) := by
  exact unramified_phase_independent (PhaseLink.rot θ) z w (x, y) n

#print axioms Paper44.Physical.amp_eq_poly
#print axioms Paper44.Physical.amp_parseval
#print axioms Paper44.Physical.amp_energy_independent
#print axioms Paper44.Physical.block_iterate_zero_height
#print axioms Paper44.Physical.unramified_phase_independent
#print axioms Paper44.Physical.unramified_rot_phase_independent

end

end Paper44.Physical
end

/- Census -/
section
namespace Paper44.Census

theorem square_triple {R : Type*} [CommRing R] (a b c x : R)
    (hx : x ^ 3 = x + 1) :
    (a + b * x + c * x ^ 2) ^ 2 =
      (a ^ 2 + 2 * b * c) +
      (2 * a * b + 2 * b * c + c ^ 2) * x +
      (b ^ 2 + 2 * a * c + c ^ 2) * x ^ 2 := by
  have hx4 : x ^ 4 = x ^ 2 + x := by
    calc
      x ^ 4 = x ^ 3 * x := by ring
      _ = (x + 1) * x := by rw [hx]
      _ = x ^ 2 + x := by ring
  calc
    _ = a ^ 2 + 2 * a * b * x + (b ^ 2 + 2 * a * c) * x ^ 2 +
        2 * b * c * x ^ 3 + c ^ 2 * x ^ 4 := by ring
    _ = _ := by rw [hx4, hx]; ring

#print axioms square_triple

abbrev Triple := Nat × Nat × Nat

def squareMod (p : Nat) (t : Triple) : Triple :=
  let (a, b, c) := t
  let d := 2 * b * c
  let e := c * c
  ((a * a + d) % p, (2 * a * b + d + e) % p,
    (b * b + 2 * a * c + e) % p)

def frobeniusX (p : Nat) : Triple := Id.run do
  let mut t : Triple := (1, 0, 0)
  for i in [:21] do
    t := squareMod p t
    if (p >>> (20 - i)) % 2 == 1 then
      let (a, b, c) := t
      t := (c, (a + c) % p, b)
  return t

def composeSelf (p : Nat) (h : Triple) : Triple :=
  let (a, b, c) := h
  let (u, v, w) := squareMod p h
  ((a + b * a + c * u) % p, (b * b + c * v) % p,
    (b * c + c * w) % p)

def gcdRootCount (p : Nat) (h : Triple) : Nat := Id.run do
  let (a, d, c) := h
  let b := (d + p - 1) % p
  if c == 0 then
    if b == 0 then return if a == 0 then 3 else 0
    return if (a * b * b) % p == (a * a * a + b * b * b) % p then 1 else 0
  let u := (a * b + p - c * c % p) % p
  let v := (b * b + p - (a * c + c * c) % p) % p
  if v == 0 then return if u == 0 then 2 else 0
  return if (a * v * v + c * u * u) % p == (b * u * v) % p then 1 else 0

def primeSieve (n : Nat) : Array Bool := Id.run do
  let mut s := Array.replicate (n + 1) true
  s := s.set! 0 false
  if n > 0 then s := s.set! 1 false
  for i in [2:n + 1] do
    if i * i > n then break
    if s[i]! then
      for j in [i:n / i + 1] do
        s := s.set! (i * j) false
  return s

def checkCensus : IO Unit := do
  let m : Nat := 630651
  let bound : Nat := 1048576
  let s := primeSieve (2 * m)
  let mut sum1 : Int := 0
  let mut sum2 : Int := 0
  let mut diagonal : Nat := 0
  let mut rows : Array Nat := #[0, 0, 0, 0]
  for p in [2:2 * m + 1] do
    if !s[p]! then continue
    let h := frobeniusX p
    let roots : Nat :=
      if p == 23 then 2
      else if h == (0, 1, 0) then 3
      else if composeSelf p h == (0, 1, 0) then 1
      else 0
    let g := gcdRootCount p h
    if roots != g then
      throw (IO.userError s!"p={p}, Frobenius roots={roots}, gcd roots={g}")
    if m < p then
      let w : Int := Int.ofNat roots - 1
      if p % 3 == 1 then sum1 := sum1 + w
      if p % 3 == 2 then sum2 := sum2 + w
      diagonal := diagonal + w.natAbs * w.natAbs
    let mut q := p

    for _ in [:20] do
      if q > bound then break
      let idx : Nat :=
        if roots == 2 then 2
        else if roots == 0 then 0
        else if roots == 1 then 1
        else 3
      rows := rows.set! idx (rows[idx]! + 1)
      q := q * p

  if sum1 != -137 || sum2 != 169 || diagonal != 45868 then
    throw (IO.userError s!"Window mismatch {sum1}, {sum2}, {diagonal}")
  if rows != #[27412, 41206, 4, 13645] then
    throw (IO.userError s!"Prime-power mismatch {rows}")
  IO.println s!"PASS window (630651,1261302] sums={sum1},{sum2} diagonal={diagonal}"
  IO.println s!"PASS through 1048576 (turn,swap,ramified,split)={rows}"
  IO.println "PASS Frobenius and polynomial gcd root counts agree for every sieved prime"

#print axioms squareMod
#print axioms frobeniusX
#print axioms composeSelf
#print axioms gcdRootCount
#print axioms primeSieve
#print axioms checkCensus

#eval checkCensus
end Paper44.Census
end
