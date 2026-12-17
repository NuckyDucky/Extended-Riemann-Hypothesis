import DottieAngularDepthSix
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! The concrete absolute remainder allowance in depth-six.py. The finite
head uses the Gaussian coefficients and the two integrations by parts in
the folded theta integral. The tail comparison uses b_n ≤ n^3. -/

namespace GaussianAngular73.DottieOrbit.DepthSix.Mellin

open Complex Set
open scoped ComplexConjugate
noncomputable section

def conductor : ℕ := 26509772707289
def lambda : ℝ := Real.pi / Real.sqrt conductor
abbrev heightFloor : ℝ := 4500000000000

def representative (n j : ℕ) : ℂ :=
  let a := j+1
  let b := Nat.sqrt (n-a^2)
  if a^2+b^2 = n then
    (jacobiSym ((a:ℤ) + 11825711960877*(b:ℤ)) conductor : ℂ) *
      (⟨(a:ℝ),(b:ℝ)⟩:ℂ)^4
  else 0

def raw (n : ℕ) : ℂ := ∑ j ∈ Finset.range n, representative n j

private theorem symbol_norm (a : ℤ) : ‖(jacobiSym a conductor : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a conductor with h | h | h <;> rw [h] <;> norm_num

theorem representative_bound (n j : ℕ) : ‖representative n j‖ ≤ (n:ℝ)^2 := by
    unfold representative
    dsimp only
    split
    · rename_i h
      set z : ℂ := ⟨((j+1 : ℕ):ℝ), (Nat.sqrt (n-(j+1)^2):ℝ)⟩
      have hn : ‖z‖^2 = (n:ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change ((j+1 : ℕ):ℝ)*((j+1 : ℕ):ℝ) +
          (Nat.sqrt (n-(j+1)^2):ℝ)*(Nat.sqrt (n-(j+1)^2):ℝ) = (n:ℝ)
        simp only [← sq]
        exact_mod_cast h
      rw [norm_mul, norm_pow]
      change _ * ‖z‖^4 ≤ _
      rw [show 4=2*2 by decide, pow_mul, hn]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (symbol_norm _)
        (sq_nonneg (n:ℝ))
    · simp

theorem raw_bound (n : ℕ) : ‖raw n‖ ≤ (n:ℝ)^3 := by
  calc
    ‖raw n‖ ≤ ∑ j ∈ Finset.range n, ‖representative n j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, (n:ℝ)^2 := Finset.sum_le_sum fun j _ => representative_bound n j
    _ = _ := by simp; ring

theorem lambda_bounds : 0 < lambda ∧ lambda < 1/1000000 := by
  have hd : (4000000 : ℝ) < Real.sqrt (conductor : ℝ) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num [conductor])
  refine ⟨div_pos Real.pi_pos (by linarith), (div_lt_iff₀ (by linarith)).mpr ?_⟩
  linarith [Real.pi_lt_four]

/-- The two explicit endpoint terms of the integration by parts. -/
def headKernel (s : ℂ) (x : ℝ) : ℂ :=
  -(Real.exp (-x) : ℂ) * (1 + (x:ℂ)/(s+1)) / s

private theorem kernel_bound {s : ℂ} {x : ℝ}
    (ht : heightFloor ≤ |s.im|) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ‖headKernel s x‖ ≤ 2/heightFloor := by
  have h₀ := ht.trans (Complex.abs_im_le_norm s)
  have h₁ : heightFloor ≤ ‖s+1‖ := by
    exact ht.trans (by simpa only [Complex.add_im, Complex.one_im, add_zero] using
      Complex.abs_im_le_norm (s+1))
  have hp : 0 < ‖s+1‖ := lt_of_lt_of_le (by norm_num : 0 < heightFloor) h₁
  have hxq : ‖(x:ℂ)/(s+1)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, div_le_one hp]
    linarith
  have hsum := norm_add_le (1:ℂ) ((x:ℂ)/(s+1))
  rw [norm_one] at hsum
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold headKernel
  rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hb : Real.exp (-x) * ‖1+(x:ℂ)/(s+1)‖ ≤ 1*2 :=
    mul_le_mul he (by linarith) (norm_nonneg _) (by norm_num)
  apply (div_le_div_iff₀ (lt_of_lt_of_le (by norm_num : 0 < heightFloor) h₀)
    (by norm_num : 0 < heightFloor)).mpr
  linarith

def rootNumber : ℂ := (⟨-5045155,1027708⟩:ℂ)^4 / (conductor:ℂ)^2

private theorem rootNumber_norm : ‖rootNumber‖ = 1 := by
  have hd : ‖(⟨-5045155,1027708⟩:ℂ)‖^2 = (conductor:ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [conductor]
  unfold rootNumber
  rw [norm_div, norm_pow, norm_pow, show 4=2*2 by decide, pow_mul, hd]
  norm_num [conductor]

private theorem range_norm_bound {n : ℕ} (f : ℕ → ℂ) {C R : ℝ}
    (hf : ∀ j < n, ‖f j‖ ≤ C) (hR : n * C < R) :
    ‖∑ j ∈ Finset.range n, f j‖ < R := by
  refine (norm_sum_le _ _).trans_lt ?_
  refine (Finset.sum_le_sum (s := Finset.range n) (fun j hj => hf j (Finset.mem_range.mp hj))).trans_lt ?_
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hR

def head (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range 4096, let n := j+1
    raw n * headKernel (w+2) (lambda*n) +
      rootNumber * conj (raw n) * headKernel (3-w) (lambda*n)

set_option maxRecDepth 16384 in
theorem head_bound {w : ℂ} (hw : w ∈ Metric.closedBall center radius) :
    ‖head w‖ < 512 := by
  have ht := (disk_bounds hw).2.2.1
  have low : heightFloor ≤ |(w+2).im| := by
    simpa [abs_of_pos (show 0<w.im by linarith)] using ht.le
  have high : heightFloor ≤ |((3:ℂ)-w).im| := by
    simpa [abs_of_pos (show 0<w.im by linarith)] using ht.le
  have term (j : ℕ) (hj : j < 4096) :
      ‖raw (j+1) * headKernel (w+2) (lambda*(j+1:ℕ)) +
        rootNumber * conj (raw (j+1)) * headKernel (3-w) (lambda*(j+1:ℕ))‖ ≤
        2 * 4096^3 * (2/heightFloor) := by
    have hj' : ((j+1:ℕ):ℝ) ≤ 4096 := by exact_mod_cast Nat.succ_le_of_lt hj
    have hx : 0 ≤ lambda*((j+1:ℕ):ℝ) := mul_nonneg lambda_bounds.1.le (by positivity)
    have hx' : lambda*((j+1:ℕ):ℝ) ≤ 1 := by
      calc
        _ ≤ (1/1000000:ℝ)*4096 := mul_le_mul lambda_bounds.2.le hj' (by positivity) (by norm_num)
        _ ≤ _ := by norm_num
    have hr := (raw_bound (j+1)).trans (pow_le_pow_left₀ (by positivity) hj' 3)
    apply (norm_add_le _ _).trans
    simp only [norm_mul, rootNumber_norm, Complex.norm_conj, one_mul]
    have hA := mul_le_mul hr (kernel_bound low hx hx') (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4096^3)
    have hB := mul_le_mul hr (kernel_bound high hx hx') (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4096^3)
    linarith
  exact range_norm_bound (n := 4096)
    (fun j => let n := j+1
      raw n * headKernel (w+2) (lambda*n) +
        rootNumber * conj (raw n) * headKernel (3-w) (lambda*n))
    term (by norm_num)

/-- The 4097th summand of the absolute tail allowance already includes
this number, from the constant term after multiplying by n^3 on both halves. -/
def firstTailComponent : ℝ :=
  12 * Real.exp (-(lambda*4097)) / (heightFloor*lambda^3)

theorem first_tail_large : 1000000 < firstTailComponent := by
  have h := lambda_bounds
  have he := Real.add_one_le_exp (-(lambda*4097))
  have hc := pow_le_pow_left₀ h.1.le h.2.le 3
  unfold firstTailComponent
  apply (lt_div_iff₀ (mul_pos (by norm_num : 0 < heightFloor) (pow_pos h.1 3))).mpr
  norm_num at hc ⊢
  linarith

attribute [local irreducible] head

/-- A sign-free absolute estimate made this way encloses zero at all points
of the disk even after rotating to test the real sign of the uncompleted W. -/
theorem absolute_test_contains_zero {w u : ℂ} (hw : w ∈ Metric.closedBall center radius)
    (hu : ‖u‖ = 1) {allowance : ℝ} (ha : firstTailComponent ≤ allowance) :
    (u*head w).re-allowance < 0 ∧ 0 < (u*head w).re+allowance := by
  have ht := (Complex.abs_re_le_norm (u*head w))
  rw [norm_mul, hu, one_mul] at ht
  have h := abs_lt.mp (ht.trans_lt (head_bound hw))
  constructor <;> linarith [first_tail_large, h.1, h.2]

/-- The unweighted finite angular Dirichlet polynomial used in the interval
calculation. raw(n)/n² is the sum of the fourth angular marks at norm n. -/
def angularPolynomial (cutoff : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range cutoff, let n := j+1
    raw n / (n:ℂ)^2 * Complex.exp (-w * (Real.log (n:ℝ):ℂ))

attribute [local irreducible] angularPolynomial

/-- The polynomial estimate here is a premise. Its independent interval
calculation and its signed allowance are recorded in depth-six-intervals.json. -/
theorem two_units_of_signed_loss {F : ℂ → ℂ}
    (analytic : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0:ℝ) 1))
    (polynomial_floor : ∀ a, 2.05437 ≤ (angularPolynomial 262144 (point a)).re)
    (loss : ∀ a, -2 ≤ ((F-angularPolynomial 262144) (point a)).re) :
    ∀ w ∈ Metric.closedBall center radius, F w ≠ 0 :=
  uniform_loss_disk analytic polynomial_floor loss (by norm_num)

/-- A zero would force a one-sided deficit in the actual angular polynomial
comparison on every tail of the single prime's boundary orbit. -/
theorem zero_forces_polynomial_deficit {F : ℂ → ℂ}
    (analytic : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0:ℝ) 1))
    (polynomial_floor : ∀ a, 2.05437 ≤ (angularPolynomial 262144 (point a)).re)
    {w : ℂ} (hw : w ∈ Metric.closedBall center radius) (hzero : F w = 0)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N, ((F-angularPolynomial 262144) (point (primeMark^n))).re < ε-2.05437 := by
  obtain ⟨n, hn, hread⟩ := zero_forces_prime_read (axis := -I) analytic hw hzero N hε
  change -ε < (-I * F (point (primeMark^n))).im at hread
  simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
    Complex.neg_im, Complex.I_im, neg_one_mul, zero_add] at hread
  refine ⟨n, hn, ?_⟩
  simp only [Pi.sub_apply, Complex.sub_re]
  linarith only [hread, polynomial_floor (primeMark^n)]

#print axioms raw_bound
#print axioms lambda_bounds
#print axioms head_bound
#print axioms first_tail_large
#print axioms absolute_test_contains_zero
#print axioms two_units_of_signed_loss
#print axioms zero_forces_polynomial_deficit

end
end GaussianAngular73.DottieOrbit.DepthSix.Mellin
