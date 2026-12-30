import LiuAveragePhase
import PrimeOrbQuaternionProduct29
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact reconstruction by half of the transverse quaternion probes. -/
noncomputable section
namespace FieldTarget.RotationRead
open Finset Real LiuAverage
open PrimeOrb.QuaternionScan
open FieldTarget.Spire (H)
open FieldTarget.Spire.Block (ink)
open FieldTarget.CylinderThesis.Triad (s s_pos)
set_option maxHeartbeats 780000

def countOnes (n r : ℕ) : ℕ := ∑ j ∈ range r, (n / 2^j) % 2

theorem ones_succ (n r : ℕ) :
    countOnes n (r+1) = countOnes (n/2) r + n%2 := by
  rw [countOnes, sum_range_succ', countOnes]
  simp only [pow_zero, Nat.div_one]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]

theorem ones_bounds {n r : ℕ} (hn : 0 < n) (hr : n < 2^r) :
    1 ≤ countOnes n r ∧ countOnes n r ≤ r := by
  induction r generalizing n with
  | zero => simp at hr; omega
  | succ r ih =>
    rw [ones_succ]
    rw [pow_succ] at hr
    by_cases h : n/2 = 0
    · rw [h, show countOnes 0 r = 0 by simp [countOnes]]
      omega
    · have := ih (show 0 < n/2 by omega) (by omega)
      omega

theorem prime_bit (p : Nat.Primes) (k j : ℕ) (hj : j < k) (hp : 2^k < p.val^2) :
    ((2^(k-j-1) : ℕ).centralBinom.factorization p.val : ℝ) =
      ((((2^k / p.val) / 2^j) % 2 : ℕ) : ℝ) := by
  have e : 2 * 2^(k-j-1) = (2:ℕ)^(k-j) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k-j)]
  have ht : 2 * 2^(k-j-1) < p.val^2 := by
    rw [e]
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le k j)).trans_lt hp
  have hd : (2:ℕ)^k / 2^j = 2^(k-j) := by
    calc
      _ = 2^(k-j) * 2^j / 2^j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
      _ = _ := Nat.mul_div_cancel _ (by positivity)
  rw [carry_eq p _ ht, carry, e, Nat.div_div_eq_div_mul, Nat.mul_comm p.val (2^j),
    ← Nat.div_div_eq_div_mul, hd]

def spin (x : ℝ) : H := ⟨cos x, sin x, 0, 0⟩

def transverse : H := ⟨0,0,1,0⟩

def squareNorm (u : H) : ℝ := u.re^2 + u.imI^2 + u.imJ^2 + u.imK^2

def probe (u : H) := squareNorm (u*transverse - transverse*u) / 4

theorem spin_mul (a b : ℝ) : spin (a+b) = spin a * spin b := by
  apply Quaternion.ext <;> simp [spin, cos_add, sin_add] <;> ring

theorem spin_unit (a : ℝ) : squareNorm (spin a) = 1 := by
  simp [squareNorm, spin, cos_sq_add_sin_sq]

theorem probe_spin (a : ℝ) : probe (spin a) = sin a ^ 2 := by
  simp [probe, squareNorm, spin, transverse]
  ring

def rotations (a : ℝ) (b : ℕ → ℕ) (L : List ℕ) : H :=
  (L.map fun j => spin (a * b j)).prod

theorem rotations_eq (a : ℝ) (b : ℕ → ℕ) (L : List ℕ) :
    rotations a b L = spin (a * ((L.map b).sum : ℕ)) := by
  induction L with
  | nil =>
    simp [rotations]
    apply Quaternion.ext <;> simp [spin]
  | cons j L ih =>
    change spin (a * b j) * rotations a b L = _
    rw [ih, ← spin_mul, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]

def phase (r t : ℕ) : ℝ := t * π / (r+1)

def mask (r t j : ℕ) : ℝ := sin (((j:ℝ)+1)*phase r t)^2

theorem word_mask (r n j : ℕ) :
    probe (rotations (((j:ℝ)+1)*π/(r+1)) (fun i => (n / 2^i)%2) (range r).toList) =
      mask r (countOnes n r) j := by
  rw [rotations_eq, probe_spin, Finset.sum_map_toList, mask, phase, countOnes]
  congr 2
  ring

private theorem cos_tel (x : ℝ) (n : ℕ) :
    2 * sin x * (∑ j ∈ range n, cos (2 * (((j:ℝ)+1)*x))) =
      sin ((2*n+1)*x) - sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    have h := sin_add (2 * (((n:ℝ)+1)*x)) x
    have g := sin_sub (2 * (((n:ℝ)+1)*x)) x
    rw [show (2*((n:ℝ)+1)+1)*x = 2 * (((n:ℝ)+1)*x) + x by ring,
      show (2*(n:ℝ)+1)*x = 2 * (((n:ℝ)+1)*x) - x by ring, h, g]
    ring

theorem sum_mask {t r : ℕ} (ht : 1 ≤ t) (hr : t ≤ r) :
    ∑ j ∈ range r, mask r t j = ((r:ℝ)+1)/2 := by
  have hs : 0 < sin (phase r t) := by
    apply sin_pos_of_pos_of_lt_pi
    · unfold phase
      positivity
    · unfold phase
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < r+1), mul_comm π]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (show t < r+1 by omega)) pi_pos
  have h := cos_tel (phase r t) r
  rw [show (2*(r:ℝ)+1)*phase r t = (t:ℝ)*(2*π)-phase r t by
    unfold phase; field_simp; ring, Real.sin_nat_mul_two_pi_sub] at h
  have hc : (∑ j ∈ range r, cos (2 * (((j:ℝ)+1)*phase r t))) = -1 := by
    apply mul_left_cancel₀ (show 2 * sin (phase r t) ≠ 0 by positivity)
    rw [h]
    ring
  simp_rw [mask, sin_sq_eq_half_sub]
  rw [sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hc, sum_const, card_range, nsmul_eq_mul]
  ring

theorem reflected {r j : ℕ} (t : ℕ) (hj : j < r) :
    mask r t (r-1-j) = mask r t j := by
  have h : (((r-1-j:ℕ):ℝ)+1)*phase r t = t*π-((j:ℝ)+1)*phase r t := by
    rw [Nat.cast_sub (by omega : j ≤ r-1), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    unfold phase
    field_simp
    ring
  rw [mask, mask, h, Real.sin_nat_mul_pi_sub, neg_sq, mul_pow, ← pow_mul,
    Nat.mul_comm t 2, pow_mul]
  norm_num

def halfSum (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range ((r+1)/2), f j) + ∑ j ∈ range (r/2), f j

theorem pair_freq (r : ℕ) (f : ℕ → ℝ) (hf : ∀ j < r, f (r-1-j) = f j) :
    halfSum r f = ∑ j ∈ range r, f j := by
  let a := (r+1)/2
  let b := r/2
  have h : r = a+b := by unfold a b; omega
  calc
    _ = (∑ j ∈ range a, f j) + ∑ j ∈ range b, f (a+j) := by
      unfold halfSum
      congr 1
      change (∑ j ∈ range b, f j) = _
      rw [← sum_range_reflect f b]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [← hf (a+j) (by omega), show r-1-(a+j) = b-1-j by omega]
    _ = _ := by rw [← sum_range_add, ← h]

def estimate (r : ℕ) (f : ℕ → ℝ) : ℝ := 2 * halfSum r f / (r+1)

theorem stable (r : ℕ) (f g : ℕ → ℝ) {e : ℝ} (he : 0 < e)
    (h : ∀ j < (r+1)/2, |f j - g j| ≤ e) :
    |estimate r f - estimate r g| < 2*e := by
  have small (n : ℕ) (hn : n ≤ (r+1)/2) :
      |(∑ j ∈ range n, f j) - ∑ j ∈ range n, g j| ≤ n * e := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range n) fun j hj => h j ((mem_range.mp hj).trans_le hn))
  have ha := small ((r+1)/2) le_rfl
  have hb := small (r/2) (by omega)
  have hc : |halfSum r f - halfSum r g| ≤ r * e := by
    unfold halfSum
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
    rw [← add_mul, ← Nat.cast_add, show (r+1)/2+r/2 = r by omega]
  rw [estimate, estimate, ← sub_div, ← mul_sub, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < r+1), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    div_lt_iff₀ (by positivity)]
  linarith

variable {ι : Type}

def responses (r : ℕ) (A : Finset ι) (t : ι → ℕ) (x : ι → ℝ) (j : ℕ) : ℝ :=
  ((orderedProduct (fun i => mask r (t i) j) x A.toList).coeff 2).imK / s

theorem measured (r : ℕ) (A : Finset ι) (t : ι → ℕ) (x : ι → ℝ) (j : ℕ) :
    responses r A t x j = ∑ i ∈ A, mask r (t i) j * x i := by
  rw [responses, (closed_finite (fun i => mask r (t i) j) x A).2.2]
  exact mul_div_cancel_left₀ _ s_pos.ne'

theorem recover (r : ℕ) (A : Finset ι) (t : ι → ℕ) (x : ι → ℝ)
    (ht : ∀ i ∈ A, 1 ≤ t i ∧ t i ≤ r) :
    estimate r (responses r A t x) = ∑ i ∈ A, x i := by
  have symm : ∀ j < r, responses r A t x (r-1-j) = responses r A t x j := by
    intro j hj
    rw [measured, measured]
    exact sum_congr rfl fun i _ => by rw [reflected _ hj]
  rw [estimate, pair_freq _ _ symm]
  simp_rw [measured]
  rw [sum_comm]
  have h : (∑ i ∈ A, ∑ j ∈ range r, mask r (t i) j * x i) =
      ((r:ℝ)+1)/2 * ∑ i ∈ A, x i := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_mul, sum_mask (ht i hi).1 (ht i hi).2]
  rw [h]
  field_simp

theorem prime_total (k r : ℕ) (A : Finset Nat.Primes) (x : Nat.Primes → ℝ)
    (ha : ∀ p ∈ A, p.val ≤ 2^k ∧ 2^k < 2^r * p.val) :
    estimate r (responses r A (fun p => countOnes (2^k / p.val) r) x) =
      ∑ p ∈ A, x p := by
  refine recover _ _ _ _ fun p hp => ones_bounds ?_ ?_
  · exact Nat.div_pos (ha p hp).1 p.property.pos
  · exact (Nat.div_lt_iff_lt_mul p.property.pos).mpr (ha p hp).2

end FieldTarget.RotationRead
end
#print axioms FieldTarget.RotationRead.ones_bounds
#print axioms FieldTarget.RotationRead.prime_bit
#print axioms FieldTarget.RotationRead.spin_unit
#print axioms FieldTarget.RotationRead.word_mask
#print axioms FieldTarget.RotationRead.sum_mask
#print axioms FieldTarget.RotationRead.stable
#print axioms FieldTarget.RotationRead.recover
#print axioms FieldTarget.RotationRead.prime_total
