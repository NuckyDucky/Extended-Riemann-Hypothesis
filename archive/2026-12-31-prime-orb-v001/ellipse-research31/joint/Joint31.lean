import Sharp31
import Mass31
import Cube31
import Mixture31
import SignedDeletion31

/-! The actual ellipse application. All summation cutoffs are inclusive. -/
noncomputable section
namespace E31
open Finset FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product

theorem signed_at {n : ℕ} (hn : 1 ≤ n) : coeff true n = signed n := by
  rw [coeff_at _ (by omega : n ≠ 0)]
  simp [raw, diff, signed]

theorem periodic_actual : Box.PeriodicBound (coeff true) := by
  intro c Y hc hY h hp hw
  have h0 := sharp Y (by exact_mod_cast hY) c hc h hp hw
  rw [Nat.floor_natCast] at h0
  unfold Box.W
  exact le_trans (le_of_eq (congrArg norm (sum_congr rfl fun n hn => by
    rw [signed_at (mem_Icc.mp hn).1]))) h0

theorem sharp_actual : Deletion.Sharp (coeff true) :=
  fun c hc h hp hw N hN => periodic_actual c N hc hN h hp hw

theorem harmonic_actual (N : ℕ) : Box.H (coeff true) N ≤ 1 := by
  unfold Box.H
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (harmonic N)
  intro n hn
  rw [signed_at (mem_Icc.mp hn).1]

theorem inverse_harmonic {D : ℕ} (hd : 1 ≤ D) :
    Box.H u D ^ 3 ≤ (5401/2520 : ℝ)^2 *
      (1 + 6*Real.log D + 9/2*(Real.log D)^2) :=
  Box.explicit_cube u_nonneg mass_nonneg cube harmonic_actual
    (by norm_num : (0:ℝ) ≤ 5401/2520) Mass.harmonic_bound hd

theorem optimal_mixture (v w : ℕ) :
    (∀ n, (u^(v+w)) n ≤ (coeff false ^ v * coeff true ^ w) n) ↔ 2*w ≤ v :=
  ellipseCube.optimal Nat.prime_two turn_two.1 turn_two.2 v w

theorem deletion (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) {X : ℝ} (hx : 0 ≤ X) :
    ‖∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime (∏ p ∈ P, p)), (coeff true n : ℂ) * h n‖ ≤
      c * Real.sqrt X * ∏ p ∈ P, (1 + |coeff true p| / (Real.sqrt p * Nat.gcd c p)
        + |Eps.epsilon p| / ((p:ℝ) * Nat.gcd c (p^2))) := by
  refine (Deletion.signed_bound sharp_actual P hP hc hp hh ⌊X⌋₊).trans ?_
  have e : ∀ p ∈ P, coeff false p - 1 = Eps.epsilon p :=
    fun p hmem => Mass.determinant_eq (hP p hmem)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hx))
    (Nat.cast_nonneg _)) (le_of_eq (prod_congr rfl ?_)) ?_ (by positivity)
  · intro p hmem
    rw [e p hmem]
  · exact prod_nonneg fun _ _ => by positivity

def squarefree (n : ℕ) : ℝ := Box.q (invCoeff true) (coeff true) n

theorem sqrt_floor {X : ℝ} (hx : 1 ≤ X) :
    1 ≤ ⌊Real.sqrt X⌋₊ ∧ ⌊Real.sqrt X⌋₊^2 ≤ ⌊X⌋₊ ∧
      ⌊X⌋₊ < (⌊Real.sqrt X⌋₊+1)^2 := by
  have h0 : 0 ≤ X := by linarith
  have t := Real.sq_sqrt h0
  have hl := Nat.floor_le (Real.sqrt_nonneg X)
  have hu := Nat.lt_floor_add_one (Real.sqrt X)
  have hf : (0:ℝ) ≤ ↑⌊Real.sqrt X⌋₊ := by positivity
  refine ⟨Nat.le_floor ?_, Nat.le_floor ?_, (Nat.floor_lt h0).mpr ?_⟩ <;>
    push_cast <;> nlinarith [Real.sqrt_nonneg X]

theorem squarefree_reduced {X : ℝ} (hx : 1 ≤ X)
    {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖Box.W squarefree h ⌊X⌋₊‖ ≤ c * Real.sqrt X *
      ∑ d ∈ Icc 1 ⌊Real.sqrt X⌋₊, |invCoeff true d| / (d * (c.gcd (d^2) : ℝ)) := by
  obtain ⟨_,hl,hu⟩ := sqrt_floor hx
  refine (Box.W_q_reduced (invCoeff true) periodic_actual hc hl hu h hp hw).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by linarith))) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => by positivity)

theorem squarefree_bound {X : ℝ} (hx : 1 ≤ X)
    {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖Box.W squarefree h ⌊X⌋₊‖ ^ 3 ≤ (c * Real.sqrt X)^3 *
      ((5401/2520 : ℝ)^2 * (1 + 6*Real.log ⌊Real.sqrt X⌋₊ + 9/2*(Real.log ⌊Real.sqrt X⌋₊)^2)) := by
  obtain ⟨hd,hl,hu⟩ := sqrt_floor hx
  refine (Box.W_q_cube u_apply mass_nonneg cube harmonic_actual
    (by norm_num : (0:ℝ) ≤ 5401/2520) Mass.harmonic_bound periodic_actual hc hd hl hu h hp hw).trans ?_
  have hx' : (1:ℝ) ≤ ↑⌊Real.sqrt X⌋₊ := by exact_mod_cast hd
  have := Real.log_nonneg hx'
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hle := Nat.floor_le (by linarith : 0 ≤ X)
  gcongr

#print axioms signed_at
#print axioms periodic_actual
#print axioms sharp_actual
#print axioms harmonic_actual
#print axioms inverse_harmonic
#print axioms optimal_mixture
#print axioms deletion
#print axioms sqrt_floor
#print axioms squarefree_reduced
#print axioms squarefree_bound
end E31
