import Mathlib

/-! The original integral marks on every permutation of the cubic fiber.
The common mass is commonNumerator/3, the variation is the sum of the
three absolute pairwise differences, taken BEFORE the prime summation. -/
namespace InnerMotion
open Finset
abbrev Perm3 := Equiv.Perm (Fin 3)

def marks : Fin 3 → Quaternion ℤ :=
  ![⟨0,1,-1,0⟩,⟨0,0,1,1⟩,⟨0,-1,0,-1⟩]

def jReading (g : Perm3) (t : Fin 3) : ℤ :=
  (-(marks (g t)*star (marks t))).imJ

def commonNumerator (g : Perm3) : ℤ :=
  |jReading g 0+jReading g 1+jReading g 2|

def variation (g : Perm3) : ℤ :=
  |jReading g 0-jReading g 1|+
  |jReading g 0-jReading g 2|+
  |jReading g 1-jReading g 2|

def trace (g : Perm3) : ℤ :=
  ((Finset.univ.filter (fun i : Fin 3 => g i = i)).card : ℤ)-1

def sign (g : Perm3) : ℤ :=
  (Equiv.Perm.sign g : ℤˣ)

def centeredCycle (g : Perm3) : ℤ := commonNumerator g-1

set_option maxRecDepth 8192 in
theorem table : ∀ g : Perm3,
    commonNumerator g = (if trace g = -1 then 3 else 0) ∧
    variation g = (if trace g = 0 then 4 else 0) ∧
    2*(-trace g) = 2*commonNumerator g+variation g-4 ∧
    variation g-2 = -2*sign g ∧
    centeredCycle g = sign g-trace g ∧
    |centeredCycle g| ≤ 2 ∧ |sign g|=1 := by
  decide +kernel

theorem local_reconstruction (g : Perm3) :
    -trace g = centeredCycle g-sign g := by
  linarith only [(table g).2.2.2.2.1]

theorem common_bound (g : Perm3) : |centeredCycle g| ≤ 2 :=
  (table g).2.2.2.2.2.1

theorem sign_abs (g : Perm3) : |sign g| = 1 :=
  (table g).2.2.2.2.2.2

noncomputable section

theorem weighted_reconstruction (S : Finset ℕ) (g : ℕ → Perm3) (w : ℕ → ℝ) :
    (∑ p ∈ S, w p * (-(trace (g p) : ℝ))) =
      (∑ p ∈ S, w p * (centeredCycle (g p) : ℝ)) -
      (∑ p ∈ S, w p * (sign (g p) : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have h : -(trace (g p) : ℝ) =
      (centeredCycle (g p) : ℝ)-(sign (g p) : ℝ) := by
    exact_mod_cast local_reconstruction (g p)
  rw [h,mul_sub]

theorem weighted_variation (S : Finset ℕ) (g : ℕ → Perm3) (w : ℕ → ℝ) :
    (∑ p ∈ S, w p * (variation (g p) : ℝ))-2*(∑ p ∈ S,w p) =
      -2*(∑ p ∈ S,w p * (sign (g p) : ℝ)) := by
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have h : (variation (g p) : ℝ)-2 = -2*(sign (g p) : ℝ) := by
    exact_mod_cast (table (g p)).2.2.2.1
  calc
    _ = w p*((variation (g p):ℝ)-2) := by ring
    _ = _ := by rw [h]; ring

end
end InnerMotion

#print axioms InnerMotion.table
#print axioms InnerMotion.local_reconstruction
#print axioms InnerMotion.common_bound
#print axioms InnerMotion.sign_abs
#print axioms InnerMotion.weighted_reconstruction
#print axioms InnerMotion.weighted_variation
