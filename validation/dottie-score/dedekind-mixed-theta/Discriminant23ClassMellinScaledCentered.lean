import Discriminant23ClassMellinCentered
import RationalFoldedMellinTaylor

namespace FieldTarget

open Finset Complex Set

noncomputable section

def discriminant23ClassCombinationMellinDensity (b : ℝ) (N : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (u : ℂ) * discriminant23ClassCombinationPolynomial b N
    (Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp (u : ℂ)))

def scaledClassGaussNodes (P : ℕ) : Finset (ℕ × Fin 24) :=
  rationalFoldedNodeIndices 24 P

def scaledClassGaussNode (P : ℕ) (p : ℕ × Fin 24) : ℝ :=
  rationalFoldedNode gauss24Node 4 P p

/-- Taylor coefficient of the normalized composite quadrature with P panels. -/
def discriminant23ClassCombinationScaledTaylorCoeff (P : ℕ) (b : ℝ) (c : ℂ) (k : ℕ) : ℂ :=
  rationalFoldedMellinTaylorCoeff gauss24Node gauss24Weight
    (discriminant23ClassCombinationMellinDensity b 80) 4 P c k

theorem discriminant23_classCombinationScaledTaylorCoeff_eq_sum (P : ℕ)
    (b : ℝ) (c : ℂ) (k : ℕ) :
    discriminant23ClassCombinationScaledTaylorCoeff P b c k =
      ∑ p ∈ scaledClassGaussNodes P,
        let u := (scaledClassGaussNode P p : ℂ)
        ((gauss24Weight p.2 : ℝ) / (P : ℝ) : ℝ) * (u ^ k / (k.factorial : ℂ)) *
          Complex.exp u * discriminant23ClassCombinationPolynomial b 80
            (Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp u)) *
          (Complex.exp ((c - 1) * u) + (-1 : ℂ) ^ k * Complex.exp (-c * u)) := by
  rw [discriminant23ClassCombinationScaledTaylorCoeff, rationalFoldedMellinTaylorCoeff_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold scaledClassGaussNode discriminant23ClassCombinationMellinDensity
  dsimp only
  push_cast
  ring

theorem discriminant23_classCombinationScaledTaylorCoeff_thirtyTwo (b : ℝ) (c : ℂ) (k : ℕ) :
    discriminant23ClassCombinationScaledTaylorCoeff 32 b c k =
      discriminant23ClassCombinationTaylorCoeff b c k := by
  rw [discriminant23_classCombinationScaledTaylorCoeff_eq_sum,
    discriminant23_classCombinationTaylorCoeff_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hNode : scaledClassGaussNode 32 p = classGaussNode p := by
    unfold scaledClassGaussNode rationalFoldedNode classGaussNode
    norm_num
    ring
  rw [hNode]
  norm_num

theorem scaledClassGaussNode_mem {P : ℕ} (hP : 0 < P)
    (p : ℕ × Fin 24) (hp : p ∈ scaledClassGaussNodes P) :
    scaledClassGaussNode P p ∈ Icc (0 : ℝ) 4 :=
  rationalFoldedNode_mem hP (by norm_num) gauss24Node gauss24_node_abs_le p hp

/-- The Taylor remainder is independent of the number of panels and of the
imaginary part of the center. -/
theorem discriminant23_classCombination_scaled_taylor_error {P : ℕ} (hP : 0 < P)
    {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1)
    (n : ℕ) {r : ℝ} (hcut : 4 * r / (n + 1 : ℕ) ≤ 1 / 2) (hd : ‖d‖ ≤ r) :
    ‖discriminant23ClassCombinationScaledQuadrature b (c + d) P -
      ∑ k ∈ Finset.range n, discriminant23ClassCombinationScaledTaylorCoeff P b c k * d ^ k‖ ≤
      144 * (4 * r) ^ n / (n.factorial : ℝ) := by
  have hDensity (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 4) :
      ‖discriminant23ClassCombinationMellinDensity b 80 u‖ ≤ 12 :=
    discriminant23_classCombination_density_norm_le hb
      (by rw [Complex.ofReal_re]; linarith only [hu.1]) (by simp)
  have hRule : discriminant23ClassCombinationScaledQuadrature b (c + d) P =
      rationalFoldedMellinCompositeRule gauss24Node gauss24Weight
        (discriminant23ClassCombinationMellinDensity b 80) 4 P (c + d) := by
    unfold discriminant23ClassCombinationScaledQuadrature rationalFoldedMellinCompositeRule
    rw [show (4 : ℝ) / (2 * (P : ℝ)) = 2 / (P : ℝ) by ring]
    rfl
  have h := rationalFoldedMellin_taylor_error hP (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 12) gauss24Node gauss24Weight gauss24_node_abs_le
    gauss24_weight_abs_sum_le _ hDensity hlo hhi n hcut hd
  rw [hRule]
  simpa only [discriminant23ClassCombinationScaledTaylorCoeff,
    show (4 : ℝ) * 12 * 3 = 144 by norm_num] using h

theorem discriminant23_classCombination_scaled_reading_taylor_error
    {P : ℕ} (hP : 32 ≤ P) {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ}
    (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1) (hwlo : -1 / 4 ≤ (c + d).re)
    (hwhi : (c + d).re ≤ 5 / 4) (ht : |(c + d).im| ≤ (P : ℝ) - 2)
    (n : ℕ) {r : ℝ} (hcut : 4 * r / (n + 1 : ℕ) ≤ 1 / 2) (hd : ‖d‖ ≤ r) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range n, discriminant23ClassCombinationScaledTaylorCoeff P b c k * d ^ k‖ ≤
      2 / 10 ^ 26 + 144 * (4 * r) ^ n / (n.factorial : ℝ) := by
  have hQu := discriminant23_classCombination_quadrature_error_scaled hb hwlo hwhi hP ht
  have hTaylor := discriminant23_classCombination_scaled_taylor_error
    (show 0 < P by omega) hb hlo hhi n hcut hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hQu hTaylor)

#check @discriminant23_classCombination_scaled_reading_taylor_error
#print axioms discriminant23_classCombinationScaledTaylorCoeff_eq_sum
#print axioms discriminant23_classCombinationScaledTaylorCoeff_thirtyTwo
#print axioms scaledClassGaussNode_mem
#print axioms discriminant23_classCombination_scaled_taylor_error
#print axioms discriminant23_classCombination_scaled_reading_taylor_error

end
end FieldTarget
