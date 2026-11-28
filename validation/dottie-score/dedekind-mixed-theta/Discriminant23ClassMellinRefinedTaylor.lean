import Discriminant23ClassMellinRefined
import Discriminant23ClassMellinScaledCentered

namespace FieldTarget

open Finset Complex Set

noncomputable section

def discriminant23ClassCombinationRefinedTaylorCoeff (b : ℝ) (N : ℕ) (L : ℝ) (P : ℕ)
    (c : ℂ) (k : ℕ) : ℂ :=
  rationalFoldedMellinTaylorCoeff gauss24RefinedNode gauss24RefinedWeight
    (discriminant23ClassCombinationMellinDensity b N) L P c k

theorem discriminant23_classCombination_refined_taylor_error {P : ℕ} (hP : 0 < P)
    {b : ℝ} (hb : |b| ≤ 2) (N : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {c d : ℂ} (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1)
    (n : ℕ) {r : ℝ} (hcut : L * r / (n + 1 : ℕ) ≤ 1 / 2) (hd : ‖d‖ ≤ r) :
    ‖discriminant23ClassCombinationRefinedQuadrature b (c + d) N L P -
      ∑ k ∈ Finset.range n, discriminant23ClassCombinationRefinedTaylorCoeff b N L P c k * d ^ k‖ ≤
      L * discriminant23DensityCeiling N * 3 * (L * r) ^ n / (n.factorial : ℝ) := by
  have hDensity (u : ℝ) (_ : u ∈ Icc (0 : ℝ) L) :
      ‖discriminant23ClassCombinationMellinDensity b N u‖ ≤ discriminant23DensityCeiling N :=
    discriminant23_classCombination_density_norm_le_box hb (by simp) N
  exact rationalFoldedMellin_taylor_error hP hL
    (by unfold discriminant23DensityCeiling; positivity) gauss24RefinedNode gauss24RefinedWeight
    gauss24Refined_node_abs_le gauss24Refined_weight_abs_sum_le _ hDensity hlo hhi n hcut hd

def discriminant23Height58TaylorCenter : ℂ := ⟨3 / 4, 58⟩

def discriminant23Height58TaylorRadius : ℝ := 63 / 256

theorem discriminant23_height58_taylor_strip {d : ℂ}
    (hd : ‖d‖ ≤ discriminant23Height58TaylorRadius) :
    0 < (discriminant23Height58TaylorCenter + d).re ∧
    (discriminant23Height58TaylorCenter + d).re < 1 ∧
    |(discriminant23Height58TaylorCenter + d).im| ≤ 59 := by
  have hRe := abs_le.mp ((Complex.abs_re_le_norm d).trans hd)
  have hIm := (Complex.abs_im_le_norm d).trans hd
  rw [discriminant23Height58TaylorRadius] at hRe hIm
  simp only [discriminant23Height58TaylorCenter, Complex.add_re, Complex.add_im]
  refine ⟨by linarith only [hRe.1], by linarith only [hRe.2], ?_⟩
  exact (abs_add_le _ _).trans (by norm_num; linarith only [hIm])

def discriminant23Height58TaylorModel (b : ℝ) (d : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 48,
    discriminant23ClassCombinationRefinedTaylorCoeff b 128 5 128
      discriminant23Height58TaylorCenter k * d ^ k

theorem discriminant23_classCombination_taylor_error_height58 {b : ℝ} (hb : |b| ≤ 2)
    {d : ℂ} (hd : ‖d‖ ≤ discriminant23Height58TaylorRadius) :
    ‖discriminant23ClassCombinationReading b (discriminant23Height58TaylorCenter + d) -
      discriminant23Height58TaylorModel b d‖ ≤ 1 / 10 ^ 48 + 1 / 10 ^ 52 := by
  obtain ⟨hlo, hhi, hT⟩ := discriminant23_height58_taylor_strip hd
  have hQ := discriminant23_classCombination_refined_quadrature_error_height59 hb hlo.le hhi.le hT
  have hTaylor := discriminant23_classCombination_refined_taylor_error
    (P := 128) (by decide) hb 128 (L := 5) (by norm_num)
    (c := discriminant23Height58TaylorCenter)
    (by norm_num [discriminant23Height58TaylorCenter])
    (by norm_num [discriminant23Height58TaylorCenter])
    48 (by norm_num [discriminant23Height58TaylorRadius]) hd
  rw [discriminant23_density_ceiling_oneTwentyEight] at hTaylor
  have hTight :
      ‖discriminant23ClassCombinationRefinedQuadrature b
          (discriminant23Height58TaylorCenter + d) 128 5 128 -
        discriminant23Height58TaylorModel b d‖ ≤ 1 / 10 ^ 52 :=
    hTaylor.trans (by norm_num [discriminant23Height58TaylorRadius, Nat.factorial])
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hQ hTight)

#check @discriminant23_classCombination_taylor_error_height58
#print axioms discriminant23_classCombination_refined_taylor_error
#print axioms discriminant23_height58_taylor_strip
#print axioms discriminant23_classCombination_taylor_error_height58

end
end FieldTarget
