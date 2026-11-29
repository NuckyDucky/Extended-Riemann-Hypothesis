import RationalPanelQuadrature
import CenteredExponentialSum

namespace FieldTarget

open Finset Complex Set

noncomputable section

def rationalFoldedNodeIndices (m P : ℕ) : Finset (ℕ × Fin m) :=
  Finset.range P ×ˢ Finset.univ

def rationalFoldedNode {m : ℕ} (nodes : Fin m → ℚ) (L : ℝ) (P : ℕ)
    (p : ℕ × Fin m) : ℝ :=
  (L / (2 * (P : ℝ))) * (2 * (p.1 : ℝ) + 1 + (nodes p.2 : ℝ))

def rationalFoldedMellinCompositeRule {m : ℕ} (nodes weights : Fin m → ℚ)
    (density : ℝ → ℂ) (L : ℝ) (P : ℕ) (w : ℂ) : ℂ :=
  rationalCompositeRule nodes weights
    (fun u ↦ (Complex.exp ((w - 1) * (u : ℂ)) + Complex.exp (-w * (u : ℂ))) * density u)
    0 (L / (2 * (P : ℝ))) P / 2

private def rationalFoldedAmplitude {m : ℕ} (nodes weights : Fin m → ℚ)
    (density : ℝ → ℂ) (L : ℝ) (P : ℕ) (p : ℕ × Fin m) : ℂ :=
  ((weights p.2 : ℝ) * (L / (4 * (P : ℝ))) : ℝ) * density (rationalFoldedNode nodes L P p)

private def rationalFoldedPlus {m : ℕ} (nodes weights : Fin m → ℚ)
    (density : ℝ → ℂ) (L : ℝ) (P : ℕ) (c : ℂ) (p : ℕ × Fin m) : ℂ :=
  rationalFoldedAmplitude nodes weights density L P p *
    Complex.exp ((c - 1) * (rationalFoldedNode nodes L P p : ℂ))

private def rationalFoldedMinus {m : ℕ} (nodes weights : Fin m → ℚ)
    (density : ℝ → ℂ) (L : ℝ) (P : ℕ) (c : ℂ) (p : ℕ × Fin m) : ℂ :=
  rationalFoldedAmplitude nodes weights density L P p *
    Complex.exp (-c * (rationalFoldedNode nodes L P p : ℂ))

/-- The k-th coefficient of the folded Mellin quadrature in powers of w - c. -/
def rationalFoldedMellinTaylorCoeff {m : ℕ} (nodes weights : Fin m → ℚ)
    (density : ℝ → ℂ) (L : ℝ) (P : ℕ) (c : ℂ) (k : ℕ) : ℂ :=
  centeredExponentialSumCoeff (rationalFoldedNodeIndices m P) (rationalFoldedNode nodes L P)
    (rationalFoldedPlus nodes weights density L P c)
    (rationalFoldedMinus nodes weights density L P c) k

theorem rationalFoldedMellinTaylorCoeff_eq_sum {m : ℕ} (nodes weights : Fin m → ℚ)
    (density : ℝ → ℂ) (L : ℝ) (P : ℕ) (c : ℂ) (k : ℕ) :
    rationalFoldedMellinTaylorCoeff nodes weights density L P c k =
      ∑ p ∈ rationalFoldedNodeIndices m P,
        let u := rationalFoldedNode nodes L P p
        ((weights p.2 : ℝ) * (L / (4 * (P : ℝ))) : ℝ) * density u *
          ((u : ℂ) ^ k / (k.factorial : ℂ)) *
          (Complex.exp ((c - 1) * (u : ℂ)) + (-1 : ℂ) ^ k * Complex.exp (-c * (u : ℂ))) := by
  unfold rationalFoldedMellinTaylorCoeff centeredExponentialSumCoeff
  apply Finset.sum_congr rfl
  intro p _
  unfold rationalFoldedPlus rationalFoldedMinus rationalFoldedAmplitude
  dsimp only
  ring

private theorem rationalFolded_eq_centered {m : ℕ} (nodes weights : Fin m → ℚ)
    (density : ℝ → ℂ) (L : ℝ) (P : ℕ) (c d : ℂ) :
    rationalFoldedMellinCompositeRule nodes weights density L P (c + d) =
      centeredExponentialSum (rationalFoldedNodeIndices m P) (rationalFoldedNode nodes L P)
        (rationalFoldedPlus nodes weights density L P c)
        (rationalFoldedMinus nodes weights density L P c) d := by
  rw [rationalFoldedMellinCompositeRule, rationalCompositeRule, div_eq_mul_inv,
    Finset.sum_mul, centeredExponentialSum, rationalFoldedNodeIndices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  rw [rationalPanelRule, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let h := L / (2 * (P : ℝ))
  have hNode : (0 : ℝ) + (2 * (j : ℝ) + 1) * h + h * (nodes i : ℝ) =
      rationalFoldedNode nodes L P (j, i) := by
    dsimp only [h, rationalFoldedNode]
    ring
  rw [hNode]
  let u : ℂ := (rationalFoldedNode nodes L P (j, i) : ℝ)
  have hPlus : Complex.exp ((c + d - 1) * u) =
      Complex.exp ((c - 1) * u) * Complex.exp (u * d) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hMinus : Complex.exp (-(c + d) * u) =
      Complex.exp (-c * u) * Complex.exp (-(u * d)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold rationalFoldedPlus rationalFoldedMinus rationalFoldedAmplitude
  dsimp only [u] at hPlus hMinus
  rw [hPlus, hMinus]
  push_cast
  ring

theorem rationalFoldedNode_mem {m P : ℕ} (hP : 0 < P)
    {L : ℝ} (hL : 0 ≤ L) (nodes : Fin m → ℚ) (hNodes : ∀ i, |(nodes i : ℝ)| ≤ 1)
    (p : ℕ × Fin m) (hp : p ∈ rationalFoldedNodeIndices m P) :
    rationalFoldedNode nodes L P p ∈ Icc (0 : ℝ) L := by
  have hPanel : (p.1 : ℝ) + 1 ≤ (P : ℝ) := by
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    exact_mod_cast (show p.1 + 1 ≤ P by omega)
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hWidth : 0 ≤ L / (2 * (P : ℝ)) := by positivity
  have hNode := abs_le.mp (hNodes p.2)
  have hj : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  refine ⟨mul_nonneg hWidth (by linarith only [hNode.1, hj]), ?_⟩
  calc
    rationalFoldedNode nodes L P p ≤ (L / (2 * (P : ℝ))) * (2 * (P : ℝ)) := by
      unfold rationalFoldedNode
      exact mul_le_mul_of_nonneg_left (by linarith only [hNode.2, hPanel]) hWidth
    _ = L := by field_simp

private theorem rationalFolded_node_mass_le {m P : ℕ} (hP : 0 < P)
    {L D : ℝ} (hL : 0 ≤ L) (nodes weights : Fin m → ℚ)
    (hNodes : ∀ i, |(nodes i : ℝ)| ≤ 1)
    (density : ℝ → ℂ) (hDensity : ∀ u ∈ Icc (0 : ℝ) L, ‖density u‖ ≤ D)
    {c : ℂ} (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1)
    (p : ℕ × Fin m) (hp : p ∈ rationalFoldedNodeIndices m P) :
    ‖rationalFoldedPlus nodes weights density L P c p‖ +
      ‖rationalFoldedMinus nodes weights density L P c p‖ ≤
      2 * D * (|(weights p.2 : ℝ)| * (L / (4 * (P : ℝ)))) := by
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hWidth : 0 ≤ L / (4 * (P : ℝ)) := by positivity
  let u := rationalFoldedNode nodes L P p
  have hu : u ∈ Icc (0 : ℝ) L := rationalFoldedNode_mem hP hL nodes hNodes p hp
  have hPhase (v : ℂ) (hv : v.re ≤ 0) : ‖Complex.exp (v * (u : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hv hu.1)
  have hp₁ := hPhase (c - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith only [hhi])
  have hp₂ := hPhase (-c) (by simp only [Complex.neg_re]; linarith only [hlo])
  let A := rationalFoldedAmplitude nodes weights density L P p
  have hMass : ‖A‖ ≤ |(weights p.2 : ℝ)| * (L / (4 * (P : ℝ))) * D := by
    unfold A rationalFoldedAmplitude
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hWidth]
    exact mul_le_mul_of_nonneg_left (hDensity u hu) (by positivity)
  unfold rationalFoldedPlus rationalFoldedMinus
  change ‖A * Complex.exp ((c - 1) * (u : ℂ))‖ + ‖A * Complex.exp (-c * (u : ℂ))‖ ≤ _
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖A‖ + ‖A‖ := add_le_add (mul_le_of_le_one_right (norm_nonneg _) hp₁)
      (mul_le_of_le_one_right (norm_nonneg _) hp₂)
    _ ≤ _ := by
      rw [show 2 * D * (|(weights p.2 : ℝ)| * (L / (4 * (P : ℝ)))) =
        2 * ((|(weights p.2 : ℝ)| * (L / (4 * (P : ℝ)))) * D) by ring]
      linarith only [hMass]

private theorem rationalFolded_mass_le {m P : ℕ} (hP : 0 < P)
    {L W D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (nodes weights : Fin m → ℚ)
    (hNodes : ∀ i, |(nodes i : ℝ)| ≤ 1) (hWeights : (∑ i, |(weights i : ℝ)|) ≤ W)
    (density : ℝ → ℂ) (hDensity : ∀ u ∈ Icc (0 : ℝ) L, ‖density u‖ ≤ D)
    {c : ℂ} (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1) :
    (∑ p ∈ rationalFoldedNodeIndices m P,
      (‖rationalFoldedPlus nodes weights density L P c p‖ +
       ‖rationalFoldedMinus nodes weights density L P c p‖)) ≤ L * D * W / 2 := by
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hPoint (p : ℕ × Fin m) (hp : p ∈ rationalFoldedNodeIndices m P) :
      ‖rationalFoldedPlus nodes weights density L P c p‖ +
        ‖rationalFoldedMinus nodes weights density L P c p‖ ≤
        |(weights p.2 : ℝ)| * (L * D / (2 * (P : ℝ))) := by
    exact (rationalFolded_node_mass_le hP hL nodes weights hNodes density hDensity hlo hhi p hp).trans_eq
      (by ring)
  calc
    _ ≤ ∑ p ∈ rationalFoldedNodeIndices m P, |(weights p.2 : ℝ)| * (L * D / (2 * (P : ℝ))) :=
      Finset.sum_le_sum hPoint
    _ = (P : ℝ) * ((∑ i : Fin m, |(weights i : ℝ)|) * (L * D / (2 * (P : ℝ)))) := by
      rw [rationalFoldedNodeIndices, Finset.sum_product, Finset.sum_mul]
      simp
    _ = (∑ i : Fin m, |(weights i : ℝ)|) * (L * D / 2) := by
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hWeights (by positivity)).trans_eq (by ring)

/-- The same folded exponential Taylor estimate works for every panel count,
cutoff, and retained density with a uniform bound on the real integration interval. -/
theorem rationalFoldedMellin_taylor_error {m P : ℕ} (hP : 0 < P)
    {L W D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (nodes weights : Fin m → ℚ)
    (hNodes : ∀ i, |(nodes i : ℝ)| ≤ 1) (hWeights : (∑ i, |(weights i : ℝ)|) ≤ W)
    (density : ℝ → ℂ) (hDensity : ∀ u ∈ Icc (0 : ℝ) L, ‖density u‖ ≤ D)
    {c d : ℂ} (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1)
    (n : ℕ) {r : ℝ} (hcut : L * r / (n + 1 : ℕ) ≤ 1 / 2) (hd : ‖d‖ ≤ r) :
    ‖rationalFoldedMellinCompositeRule nodes weights density L P (c + d) -
      ∑ k ∈ Finset.range n, rationalFoldedMellinTaylorCoeff nodes weights density L P c k * d ^ k‖ ≤
      L * D * W * (L * r) ^ n / (n.factorial : ℝ) := by
  have hU (p : ℕ × Fin m) (hp : p ∈ rationalFoldedNodeIndices m P) :
      |rationalFoldedNode nodes L P p| ≤ L := by
    obtain ⟨hu, hu'⟩ := rationalFoldedNode_mem hP hL nodes hNodes p hp
    rwa [abs_of_nonneg hu]
  have h := centeredExponentialSum_error_le (rationalFoldedNodeIndices m P)
    (rationalFoldedNode nodes L P) (rationalFoldedPlus nodes weights density L P c)
    (rationalFoldedMinus nodes weights density L P c) hL hU
    (rationalFolded_mass_le hP hL hD nodes weights hNodes hWeights density hDensity hlo hhi)
    n hcut hd
  rw [rationalFolded_eq_centered]
  exact h.trans_eq (by ring)

/-- Positive quadrature weights let the actual degree-n moment control the tail. -/
theorem rationalFoldedMellin_taylor_error_of_moment {m P : ℕ} (hP : 0 < P)
    {L D : ℝ} (hL : 0 ≤ L) (nodes weights : Fin m → ℚ)
    (hNodes : ∀ i, |(nodes i : ℝ)| ≤ 1) (hWeights : ∀ i, 0 ≤ (weights i : ℝ))
    (density : ℝ → ℂ) (hDensity : ∀ u ∈ Icc (0 : ℝ) L, ‖density u‖ ≤ D)
    {c d : ℂ} (hlo : 0 ≤ c.re) (hhi : c.re ≤ 1)
    (n : ℕ) {r q : ℝ} (hcut : L * r / (n + 1 : ℕ) ≤ q) (hq : q ≤ 1 / 2)
    (hd : ‖d‖ ≤ r)
    (hMoment : (∑ p ∈ rationalFoldedNodeIndices m P, (weights p.2 : ℝ) * (L / (4 * (P : ℝ))) *
      (rationalFoldedNode nodes L P p ^ n / (n.factorial : ℝ))) =
      L ^ (n + 1) / (2 * ((n + 1).factorial : ℝ))) :
    ‖rationalFoldedMellinCompositeRule nodes weights density L P (c + d) -
      ∑ k ∈ Finset.range n, rationalFoldedMellinTaylorCoeff nodes weights density L P c k * d ^ k‖ ≤
      D * (1 + 2 * q) * L * (L * r) ^ n / ((n + 1).factorial : ℝ) := by
  let S := rationalFoldedNodeIndices m P
  let u := rationalFoldedNode nodes L P
  let A := rationalFoldedPlus nodes weights density L P c
  let B := rationalFoldedMinus nodes weights density L P c
  have hU (p : ℕ × Fin m) (hp : p ∈ S) : |u p| ≤ L := by
    obtain ⟨hu, hu'⟩ := rationalFoldedNode_mem hP hL nodes hNodes p hp
    exact (abs_of_nonneg hu).trans_le hu'
  let M := D * L ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hMass : (∑ p ∈ S, (‖A p‖ + ‖B p‖) * (|u p| ^ n / (n.factorial : ℝ))) ≤ M := calc
    _ ≤ ∑ p ∈ S, (2 * D) * ((weights p.2 : ℝ) * (L / (4 * (P : ℝ))) *
        (u p ^ n / (n.factorial : ℝ))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hu : 0 ≤ u p := (rationalFoldedNode_mem hP hL nodes hNodes p hp).1
      rw [abs_of_nonneg hu]
      have hAmp := rationalFolded_node_mass_le hP hL nodes weights hNodes density hDensity hlo hhi p hp
      rw [abs_of_nonneg (hWeights p.2)] at hAmp
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hAmp (by positivity)
    _ = M := by
      rw [← Finset.mul_sum]
      change 2 * D * (∑ p ∈ rationalFoldedNodeIndices m P, (weights p.2 : ℝ) * (L / (4 * (P : ℝ))) *
        (rationalFoldedNode nodes L P p ^ n / (n.factorial : ℝ))) = _
      rw [hMoment]
      dsimp only [M]
      ring
  rw [rationalFolded_eq_centered]
  exact (centeredExponentialSum_error_le_of_moment S u A B hL hU n hMass hcut hq hd).trans_eq
    (by dsimp only [M]; rw [pow_succ, mul_pow]; ring)

#print axioms rationalFoldedMellinTaylorCoeff_eq_sum
#print axioms rationalFoldedNode_mem
#print axioms rationalFoldedMellin_taylor_error
#print axioms rationalFoldedMellin_taylor_error_of_moment

end
end FieldTarget
