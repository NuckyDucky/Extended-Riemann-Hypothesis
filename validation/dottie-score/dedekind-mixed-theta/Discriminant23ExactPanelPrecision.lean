import Discriminant23ClassMellinExactPanel

namespace FieldTarget

open Filter Finset
open scoped Topology

noncomputable section

private theorem radial_tail_le_geometric (L : ℕ) :
    Real.exp (-(5 / 4 : ℝ) * Real.exp (L : ℝ)) ≤ (3 / 8 : ℝ) ^ L := by
  have hExp := Real.add_one_le_exp (L : ℝ)
  have hExpNeg : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, ← one_div, show (3 / 8 : ℝ) = 1 / (8 / 3) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  refine (Real.exp_le_exp.mpr (by linarith only [hExp, Nat.cast_nonneg (α := ℝ) L] :
    -(5 / 4 : ℝ) * Real.exp (L : ℝ) ≤ -(L : ℝ))).trans ?_
  rw [show -(L : ℝ) = (L : ℝ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) hExpNeg _

private theorem exactPanel_quadrature_error_of_ratio {L T R C ε : ℝ} {P : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hP : 0 < (P : ℝ)) (hC : 0 < C) (hε : 0 < ε)
    (hOuter : (T + 1) * R = 1)
    (hCoverage : L / (P : ℝ) ≤ R)
    (hPanels : (8 * L * C * Real.exp 1 / ε) * (L / R) ≤ (P : ℝ)) :
    rationalFoldedMellinQuadratureAllowance L R P 96 T C 2 0 ≤ ε / 4 := by
  let q := L / (2 * (P : ℝ) * R)
  have hDen : 0 < 2 * (P : ℝ) * R := by positivity
  have hq₀ : 0 ≤ q := by dsimp only [q]; positivity
  have hq₁ : q ≤ 1 / 2 := by
    apply (div_le_iff₀ hDen).2
    have h := (div_le_iff₀ hP).1 hCoverage
    linarith only [h]
  have hPow : q ^ (96 : ℕ) ≤ q := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hq₀ (hq₁.trans (by norm_num)) (by decide : 1 ≤ (96 : ℕ)))
  have hGeom : q ^ (96 : ℕ) / (1 - q) ≤ 2 * q := calc
    _ ≤ q / (1 - q) := div_le_div_of_nonneg_right hPow (by linarith only [hq₁])
    _ ≤ q / (1 / 2 : ℝ) := div_le_div_of_nonneg_left hq₀ (by norm_num) (by linarith only [hq₁])
    _ = _ := by ring
  have hBudget : 4 * L * C * Real.exp 1 * q ≤ ε / 4 := by
    dsimp only [q]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).2
    have h := mul_le_mul_of_nonneg_right hPanels (show 0 ≤ ε * R by positivity)
    have hId : (8 * L * C * Real.exp 1 / ε) * (L / R) * (ε * R) =
        8 * L * C * Real.exp 1 * L := by field_simp
    rw [hId] at h
    linarith only [h]
  unfold rationalFoldedMellinQuadratureAllowance
  simp only [hOuter, mul_zero, add_zero]
  change L / 4 * ((2 + 2) * (2 * C * Real.exp 1 * q ^ (96 : ℕ) / (1 - q))) ≤ _
  calc
    _ = (2 * L * C * Real.exp 1) * (q ^ (96 : ℕ) / (1 - q)) := by ring
    _ ≤ (2 * L * C * Real.exp 1) * (2 * q) := mul_le_mul_of_nonneg_left hGeom (by positivity)
    _ ≤ _ := by convert hBudget using 1; ring

/-- One set of finite model parameters works throughout a requested height band,
for every admissible center and class combination, at any positive error target. -/
theorem discriminant23_classCombination_exact_panel_arbitrary_error
    {T r ε : ℝ} (hε : 0 < ε) :
    ∃ (N L P K : ℕ), 0 < L ∧ 0 < P ∧ 0 < K ∧
      ∀ {b : ℝ}, |b| ≤ 2 → ∀ {c d : ℂ},
        0 ≤ c.re → c.re ≤ 1 → 0 ≤ (c + d).re → (c + d).re ≤ 1 →
        |(c + d).im| ≤ T → ‖d‖ ≤ r →
        ‖discriminant23ClassCombinationReading b (c + d) -
          ∑ k ∈ Finset.range K, discriminant23ClassCombinationExactPanelTaylorCoeff b N L P c k * d ^ k‖
          ≤ ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 1152)
    (by norm_num : (3 / 11 : ℝ) < 1)
  let order := j + 1
  let N := 2 * order
  have hOrder : 0 < order := by dsimp only [order]; omega
  have hCut : 18 * order + 9 ≤ 13 * (N + 1) := by dsimp only [N]; omega
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 96)
    (by norm_num : (3 / 8 : ℝ) < 1)
  let L := l + 1
  have hL : 0 < L := by dsimp only [L]; omega
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hTail : (576 * (3 / 11 : ℝ) ^ (order - 1) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp L)) / 2 ≤ ε / 2 := by
    have hLat : (3 / 11 : ℝ) ^ (order - 1) ≤ ε / 1152 := by simpa [order] using hj.le
    have hRad := (radial_tail_le_geometric L).trans
      (show (3 / 8 : ℝ) ^ L ≤ ε / 96 by
        dsimp only [L]
        rw [pow_succ]
        exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans hl.le)
    linarith only [hLat, hRad]
  let H := max 1 T
  have hH : 1 ≤ H := le_max_left _ _
  have hH' : 0 < H + 1 := by linarith only [hH]
  let R := 1 / (H + 1)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hOuter : R ≤ 1 / 2 := (div_le_iff₀ hH').2 (by linarith only [hH])
  have hRExp : (H + 1) * R = 1 := by dsimp only [R]; field_simp
  let C := discriminant23DensityCeiling N
  have hC : 0 < C := by unfold C discriminant23DensityCeiling; positivity
  let pMin := max 1 (max ((L : ℝ) / R) ((8 * (L : ℝ) * C * Real.exp 1 / ε) * ((L : ℝ) / R)))
  let P := ⌈pMin⌉₊
  have hPMin : pMin ≤ (P : ℝ) := Nat.le_ceil pMin
  have hP' : 0 < (P : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((le_max_left 1 _).trans hPMin)
  have hP : 0 < P := by exact_mod_cast hP'
  have hRatio : (L : ℝ) / (P : ℝ) ≤ R := by
    have h := (le_max_left ((L : ℝ) / R) _).trans ((le_max_right 1 _).trans hPMin)
    exact (div_le_iff₀ hP').2 (by linarith only [(div_le_iff₀ hR).1 h])
  have hPanels : (8 * (L : ℝ) * C * Real.exp 1 / ε) * ((L : ℝ) / R) ≤ (P : ℝ) :=
    (le_max_right _ _).trans ((le_max_right 1 _).trans hPMin)
  have hQuadrature := exactPanel_quadrature_error_of_ratio hL' hR hP' hC hε hRExp hRatio hPanels
  have hTendsto := (FloorSemiring.tendsto_pow_div_factorial_atTop ((L : ℝ) * r)).const_mul
    ((L : ℝ) * C * 2)
  have hQuarter : (L : ℝ) * C * 2 * 0 < ε / 4 := by simpa only [mul_zero] using
    (by positivity : 0 < ε / 4)
  obtain ⟨kMin, hKMin⟩ := Filter.eventually_atTop.1 (hTendsto.eventually_lt_const hQuarter)
  let K := max (max 1 kMin) ⌈2 * (L : ℝ) * r⌉₊
  have hKPos : 0 < K := (by decide : 0 < 1).trans_le ((le_max_left 1 kMin).trans (le_max_left _ _))
  have hKSmall : (L : ℝ) * C * 2 * ((L : ℝ) * r) ^ K / (K.factorial : ℝ) ≤ ε / 4 := by
    rw [mul_div_assoc]
    exact (hKMin K ((le_max_right 1 kMin).trans (le_max_left _ _))).le
  have hRadius : (L : ℝ) * r / (K + 1 : ℕ) ≤ 1 / 2 := by
    have hCeil := (Nat.le_ceil (2 * (L : ℝ) * r)).trans
      (show (⌈2 * (L : ℝ) * r⌉₊ : ℝ) ≤ (K : ℝ) by
        exact_mod_cast (show ⌈2 * (L : ℝ) * r⌉₊ ≤ K from le_max_right _ _))
    apply (div_le_iff₀ (by positivity : 0 < ((K + 1 : ℕ) : ℝ))).2
    push_cast
    linarith only [hCeil]
  refine ⟨N, L, P, K, hL, hP, hKPos, ?_⟩
  intro b hb c d hc₀ hc₁ hw₀ hw₁ ht hd
  have hModel := discriminant23_classCombination_exact_panel_taylor_error hP hOrder hCut
    hL' hRatio hOuter hb hc₀ hc₁ hw₀ hw₁ (ht.trans (le_max_right 1 T)) hd hRadius
  exact hModel.trans (by linarith only [hTail, hQuadrature, hKSmall])

#check @discriminant23_classCombination_exact_panel_arbitrary_error
#print axioms discriminant23_classCombination_exact_panel_arbitrary_error

end
end FieldTarget
