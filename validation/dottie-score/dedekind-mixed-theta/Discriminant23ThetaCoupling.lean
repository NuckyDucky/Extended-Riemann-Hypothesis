import Discriminant23CubicUnit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The positive cubic frame produces three couplings on a coefficient
fiber. Using the trace dual at the linear endpoint restores the single
ordered coupling in the residue polynomial. -/

namespace SuperZetaResearch.LiuComparison

open Finset

section CubicFrame

variable {K : Type*} [Field K]

/-- Recover the two frame identities from the coefficients of
`X^3 - X - 1`. The first root is the fixed root of the conjugation mark
when this basis is used in the sextic. -/
theorem cubic_frame_products {w a b c : K} (h3 : (3 : K) ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (hc : c = -a - b)
    (hpair : a * b + b * c + c * a = -1) (hprod : a * b * c = 1) :
    let u := ((w - 1) * a + (w - w ^ 2) * b) / 3
    let v := ((w ^ 2 - 1) * a + (w ^ 2 - w) * b) / 3
    3 * (u * v) = 1 ∧ u ^ 3 + v ^ 3 = -1 := by
  let u := ((w - 1) * a + (w - w ^ 2) * b) / 3
  let v := ((w ^ 2 - 1) * a + (w ^ 2 - w) * b) / 3
  have ⟨ha₀, hb₀⟩ := eigenvector_numerators_reconstruct a b hw
  have ha : -(u + v) = a := by
    dsimp [u, v]
    field_simp [h3]
    linear_combination ha₀
  have hb : -(w * u + w ^ 2 * v) = b := by
    dsimp [u, v]
    field_simp [h3]
    linear_combination hb₀
  have hc' : -(w ^ 2 * u + w * v) = c := by
    rw [hc, ← ha, ← hb]
    linear_combination -(u + v) * hw
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  obtain ⟨hp, hq⟩ := cubic_symmetric_coefficients u v w (w ^ 2)
    (by linear_combination hw) (by linear_combination hw3)
  rw [ha, hb, hc'] at hp hq
  change 3 * (u * v) = 1 ∧ u ^ 3 + v ^ 3 = -1
  exact ⟨by linear_combination hp - hpair, by linear_combination hq - hprod⟩

/-- The constant line has three identical frame vectors. The other two
lines are the normalized cubic eigenvectors. -/
noncomputable def cubicFramePair (a b x y : K) : K :=
  (1 + x / a + y / b) / 3

theorem cubic_frame_pair_sum {ι : Type*} [Fintype ι] (h3 : (3 : K) ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x y : K) (u v : ι → K) :
    (∑ i, (3 * (u i / 3) * (v i / 3) + u i / (3 * a) * (v i * x) +
      u i / (3 * b) * (v i * y))) = (∑ i, u i * v i) * cubicFramePair a b x y := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  unfold cubicFramePair
  field_simp [h3, ha, hb]

private theorem frame_coordinates_ne_zero {u v : K} (h : 3 * (u * v) = 1) :
    u ≠ 0 ∧ v ≠ 0 := by
  have huv : u * v ≠ 0 := by
    intro hz
    simp [hz] at h
  exact ⟨(mul_ne_zero_iff.mp huv).1, (mul_ne_zero_iff.mp huv).2⟩

private theorem cubic_pair_parameters {a b c d : K}
    (ha : 3 * (a * b) = 1) (hc : 3 * (c * d) = 1) (h : a ^ 3 + b ^ 3 = -1)
    (hac : a ^ 3 = c ^ 3) (hbd : b ^ 3 = d ^ 3) :
    (3 * a * c) * (3 * b * d) = 1 ∧ (3 * a * c) ^ 3 + (3 * b * d) ^ 3 = 25 := by
  have hab : 27 * (a ^ 3 * b ^ 3) = 1 := by
    calc
      _ = (3 * (a * b)) ^ 3 := by ring
      _ = 1 := by rw [ha, one_pow]
  constructor
  · calc
      _ = (3 * (a * b)) * (3 * (c * d)) := by ring
      _ = 1 := by rw [ha, hc, one_mul]
  · calc
      _ = 27 * (a ^ 3 + b ^ 3) ^ 2 - 2 * (27 * (a ^ 3 * b ^ 3)) := by
        simp only [mul_pow]
        rw [← hac, ← hbd]
        ring
      _ = 25 := by rw [h, hab]; ring

private theorem cubic_norm_product {w : K} (hw : w ^ 2 + w + 1 = 0) (x y z : K) :
    (x + y + z) * (x + y * w + z * w ^ 2) * (x + y * w ^ 2 + z * w) =
      x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  have hsum : w + w ^ 2 = -1 := by linear_combination hw
  have hpair : (x + y * w + z * w ^ 2) * (x + y * w ^ 2 + z * w) =
      x ^ 2 + y ^ 2 + z ^ 2 - x * y - x * z - y * z := by
    calc
      _ = x ^ 2 + (y ^ 2 + z ^ 2) * w ^ 3 + x * (y + z) * (w + w ^ 2) +
          y * z * (w + w ^ 2) + y * z * (w ^ 4 - w) := by ring
      _ = _ := by rw [hw3, hw4, hsum]; ring
  rw [mul_assoc, hpair]
  ring

private theorem cubic_frame_pair_positive {a b c d : K} (h3 : (3 : K) ≠ 0)
    (ha : 3 * (a * b) = 1) (hc : 3 * (c * d) = 1) :
    cubicFramePair a b (1 / (3 * c)) (1 / (3 * d)) = (1 + 3 * a * c + 3 * b * d) / 3 := by
  have ⟨hA, hB⟩ := frame_coordinates_ne_zero ha
  have ⟨hC, hD⟩ := frame_coordinates_ne_zero hc
  have hp : (3 * a * c) * (3 * b * d) = 1 := by
    calc
      _ = (3 * (a * b)) * (3 * (c * d)) := by ring
      _ = 1 := by rw [ha, hc, one_mul]
  have h₁ : 1 / (3 * c) / a = 3 * b * d := by
    field_simp [h3, hA, hC]
    linear_combination -hp
  have h₂ : 1 / (3 * d) / b = 3 * a * c := by
    field_simp [h3, hB, hD]
    linear_combination -hp
  rw [cubicFramePair, h₁, h₂]
  ring

/-- After the base resolution has selected a fiber, the positive frame
couples to all three cubic labels. Their product is the discriminant
factor, with no dependence on the Frobenius depth. -/
theorem positive_cubic_frame_row_product {w a b c d : K} (h3 : (3 : K) ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (ha : 3 * (a * b) = 1) (hc : 3 * (c * d) = 1)
    (h : a ^ 3 + b ^ 3 = -1) (hac : a ^ 3 = c ^ 3) (hbd : b ^ 3 = d ^ 3) :
    (∏ j : Fin 3, cubicFramePair a b
      (1 / (3 * (w ^ (j : ℕ) * c))) (1 / (3 * (w ^ (2 * (j : ℕ)) * d)))) = 23 / 27 := by
  obtain ⟨hp, hs⟩ := cubic_pair_parameters ha hc h hac hbd
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  have hrow (j : Fin 3) : cubicFramePair a b
      (1 / (3 * (w ^ (j : ℕ) * c))) (1 / (3 * (w ^ (2 * (j : ℕ)) * d))) =
      (1 + (3 * a * c) * w ^ (j : ℕ) + (3 * b * d) * w ^ (2 * (j : ℕ))) / 3 := by
    have hphase : w ^ (j : ℕ) * w ^ (2 * (j : ℕ)) = 1 := by
      rw [← pow_add, show (j : ℕ) + 2 * (j : ℕ) = 3 * (j : ℕ) by omega, pow_mul, hw3, one_pow]
    have hprod' : 3 * ((w ^ (j : ℕ) * c) * (w ^ (2 * (j : ℕ)) * d)) = 1 := by
      calc
        _ = (w ^ (j : ℕ) * w ^ (2 * (j : ℕ))) * (3 * (c * d)) := by ring
        _ = 1 := by rw [hphase, hc, one_mul]
    rw [cubic_frame_pair_positive h3 ha hprod']
    ring
  simp_rw [hrow]
  rw [Fin.prod_univ_three]
  change ((1 + (3 * a * c) * w ^ 0 + (3 * b * d) * w ^ 0) / 3) *
    ((1 + (3 * a * c) * w ^ 1 + (3 * b * d) * w ^ 2) / 3) *
    ((1 + (3 * a * c) * w ^ 2 + (3 * b * d) * w ^ 4) / 3) = 23 / 27
  rw [pow_zero, mul_one, mul_one, pow_one, hw4]
  simp only [div_mul_div_comm]
  rw [cubic_norm_product hw]
  have h27 : (3 * 3 * 3 : K) = 27 := by ring
  rw [h27]
  congr 1
  linear_combination hs - 3 * hp

theorem positive_cubic_frame_no_zero_slot {w a b c d : K} (h3 : (3 : K) ≠ 0)
    (h23 : (23 : K) ≠ 0) (hw : w ^ 2 + w + 1 = 0)
    (ha : 3 * (a * b) = 1) (hc : 3 * (c * d) = 1)
    (h : a ^ 3 + b ^ 3 = -1) (hac : a ^ 3 = c ^ 3) (hbd : b ^ 3 = d ^ 3)
    (j : Fin 3) :
    cubicFramePair a b (1 / (3 * (w ^ (j : ℕ) * c))) (1 / (3 * (w ^ (2 * (j : ℕ)) * d))) ≠ 0 := by
  have h27 : (27 : K) ≠ 0 := by
    simpa only [show (3 : K) ^ 3 = 27 by ring] using pow_ne_zero 3 h3
  intro hz
  have hp := positive_cubic_frame_row_product h3 hw ha hc h hac hbd
  exact (div_ne_zero h23 h27) (hp ▸ prod_eq_zero (mem_univ j) hz)

/-- The swap of the two cubic coordinates on the linear side is the
trace dual. There is then exactly one surviving coefficient on a fiber. -/
theorem mixed_cubic_frame_single_slot {w a b : K} (h3 : (3 : K) ≠ 0)
    (hw : w ^ 2 + w + 1 = 0) (ha : 3 * (a * b) = 1) (j : Fin 3) :
    cubicFramePair a b (w ^ (j : ℕ) * a) (w ^ (2 * (j : ℕ)) * b) =
      if j = 0 then 1 else 0 := by
  have ⟨hA, hB⟩ := frame_coordinates_ne_zero ha
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  have hsum : 1 + w + w ^ 2 = 0 := by linear_combination hw
  have hsum' : 1 + w ^ 2 + w = 0 := by linear_combination hw
  rw [cubicFramePair, mul_div_cancel_right₀ _ hA, mul_div_cancel_right₀ _ hB]
  fin_cases j
  · change (1 + w ^ 0 + w ^ 0) / 3 = 1
    rw [pow_zero, show (1 + 1 + 1 : K) = 3 by ring, div_self h3]
  · change (1 + w ^ 1 + w ^ 2) / 3 = 0
    rw [pow_one, hsum, zero_div]
  · change (1 + w ^ 2 + w ^ 4) / 3 = 0
    rw [hw4, hsum', zero_div]

/-- The five coefficients come from three copies of the constant vector
`1/3` and the two root eigenvectors. -/
noncomputable def cubicFrameCoefficients (r a b : K) : Fin 5 → K :=
  ![r / 3, r / 3, r / 3, r / (3 * a), r / (3 * b)]

theorem cubic_frame_swap_eq_dual {a b : K} (h : 3 * (a * b) = 1) (r : K) :
    cubicFrameCoefficients r b a = ![r / 3, r / 3, r / 3, r * a, r * b] := by
  have ha : 3 * b * a = 1 := by linear_combination h
  have hb : 3 * a * b = 1 := by linear_combination h
  have h₁ : r / (3 * b) = r * a := (div_eq_iff (by
    intro hz
    simp [hz] at ha)).mpr (by rw [mul_assoc, mul_comm a (3 * b), ha, mul_one])
  have h₂ : r / (3 * a) = r * b := (div_eq_iff (by
    intro hz
    simp [hz] at hb)).mpr (by rw [mul_assoc, mul_comm b (3 * a), hb, mul_one])
  ext j
  fin_cases j <;> simp [cubicFrameCoefficients, h₁, h₂]

end CubicFrame

section ResiduePolynomial

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- An identity for the coefficient contractions gives the entire ordered
polynomial, with independent variables allowed at the two endpoints. -/
theorem ordered_frobenius_polynomial {ι T : Type*} [Fintype ι] [Fintype T] [DecidableEq T]
    (e : ℕ) (l m : ι → T → R) (z y : T → R) (partner : T → T)
    (h : ∀ τ σ, (∑ i, (l i τ) ^ (p ^ e) * m i σ) = if σ = partner τ then 1 else 0) :
    (∑ i, (∑ τ, l i τ * z τ) ^ (p ^ e) * (∑ σ, m i σ * y σ)) =
      ∑ τ, (z τ) ^ (p ^ e) * y (partner τ) := by
  have hf (i : ι) : (∑ τ, l i τ * z τ) ^ (p ^ e) =
      ∑ τ, (l i τ) ^ (p ^ e) * (z τ) ^ (p ^ e) := by
    simp only [← iterateFrobenius_def (R := R) p e, map_sum, map_mul]
  simp_rw [hf, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  rw [sum_comm]
  simp_rw [show ∀ (i : ι) (σ : T),
    ((l i τ) ^ (p ^ e) * (z τ) ^ (p ^ e)) * (m i σ * y σ) =
    ((l i τ) ^ (p ^ e) * m i σ) * ((z τ) ^ (p ^ e) * y σ) from fun i σ ↦ by ring,
    ← sum_mul, h, ite_mul, one_mul, zero_mul]
  simp

end ResiduePolynomial

section MixedCubicPolynomial

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The base trace resolution selects the coefficient fiber. The three
root labels in it have the indicated eigenvector phases relative to the
ordered partner. Inserting the swapped frame gives the full mixed
polynomial, including the selection of the one label within that fiber. -/
theorem mixed_cubic_frobenius_polynomial {ι T B : Type*}
    [Fintype ι] [Fintype T] [DecidableEq T] [DecidableEq B]
    (h3 : (3 : K) ≠ 0) (e : ℕ) (u v : ι → T → K) (lPlus lMinus rPlus rMinus : T → K)
    (base : T → B) (partner : T → T) (index : T → T → Fin 3) (w : T → K)
    (hBase : ∀ τ σ, (∑ i, (u i τ) ^ (p ^ e) * v i σ) =
      if base σ = base (partner τ) then 1 else 0)
    (hL : ∀ τ, 3 * ((lPlus τ) ^ (p ^ e) * (lMinus τ) ^ (p ^ e)) = 1)
    (hR : ∀ σ, 3 * (rPlus σ * rMinus σ) = 1)
    (hw : ∀ τ, (w τ) ^ 2 + w τ + 1 = 0)
    (hIndex : ∀ τ σ, base σ = base (partner τ) → (index τ σ = 0 ↔ σ = partner τ))
    (hPhase : ∀ τ σ, base σ = base (partner τ) →
      rPlus σ = (w τ) ^ (index τ σ : ℕ) * (lPlus τ) ^ (p ^ e) ∧
      rMinus σ = (w τ) ^ (2 * (index τ σ : ℕ)) * (lMinus τ) ^ (p ^ e))
    (z y : T → K) :
    (∑ i : ι × Fin 5,
      (∑ τ, cubicFrameCoefficients (u i.1 τ) (lPlus τ) (lMinus τ) i.2 * z τ) ^ (p ^ e) *
      (∑ σ, cubicFrameCoefficients (v i.1 σ) (rMinus σ) (rPlus σ) i.2 * y σ)) =
        ∑ τ, (z τ) ^ (p ^ e) * y (partner τ) := by
  apply ordered_frobenius_polynomial p e _ _ z y partner
  intro τ σ
  let a := (lPlus τ) ^ (p ^ e)
  let b := (lMinus τ) ^ (p ^ e)
  have hpow (i : ι) (j : Fin 5) :
      (cubicFrameCoefficients (u i τ) (lPlus τ) (lMinus τ) j) ^ (p ^ e) =
        cubicFrameCoefficients ((u i τ) ^ (p ^ e)) a b j := by
    simp only [← iterateFrobenius_def (R := K) p e, a, b]
    fin_cases j <;> simp [cubicFrameCoefficients, map_div₀, map_mul, map_ofNat]
  have ⟨ha, hb⟩ := frame_coordinates_ne_zero (hL τ)
  have hsum :
      (∑ i : ι × Fin 5,
        (cubicFrameCoefficients (u i.1 τ) (lPlus τ) (lMinus τ) i.2) ^ (p ^ e) *
          cubicFrameCoefficients (v i.1 σ) (rMinus σ) (rPlus σ) i.2) =
        (∑ i, (u i τ) ^ (p ^ e) * v i σ) * cubicFramePair a b (rPlus σ) (rMinus σ) := by
    simp only [Fintype.sum_prod_type, hpow, cubic_frame_swap_eq_dual (hR σ)]
    rw [← cubic_frame_pair_sum h3 ha hb (rPlus σ) (rMinus σ) (fun i ↦ (u i τ) ^ (p ^ e)) (fun i ↦ v i σ)]
    apply sum_congr rfl
    intro i _
    simp [Fin.sum_univ_succ, cubicFrameCoefficients]
    ring
  rw [hsum, hBase]
  by_cases h : base σ = base (partner τ)
  · obtain ⟨h₁, h₂⟩ := hPhase τ σ h
    rw [ite_eq_left h, one_mul, h₁, h₂, mixed_cubic_frame_single_slot h3 (hw τ) (hL τ)]
    simp only [hIndex τ σ h]
  · have hne : σ ≠ partner τ := fun he ↦ h (congrArg base he)
    rw [ite_eq_right h, zero_mul, ite_eq_right hne]

end MixedCubicPolynomial

section Polarization

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Polarization with a second scalar separates the two ordered cross
terms of the Frobenius power. -/
theorem ordered_frobenius_polarization (e : ℕ) (s x y : R) :
    (s ^ (p ^ e) - s) * (x ^ (p ^ e) * y) =
      s ^ (p ^ e) * ((x + y) ^ (p ^ e) * (x + y) - x ^ (p ^ e) * x - y ^ (p ^ e) * y) -
      ((x + s * y) ^ (p ^ e) * (x + s * y) - x ^ (p ^ e) * x - (s * y) ^ (p ^ e) * (s * y)) := by
  have hp (a b : R) : (a + b) ^ (p ^ e) = a ^ (p ^ e) + b ^ (p ^ e) := by
    simp only [← iterateFrobenius_def (R := R) p e, map_add]
  rw [hp x y, hp x (s * y), mul_pow s y]
  ring

omit [Fact p.Prime] [CharP R p] in
/-- One scalar in the quadratic base works at every odd depth. -/
theorem odd_depth_polarizing_scalar {s : R} (hs : s ^ (p ^ 2) = s) (k : ℕ) :
    s ^ (p ^ (2 * k + 1)) - s = s ^ p - s := by
  have hEven (l : ℕ) : s ^ (p ^ (2 * l)) = s := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hs]
  rw [pow_succ, pow_mul, hEven]

end Polarization

#print axioms cubic_frame_products
#print axioms cubic_frame_pair_sum
#print axioms positive_cubic_frame_row_product
#print axioms positive_cubic_frame_no_zero_slot
#print axioms mixed_cubic_frame_single_slot
#print axioms cubic_frame_swap_eq_dual
#print axioms ordered_frobenius_polynomial
#print axioms mixed_cubic_frobenius_polynomial
#print axioms ordered_frobenius_polarization
#print axioms odd_depth_polarizing_scalar

end SuperZetaResearch.LiuComparison
