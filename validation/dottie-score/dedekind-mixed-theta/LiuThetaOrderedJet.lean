import Discriminant23ThetaCoupling
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.NoncommRing

/-! Independent scalar markers record the two degrees of a doubled
theta exponent after reduction. The ordered mixed term is selected
by its degree in each marker. -/

namespace SuperZetaResearch.LiuComparison

open Polynomial Finset

variable {R : Type*} [CommRing R]

private noncomputable def bimon (a b : ℕ) (c : R) : Polynomial (Polynomial R) :=
  monomial b (monomial a c)

private theorem bimon_mul (a b a' b' : ℕ) (x y : R) :
    bimon a b x * bimon a' b' y = bimon (a + a') (b + b') (x * y) := by
  simp only [bimon, monomial_mul_monomial]

private theorem bimon_pow (a b : ℕ) (x : R) (n : ℕ) :
    bimon a b x ^ n = bimon (a * n) (b * n) (x ^ n) := by
  simp only [bimon, monomial_pow]

private theorem bimon_coeff (a b i j : ℕ) (x : R) :
    ((bimon a b x).coeff j).coeff i = if a = i ∧ b = j then x else 0 := by
  by_cases h : b = j
  · simp [bimon, coeff_monomial, h]
  · simp [bimon, coeff_monomial, h]

private theorem frobenius_add_pow {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (e : ℕ) (x y : A) : (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
  simp only [← iterateFrobenius_def (R := A) p e, map_add]

/-- The two markers multiply independent lists of theta variables. -/
noncomputable def doubledThetaJet (p e j : ℕ) (x y : R) : Polynomial (Polynomial R) :=
  let L := bimon 1 0 x + bimon 0 1 y
  (L ^ (p ^ e) * L) ^ (p ^ j)

variable (p : ℕ) [Fact p.Prime] [CharP R p]

private theorem doubled_theta_jet_expansion (e j : ℕ) (x y : R) :
    doubledThetaJet p e j x y =
      bimon ((p ^ e + 1) * p ^ j) 0 ((x ^ (p ^ e) * x) ^ (p ^ j)) +
      bimon (p ^ e * p ^ j) (p ^ j) ((x ^ (p ^ e) * y) ^ (p ^ j)) +
      bimon (p ^ j) (p ^ e * p ^ j) ((y ^ (p ^ e) * x) ^ (p ^ j)) +
      bimon 0 ((p ^ e + 1) * p ^ j) ((y ^ (p ^ e) * y) ^ (p ^ j)) := by
  simp only [doubledThetaJet, frobenius_add_pow p, add_mul, mul_add, bimon_mul,
    bimon_pow, zero_add, add_zero, zero_mul, one_mul, add_assoc]
  ac_rfl

/-- The ordered degrees `(p^(e+j), p^j)` identify the depth and outer
power uniquely, and cannot select a pure term or a reversed term. -/
theorem doubled_theta_jet_coeff (e j e' j' : ℕ) (he : 0 < e) (he' : 0 < e') (x y : R) :
    ((doubledThetaJet p e' j' x y).coeff (p ^ j)).coeff (p ^ e * p ^ j) =
      if e' = e ∧ j' = j then (x ^ (p ^ e) * y) ^ (p ^ j) else 0 := by
  have hp := (Fact.out : p.Prime)
  have hj : 0 < p ^ j := Nat.pow_pos hp.pos
  have hj' : 0 < p ^ j' := Nat.pow_pos hp.pos
  have hq : 1 < p ^ e := by
    cases e with
    | zero => omega
    | succ n =>
      rw [pow_succ]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos))
  have hq' : 1 < p ^ e' := by
    cases e' with
    | zero => omega
    | succ n =>
      rw [pow_succ]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos))
  have hstrict : p ^ j < p ^ e * p ^ j := lt_mul_of_one_lt_left hj hq
  have hstrict' : p ^ j' < p ^ e' * p ^ j' := lt_mul_of_one_lt_left hj' hq'
  have hRev : ¬ (p ^ j' = p ^ e * p ^ j ∧ p ^ e' * p ^ j' = p ^ j) := by omega
  have hNe : p ^ e * p ^ j ≠ 0 := (hj.trans hstrict).ne'
  have hTest : (p ^ e' * p ^ j' = p ^ e * p ^ j ∧ p ^ j' = p ^ j) ↔ e' = e ∧ j' = j := by
    constructor
    · rintro ⟨h₁, h₂⟩
      have hn : j' = j := Nat.pow_right_injective hp.two_le h₂
      subst j'
      exact ⟨Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right hj h₁), rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  simp only [doubled_theta_jet_expansion, coeff_add, bimon_coeff, hj.ne,
    Ne.symm hNe, and_false, false_and, hTest, hRev, ite_false, zero_add, add_zero]
  split
  · next h => simp [h.1, h.2]
  · rfl

/-- After summing the sheared factors, the selected coefficient is the
previously checked Frobenius partner reading at the same labels. -/
theorem doubled_theta_partner_jet {ι T : Type*} [Fintype ι] [Fintype T]
    (e j : ℕ) (he : 0 < e) (l m : ι → T → R) (z y : T → R) (partner : T → T)
    (h : (∑ i, (∑ τ, l i τ * z τ) ^ (p ^ e) * (∑ σ, m i σ * y σ)) =
      ∑ τ, (z τ) ^ (p ^ e) * y (partner τ)) :
    ((∑ i, doubledThetaJet p e j (∑ τ, l i τ * z τ) (∑ σ, m i σ * y σ)).coeff (p ^ j)).coeff
        (p ^ e * p ^ j) =
      (∑ τ, (z τ) ^ (p ^ e) * y (partner τ)) ^ (p ^ j) := by
  simp only [finsetSum_coeff, doubled_theta_jet_coeff p e j e j he he,
    and_self, ite_true]
  rw [← h]
  simp only [← iterateFrobenius_def (R := R) p j, map_sum]

/-- Both mixed terms use one partner rule on the two copies of the labels. -/
theorem doubled_theta_coupling_sum {T : Type*} [Fintype T] (q : ℕ)
    (s : T → T) (x y : T → R) :
    (∑ a : T × Bool, (if a.2 then x a.1 else y a.1) ^ q *
      (if !a.2 then x (s a.1) else y (s a.1))) =
    (∑ t, x t ^ q * y (s t)) + ∑ t, y t ^ q * x (s t) := by
  simp [Fintype.sum_prod_type, sum_add_distrib]

/-- A conjugate pair of phase marks separates the orders, even when
their values are themselves quaternionic. Both marks act on the right. -/
theorem recover_theta_order_from_phase {S : Type*} [Ring S] {J r : S}
    (hJ : J ^ 2 - J + 1 = 0) (hr : 3 * r = 1) (forward reverse : S) :
    let total := forward + reverse
    let marked := forward * J + reverse * (1 - J)
    let gap := J - (1 - J)
    let first := (marked - total * (1 - J)) * (-gap * r)
    (first, total - first) = (forward, reverse) := by
  dsimp only
  let gap := J - (1 - J)
  have hGap : gap * -gap = (3 : S) := by
    calc
      _ = 3 - 4 * (J ^ 2 - J + 1) := by
        dsimp [gap]
        noncomm_ring
        norm_num [zsmul_eq_mul]
      _ = 3 := by rw [hJ, mul_zero, sub_zero]
  have hMark :
      forward * J + reverse * (1 - J) - (forward + reverse) * (1 - J) =
        forward * gap := by
    dsimp [gap]
    noncomm_ring
  have hFirst :
      (forward * J + reverse * (1 - J) - (forward + reverse) * (1 - J)) *
        (-gap * r) = forward := by
    rw [hMark, mul_assoc forward, ← mul_assoc gap, hGap, hr, mul_one]
  change ( _, forward + reverse - _) = (forward, reverse)
  rw [hFirst, add_sub_cancel_left]

section DirectionPairings

variable {ι T : Type*} [Fintype ι]

/-- Applying Frobenius to the forward direction pairing gives the
reverse pairing at the next label when the directions follow the
two steps of the Frobenius cycle. -/
theorem reverse_direction_pairing_of_forward (φ : R →+* R) (s : T → T)
    (a b : T → ι → R) (hA : ∀ τ i, φ (φ (a τ i)) = a (s (s τ)) i)
    (τ : T) :
    φ (∑ i, φ (a τ i) * b (s τ) i) = ∑ i, φ (b (s τ) i) * a (s (s τ)) i := by
  simp only [map_sum, map_mul, hA]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]

/-- On such a cycle, a Frobenius-stable divisibility requirement on the
forward pairings also holds for every reverse pairing. -/
theorem reverse_direction_pairing_mem_ideal (φ : R →+* R) (s : T ≃ T)
    (a b : T → ι → R) (hA : ∀ τ i, φ (φ (a τ i)) = a (s (s τ)) i)
    (I : Ideal R) (hStable : ∀ x ∈ I, φ x ∈ I)
    (hForward : ∀ τ, (∑ i, φ (a τ i) * b (s τ) i) ∈ I) (σ : T) :
    (∑ i, φ (b σ i) * a (s σ) i) ∈ I := by
  have h := hStable _ (hForward (s.symm σ))
  rw [reverse_direction_pairing_of_forward φ s a b hA, s.apply_symm_apply] at h
  exact h

end DirectionPairings

#print axioms doubled_theta_jet_coeff
#print axioms doubled_theta_partner_jet
#print axioms doubled_theta_coupling_sum
#print axioms recover_theta_order_from_phase
#print axioms reverse_direction_pairing_of_forward
#print axioms reverse_direction_pairing_mem_ideal

end SuperZetaResearch.LiuComparison
