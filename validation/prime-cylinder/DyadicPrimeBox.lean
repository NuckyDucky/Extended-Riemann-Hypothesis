import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.GroupTheory.Coset.Card
import Mathlib.NumberTheory.Cyclotomic.Gal
import PrimeHornFrobenius

/-! A power-of-two cyclotomic label preserves the identity versus three-cycle
distinction. The weighted sum retains the weight of the original rational prime. -/

namespace SexticPrimeBox

open scoped BigOperators

theorem three_coprime_of_dvd_two_pow {d n : ℕ} (hd : d ∣ 2 ^ n) :
    Nat.Coprime 3 d :=
  (Nat.Coprime.pow_right n (by decide : Nat.Coprime 3 2)).of_dvd_right hd

theorem cube_power_eq_one_iff {G : Type*} [Monoid G] {σ : G} {d : ℕ}
    (hσ : σ ^ 3 = 1) (hd : Nat.Coprime 3 d) : σ ^ d = 1 ↔ σ = 1 := by
  constructor
  · intro hpow
    have hdiv : orderOf σ ∣ Nat.gcd 3 d :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hσ) (orderOf_dvd_of_pow_eq_one hpow)
    change Nat.gcd 3 d = 1 at hd
    rw [hd] at hdiv
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdiv)
  · rintro rfl
    exact one_pow d

/-- For a cube root of unity the coprime power also retains its orientation.
The same power recovers the original root. -/
theorem cube_power_recovers {G : Type*} [Monoid G] {σ : G} {d : ℕ}
    (hσ : σ ^ 3 = 1) (hd : Nat.Coprime 3 d) : (σ ^ d) ^ d = σ := by
  have hd0 : d % 3 ≠ 0 := fun h =>
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mp hd) (Nat.dvd_of_mod_eq_zero h)
  have hdlt := Nat.mod_lt d (by decide : 0 < 3)
  have hdmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
  have hdd : (d * d) % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases hdmod with h | h <;> rw [h]
  have horder : orderOf σ ∣ 3 := orderOf_dvd_of_pow_eq_one hσ
  rw [← pow_mul, ← pow_mod_orderOf, ← Nat.mod_mod_of_dvd (d * d) horder,
    hdd, pow_mod_orderOf, pow_one]

theorem dyadic_units_card (n : ℕ) : Nat.card (ZMod (2 ^ (n + 1)))ˣ = 2 ^ n := by
  let : NeZero (2 ^ (n + 1) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem dyadic_unit_order_dvd {n : ℕ} (u : (ZMod (2 ^ (n + 1)))ˣ) :
    orderOf u ∣ 2 ^ n := by
  rw [← dyadic_units_card n]
  exact orderOf_dvd_natCard u

theorem prime_tags_separate {m p q : ℕ} (hp : p < m) (hq : q < m) :
    p % m = q % m ↔ p = q := by
  simp only [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

/-- For the marking set made of prime residues, a short positive Frobenius
step cannot take one mark to another when all the products fit below the modulus. -/
theorem no_short_prime_tag_return {m x p q r k t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpX : p ≤ x) (hqX : q ≤ x) (hrX : r ≤ x)
    (hk : 0 < k) (hkt : k ≤ t) (hm : x ^ (t + 1) < m) :
    (p ^ k * q) % m ≠ r % m := by
  have hx : 1 ≤ x := hp.one_lt.le.trans hpX
  have hleft : p ^ k * q < m := calc
    p ^ k * q ≤ x ^ t * x :=
      Nat.mul_le_mul ((pow_le_pow_left' hpX k).trans (pow_le_pow_right' hx hkt)) hqX
    _ = x ^ (t + 1) := (pow_succ x t).symm
    _ < m := hm
  have hxpow : x ≤ x ^ (t + 1) := by
    simpa only [pow_one] using pow_le_pow_right' hx (show 1 ≤ t + 1 by omega)
  have hright : r < m := (hrX.trans hxpow).trans_lt hm
  intro h
  have heq := (prime_tags_separate hleft hright).mp h
  have hpow : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
  have hd : p ^ k ∣ r := ⟨q, heq.symm⟩
  have hcollapse := (hr.eq_one_or_self_of_dvd _ hd).resolve_left hpow.ne'
  have hlt : p ^ k < p ^ k * q := (lt_mul_iff_one_lt_right (by omega)).2 hq.one_lt
  omega

theorem dyadic_cyclotomic_finrank_dvd (n : ℕ)
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    [IsCyclotomicExtension {2 ^ (n + 1)} F E] :
    Module.finrank F E ∣ 2 ^ n := by
  let : NeZero (2 ^ (n + 1) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (n + 1)) F E
  rw [← IsGalois.card_aut_eq_finrank F E, ← dyadic_units_card n]
  exact Subgroup.card_dvd_of_injective (hζ.autToPow F) (hζ.autToPow_injective F)

theorem cubic_linearDisjoint_of_dyadic_degree {F Ω : Type*}
    [Field F] [Field Ω] [Algebra F Ω] {L E : IntermediateField F Ω} {n : ℕ}
    (hL : Module.finrank F L = 3) (hE : Module.finrank F E ∣ 2 ^ n) :
    L.LinearDisjoint E := by
  apply IntermediateField.LinearDisjoint.of_finrank_coprime
  simpa only [hL] using three_coprime_of_dvd_two_pow hE

def cubicWeight {G : Type*} [One G] [DecidableEq G] (σ : G) : ℤ :=
  if σ = 1 then -2 else 1

def weightedBox {ι G : Type*} [One G] [DecidableEq G]
    (box : Finset ι) (σ : ι → G) (w : ι → ℝ) : ℝ :=
  ∑ p ∈ box, (cubicWeight (σ p) : ℝ) * w p

theorem weightedBox_power_eq {ι G : Type*} [Monoid G] [DecidableEq G]
    (box : Finset ι) (σ : ι → G) (w : ι → ℝ) (d : ι → ℕ)
    (hσ : ∀ p ∈ box, σ p ^ 3 = 1)
    (hd : ∀ p ∈ box, Nat.Coprime 3 (d p)) :
    weightedBox box (fun p => σ p ^ d p) w = weightedBox box σ w := by
  unfold weightedBox
  apply Finset.sum_congr rfl
  intro p hp
  simp only [cubicWeight, cube_power_eq_one_iff (hσ p hp) (hd p hp)]

theorem weightedBox_at_dyadic_tag_orders {ι G : Type*} [Monoid G] [DecidableEq G]
    {n : ℕ} (box : Finset ι) (σ : ι → G) (w : ι → ℝ)
    (tag : ι → (ZMod (2 ^ (n + 1)))ˣ)
    (hσ : ∀ p ∈ box, σ p ^ 3 = 1) :
    weightedBox box (fun p => σ p ^ orderOf (tag p)) w = weightedBox box σ w :=
  weightedBox_power_eq box σ w _ hσ fun p _ =>
    three_coprime_of_dvd_two_pow (dyadic_unit_order_dvd (tag p))

/-- If the rounded prime powers divide one positive integer, the weighted
log sum costs at most one additional log p at each selected prime. -/
theorem log_weighted_sum_le_of_rounded_product_dvd
    (s : Finset ℕ) (w : ℕ → ℝ) {a N : ℕ}
    (hs : ∀ p ∈ s, 0 < p) (hN : 0 < N)
    (hdiv : (∏ p ∈ s, p ^ ⌊(a : ℝ) * w p⌋₊) ∣ N) :
    (a : ℝ) * (∑ p ∈ s, w p * Real.log p) ≤ Real.log N + ∑ p ∈ s, Real.log p := by
  let P := ∏ p ∈ s, p ^ ⌊(a : ℝ) * w p⌋₊
  have hP : 0 < P := Finset.prod_pos fun p hp => pow_pos (hs p hp) _
  have hlog : Real.log (P : ℝ) = ∑ p ∈ s, (⌊(a : ℝ) * w p⌋₊ : ℝ) * Real.log p := by
    have hcast : (P : ℝ) = ∏ p ∈ s, (p : ℝ) ^ ⌊(a : ℝ) * w p⌋₊ := by
      push_cast [P]
      rfl
    rw [hcast, Real.log_prod]
    · simp only [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p hp).ne')
  have hle := Real.log_le_log (by exact_mod_cast hP : (0 : ℝ) < P)
    (by exact_mod_cast Nat.le_of_dvd hN hdiv : (P : ℝ) ≤ N)
  rw [hlog] at hle
  calc
    _ ≤ (∑ p ∈ s, (⌊(a : ℝ) * w p⌋₊ : ℝ) * Real.log p) + ∑ p ∈ s, Real.log p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hs p hp)
      rw [← mul_assoc]
      calc
        _ ≤ ((⌊(a : ℝ) * w p⌋₊ : ℝ) + 1) * Real.log p :=
          mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hlogp
        _ = _ := by rw [add_mul, one_mul]
    _ ≤ _ := add_le_add_left hle _

theorem cubic_nontrivial_four_stays_three_collapses {G : Type*} [Monoid G] {σ : G}
    (hcube : σ ^ 3 = 1) (hσ : σ ≠ 1) :
    σ ^ 4 ≠ 1 ∧ σ ^ 3 = 1 := by
  exact ⟨mt (cube_power_eq_one_iff hcube (by decide : Nat.Coprime 3 4)).mp hσ, hcube⟩

theorem prime31_residue_data :
    (PrimeHorn.cubicMove 31).coefficient = 1 ∧
      (31 : ZMod 128) ^ 2 = 65 ∧ (31 : ZMod 128) ^ 4 = 1 ∧
      (65 : ZMod 128) ≠ 1 ∧ (31 : ZMod 9) ^ 3 = 1 ∧ (31 : ZMod 9) ≠ 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- The nonzero coefficients immediately before and after 31 leaves the box. -/
theorem box_62_63_coefficients :
    ((PrimeHorn.primesBelow 62).filter fun p =>
      decide (62 ≤ 2 * p ∧ (PrimeHorn.cubicMove p).coefficient ≠ 0)).map
      (fun p => (p, (PrimeHorn.cubicMove p).coefficient)) = [(31, 1), (41, 1), (47, 1), (59, -2)] ∧
    ((PrimeHorn.primesBelow 63).filter fun p =>
      decide (63 ≤ 2 * p ∧ (PrimeHorn.cubicMove p).coefficient ≠ 0)).map
      (fun p => (p, (PrimeHorn.cubicMove p).coefficient)) = [(41, 1), (47, 1), (59, -2)] ∧
    41 * 47 < 59 ^ 2 ∧ 59 ^ 2 < 31 * 41 * 47 := by
  decide +kernel

theorem two_cycle_marks_connected_mod_128 :
    (41 : ZMod 128) ^ 2 * 47 = 31 ∧
    (47 : ZMod 128) ≠ 31 ∧ (41 : ZMod 128) * 47 = 7 := by
  decide +kernel

end SexticPrimeBox

#print axioms SexticPrimeBox.dyadic_cyclotomic_finrank_dvd
#print axioms SexticPrimeBox.cubic_linearDisjoint_of_dyadic_degree
#print axioms SexticPrimeBox.cube_power_eq_one_iff
#print axioms SexticPrimeBox.cube_power_recovers
#print axioms SexticPrimeBox.prime_tags_separate
#print axioms SexticPrimeBox.no_short_prime_tag_return
#print axioms SexticPrimeBox.weightedBox_power_eq
#print axioms SexticPrimeBox.weightedBox_at_dyadic_tag_orders
#print axioms SexticPrimeBox.log_weighted_sum_le_of_rounded_product_dvd
#print axioms SexticPrimeBox.cubic_nontrivial_four_stays_three_collapses
#print axioms SexticPrimeBox.prime31_residue_data
#print axioms SexticPrimeBox.box_62_63_coefficients
#print axioms SexticPrimeBox.two_cycle_marks_connected_mod_128
