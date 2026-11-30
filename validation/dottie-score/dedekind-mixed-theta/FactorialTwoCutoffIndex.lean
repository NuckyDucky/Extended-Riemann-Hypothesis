import TwoCutoffRamp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! A single inclusion of integer lattices compares two partner orders.
The clipped weight lets an ordinary factorial give the exact rounded gain. -/

namespace RampPrimeWindow

open Finset

/-- The index of `gcd(m, u^(2*b)) ℤ` inside `gcd(m, u^b) ℤ`. -/
def nestedGcdIndex (m u b : ℕ) : ℕ :=
  Nat.gcd m (u ^ (2 * b)) / Nat.gcd m (u ^ b)

private theorem gcd_order_dvd (m u b : ℕ) :
    Nat.gcd m (u ^ b) ∣ Nat.gcd m (u ^ (2 * b)) :=
  Nat.gcd_dvd_gcd_of_dvd_right _ (pow_dvd_pow u (by omega))

theorem nestedGcdIndex_mul (m u b : ℕ) :
    nestedGcdIndex m u b * Nat.gcd m (u ^ b) = Nat.gcd m (u ^ (2 * b)) :=
  Nat.div_mul_cancel (gcd_order_dvd m u b)

private theorem nestedGcdIndex_pos {m : ℕ} (hm : 0 < m) (u b : ℕ) :
    0 < nestedGcdIndex m u b := by
  have hHi := Nat.gcd_pos_of_pos_left (u ^ (2 * b)) hm
  have hLo := Nat.gcd_pos_of_pos_left (u ^ b) hm
  exact Nat.div_pos (Nat.le_of_dvd hHi (gcd_order_dvd m u b)) hLo

theorem nestedGcdIndex_factorization {m u : ℕ} (hm : m ≠ 0) (hu : u ≠ 0) (b p : ℕ) :
    (nestedGcdIndex m u b).factorization p =
      min (m.factorization p) ((2 * b) * u.factorization p) -
        min (m.factorization p) (b * u.factorization p) := by
  rw [nestedGcdIndex, Nat.factorization_div (gcd_order_dvd m u b),
    Nat.factorization_gcd hm (pow_ne_zero _ hu), Nat.factorization_gcd hm (pow_ne_zero _ hu)]
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]

private theorem factorization_prime_powers {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ s, p ^ e p).factorization q = if q ∈ s then e q else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp ↦ pow_ne_zero _ (hs p hp).ne_zero)]
  have hTerm (p : ℕ) (hp : p ∈ s) :
      (p ^ e p).factorization q = if q = p then e p else 0 := by
    rw [(hs p hp).factorization_pow, Finsupp.single_apply]
    by_cases h : q = p <;> simp [h, eq_comm]
  rw [sum_congr rfl hTerm]
  simp

/-- Retain the primes of a squarefree comparison product that are coprime
to the common integer `D`. -/
def nonsplitBase (s : Finset ℕ) (D : ℕ) : ℕ :=
  let P := ∏ p ∈ s, p
  P / Nat.gcd P D

theorem nonsplitBase_eq_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (D : ℕ) :
    nonsplitBase s D = ∏ p ∈ s.filter (fun p ↦ ¬ p ∣ D), p := by
  classical
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp ↦ (hs p hp).pos
  have hFilt : 0 < (∏ p ∈ s.filter (fun p ↦ ¬ p ∣ D), p) :=
    prod_pos fun p hp ↦ (hs p (mem_filter.mp hp).1).pos
  by_cases hD : D = 0
  · simp [hD, nonsplitBase]
    exact Nat.div_self hP
  have hNonzero : 0 < nonsplitBase s D :=
    Nat.div_pos (Nat.le_of_dvd hP (Nat.gcd_dvd_left P D)) (Nat.gcd_pos_of_pos_left D hP)
  apply Nat.eq_of_factorization_eq hNonzero.ne' hFilt.ne'
  intro q
  change (P / Nat.gcd P D).factorization q = _
  have hC : P.factorization q = if q ∈ s then 1 else 0 := by
    simpa only [pow_one] using factorization_prime_powers hs (fun _ ↦ 1) q
  have hF : (∏ p ∈ s.filter (fun p ↦ ¬ p ∣ D), p).factorization q =
      if q ∈ s.filter (fun p ↦ ¬ p ∣ D) then 1 else 0 := by
    simpa only [pow_one] using
      factorization_prime_powers (fun p hp ↦ hs p (mem_filter.mp hp).1) (fun _ ↦ 1) q
  rw [Nat.factorization_div (Nat.gcd_dvd_left P D), Nat.factorization_gcd hP.ne' hD, hF]
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply, hC, mem_filter]
  by_cases hq : q ∈ s
  · by_cases hDiv : q ∣ D
    · simp [hq, hDiv, min_eq_left ((hs q hq).dvd_iff_one_le_factorization hD |>.mp hDiv)]
    · simp [hq, hDiv, Nat.factorization_eq_zero_of_not_dvd hDiv]
  · simp [hq]

private theorem floor_scaled_cutoff (b : ℕ) (t : ℝ) :
    ⌊(2 * (b : ℝ)) * twoCutoffWeight t⌋₊ =
      min ⌊(2 * (b : ℝ)) * t⌋₊ (2 * b) - min ⌊(2 * (b : ℝ)) * t⌋₊ b := by
  have hB : 0 ≤ (2 * (b : ℝ)) := by positivity
  rw [twoCutoffWeight, mul_min_of_nonneg _ _ hB, mul_max_of_nonneg _ _ hB,
    show (2 * (b : ℝ)) * (1 / 2) = (b : ℝ) by ring, mul_zero,
    show (2 * (b : ℝ)) * (t - 1 / 2) = (2 * (b : ℝ)) * t - b by ring,
    Nat.floor_mono.map_min, Nat.floor_mono.map_max, Nat.floor_natCast,
    Nat.floor_sub_natCast, Nat.floor_zero, max_eq_left (Nat.zero_le _)]
  omega

/-- Below `x` the two gcd indices have both reached their caps. Above `x`,
`a ≤ x² < p²` removes every Legendre term beyond the first. -/
theorem factorial_capped_gain {p b : ℕ} (hp : p.Prime) {x : ℝ} (hb : 2 * (b : ℝ) ≤ x) :
    let a : ℕ := ⌊(2 * (b : ℝ)) * x⌋₊
    min (a.factorial.factorization p) (2 * b) - min (a.factorial.factorization p) b =
      ⌊(2 * (b : ℝ)) * twoCutoffWeight (x / p)⌋₊ := by
  let a : ℕ := ⌊(2 * (b : ℝ)) * x⌋₊
  let : Fact p.Prime := ⟨hp⟩
  have hx : 0 ≤ x := (by positivity : 0 ≤ 2 * (b : ℝ)).trans hb
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have ha0 : 0 ≤ (2 * (b : ℝ)) * x := mul_nonneg (by positivity) hx
  have hFac : a.factorial.factorization p = padicValNat p ((a / p).factorial) + a / p := by
    rw [Nat.factorization_def _ hp, ← padicValNat_mul_div_factorial a, padicValNat_factorial_mul]
  change min (a.factorial.factorization p) (2 * b) - min (a.factorial.factorization p) b = _
  rw [floor_scaled_cutoff, ← mul_div_assoc, Nat.floor_div_natCast]
  change min (a.factorial.factorization p) (2 * b) - min (a.factorial.factorization p) b =
    min (a / p) (2 * b) - min (a / p) b
  by_cases hpx : (p : ℝ) ≤ x
  · have hAp : (2 * b) * p ≤ a := (Nat.le_floor_iff ha0).2 (by
      push_cast
      exact mul_le_mul_of_nonneg_left hpx (by positivity))
    have hk : 2 * b ≤ a / p := (Nat.le_div_iff_mul_le hp.pos).2 hAp
    rw [hFac]
    omega
  · have hpa : a < p ^ 2 := (Nat.floor_lt ha0).2 (by
      push_cast
      calc
        _ ≤ x * x := mul_le_mul_of_nonneg_right hb hx
        _ < (p : ℝ) ^ 2 := by
          nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hpx)) (add_pos_of_nonneg_of_pos hx hp')])
    have hk : a / p < p := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa only [pow_two] using hpa)
    have hz : padicValNat p ((a / p).factorial) = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun h ↦ hk.not_ge (hp.dvd_factorial.mp h))
    rw [hFac, hz, zero_add]

/-- The two orders are `b` and `2b`. The factorial is taken at the
distinguished order `floor (2b x)`, independently of the split test. -/
noncomputable def factorialTwoCutoffIndex (s : Finset ℕ) (D b : ℕ) (x : ℝ) : ℕ :=
  nestedGcdIndex (⌊(2 * (b : ℝ)) * x⌋₊).factorial (nonsplitBase s D) b

theorem factorialTwoCutoffIndex_eq_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (D b : ℕ) {x : ℝ} (hb : 2 * (b : ℝ) ≤ x) :
    factorialTwoCutoffIndex s D b x =
      ∏ p ∈ s.filter (fun p ↦ ¬ p ∣ D),
        p ^ ⌊(2 * (b : ℝ)) * twoCutoffWeight (x / p)⌋₊ := by
  classical
  let S := s.filter (fun p ↦ ¬ p ∣ D)
  let U := ∏ p ∈ S, p
  let a : ℕ := ⌊(2 * (b : ℝ)) * x⌋₊
  let e (p : ℕ) := ⌊(2 * (b : ℝ)) * twoCutoffWeight (x / p)⌋₊
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hs p (mem_filter.mp hp).1
  have hU : 0 < U := prod_pos fun p hp ↦ (hPrime p hp).pos
  have hE : 0 < ∏ p ∈ S, p ^ e p := prod_pos fun p hp ↦ pow_pos (hPrime p hp).pos _
  rw [factorialTwoCutoffIndex, nonsplitBase_eq_product s hs D]
  change nestedGcdIndex a.factorial U b = ∏ p ∈ S, p ^ e p
  apply Nat.eq_of_factorization_eq (nestedGcdIndex_pos (Nat.factorial_pos _) U b).ne' hE.ne'
  intro p
  have hFac : U.factorization p = if p ∈ S then 1 else 0 := by
    simpa only [pow_one] using factorization_prime_powers hPrime (fun _ ↦ 1) p
  rw [nestedGcdIndex_factorization (Nat.factorial_ne_zero _) hU.ne', hFac,
    factorization_prime_powers hPrime e]
  by_cases hp : p ∈ S
  · simp only [hp, ite_true, mul_one, e]
    exact factorial_capped_gain (hPrime p hp) hb
  · simp [hp]

/-- The prime log mass with the two-cutoff weight. -/
noncomputable def twoCutoffPrimeMass (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ s, twoCutoffWeight (x / p) * Real.log p

/-- After taking logs the whole rounding loss is at most one `log p`
per selected prime. -/
theorem factorialTwoCutoffIndex_rounding (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (D b : ℕ) {x : ℝ} (hb : 2 * (b : ℝ) ≤ x) (hx : 1 ≤ x)
    (hCutoff : ∀ p ∈ s, (p : ℝ) ≤ 2 * x) :
    let err := (2 * (b : ℝ)) * twoCutoffPrimeMass (s.filter (fun p ↦ ¬ p ∣ D)) x -
      Real.log (factorialTwoCutoffIndex s D b x)
    0 ≤ err ∧ err ≤ (s.card : ℝ) * Real.log (2 * x) := by
  classical
  let S := s.filter (fun p ↦ ¬ p ∣ D)
  let w (p : ℕ) := (2 * (b : ℝ)) * twoCutoffWeight (x / p)
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime := hs p (mem_filter.mp hp).1
  have hTerm (p : ℕ) (h : p ∈ S) : (p : ℝ) ^ ⌊w p⌋₊ ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp p h).ne_zero)
  have hEq : (2 * (b : ℝ)) * twoCutoffPrimeMass S x - Real.log (factorialTwoCutoffIndex s D b x) =
      ∑ p ∈ S, (w p - (⌊w p⌋₊ : ℝ)) * Real.log p := by
    rw [factorialTwoCutoffIndex_eq_product s hs D b hb, Nat.cast_prod]
    change (2 * (b : ℝ)) * (∑ p ∈ S, twoCutoffWeight (x / p) * Real.log p) -
      Real.log (∏ p ∈ S, ((p ^ ⌊w p⌋₊ : ℕ) : ℝ)) = _
    simp only [Nat.cast_pow, Real.log_prod hTerm, Real.log_pow, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    simp only [w]
    ring
  change 0 ≤ (2 * (b : ℝ)) * twoCutoffPrimeMass S x - _ ∧
    (2 * (b : ℝ)) * twoCutoffPrimeMass S x - _ ≤ _
  rw [hEq]
  have hNonneg (p : ℕ) : 0 ≤ w p := mul_nonneg (by positivity) (twoCutoffWeight_bounds _).1
  have hLog (p : ℕ) (h : p ∈ S) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (hp p h).one_lt.le)
  constructor
  · exact sum_nonneg fun p h ↦ mul_nonneg (sub_nonneg.mpr (Nat.floor_le (hNonneg p))) (hLog p h)
  · calc
      _ ≤ ∑ _p ∈ S, Real.log (2 * x) := by
        apply sum_le_sum
        intro p h
        have hR : w p - (⌊w p⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (w p)]
        have hSize := Real.log_le_log (by exact_mod_cast (hp p h).pos) (hCutoff p (mem_filter.mp h).1)
        calc
          _ ≤ 1 * Real.log p := mul_le_mul_of_nonneg_right hR (hLog p h)
          _ ≤ _ := by simpa only [one_mul] using hSize
      _ = (S.card : ℝ) * Real.log (2 * x) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le s _)
        (Real.log_nonneg (by linarith))

/-- Use a positive auxiliary order proportional to `x` to keep the
normalized rounding loss logarithmic. -/
theorem factorialTwoCutoffIndex_normalized_rounding (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (D : ℕ) {x : ℝ} (hx : 2 ≤ x) (hCutoff : s ⊆ range (⌊2 * x⌋₊ + 1)) :
    let b : ℕ := ⌊x / 2⌋₊
    let err := twoCutoffPrimeMass (s.filter (fun p ↦ ¬ p ∣ D)) x -
      Real.log (factorialTwoCutoffIndex s D b x) / (2 * (b : ℝ))
    0 ≤ err ∧ err ≤ 5 * Real.log (2 * x) := by
  let b : ℕ := ⌊x / 2⌋₊
  have hb : 2 * (b : ℝ) ≤ x := by linarith [Nat.floor_le (show 0 ≤ x / 2 by linarith)]
  have hb1 : 1 ≤ b := (Nat.le_floor_iff (show 0 ≤ x / 2 by linarith)).2 (by simpa using show 1 ≤ x / 2 by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hB : 0 < (2 * (b : ℝ)) := by linarith
  have hX : x < 2 * (b : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (x / 2)]
  have hCard : (s.card : ℝ) ≤ 2 * x + 1 := by
    have hNat := card_le_card hCutoff
    rw [card_range] at hNat
    have hReal : (s.card : ℝ) ≤ ↑(⌊2 * x⌋₊ + 1) := by exact_mod_cast hNat
    push_cast at hReal
    linarith [Nat.floor_le (show 0 ≤ 2 * x by linarith)]
  have h5 : (s.card : ℝ) ≤ 5 * (2 * (b : ℝ)) := by linarith
  have hP (p : ℕ) (h : p ∈ s) : (p : ℝ) ≤ 2 * x := by
    have hNat : p ≤ ⌊2 * x⌋₊ := Nat.le_of_lt_succ (mem_range.mp (hCutoff h))
    exact (Nat.cast_le.mpr hNat).trans (Nat.floor_le (by linarith))
  have h := factorialTwoCutoffIndex_rounding s hs D b hb (by linarith) hP
  dsimp only at h ⊢
  let M := twoCutoffPrimeMass (s.filter (fun p ↦ ¬ p ∣ D)) x
  let J := Real.log (factorialTwoCutoffIndex s D b x)
  have heq : M - J / (2 * (b : ℝ)) = ((2 * (b : ℝ)) * M - J) / (2 * (b : ℝ)) := by
    field_simp [hB.ne']
  change 0 ≤ M - J / (2 * (b : ℝ)) ∧ M - J / (2 * (b : ℝ)) ≤ _
  rw [heq]
  refine ⟨div_nonneg h.1 hB.le, ?_⟩
  apply (div_le_iff₀ hB).2
  have hLog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  exact h.2.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right h5 hLog)

#print axioms nestedGcdIndex_mul
#print axioms nestedGcdIndex_factorization
#print axioms nonsplitBase_eq_product
#print axioms factorial_capped_gain
#print axioms factorialTwoCutoffIndex_eq_product
#print axioms factorialTwoCutoffIndex_rounding
#print axioms factorialTwoCutoffIndex_normalized_rounding

end RampPrimeWindow
