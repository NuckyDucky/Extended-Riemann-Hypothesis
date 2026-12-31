import Double31

noncomputable section
namespace E31.Double
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open S3Windows

theorem mass_power_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < coeff false (p^(k+2)) ↔ 0 < coeff false (p^k) := by
  by_cases he : p = 23
  · subst p
    rw [at_ramified, at_ramified]
  obtain ⟨g,hg⟩ := regular hp he
  rw [(at_regular hp hg _).1, (at_regular hp hg _).1]
  by_cases hs : parity g = 1
  · simp only [heightAt, hs, ite_true]
    exact iff_of_true (by positivity) (by positivity)
  simp only [heightAt, ite_eq_right hs, alternate_rec]

theorem mass_prime_square {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    0 < coeff false (n*p^2) ↔ 0 < coeff false n := by
  obtain ⟨k,r,hcop,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hr := hp.coprime_iff_not_dvd.mpr hcop
  rw [mul_right_comm, ← pow_add, (multiplicative false).map_mul_of_coprime (hr.pow_left _),
    (multiplicative false).map_mul_of_coprime (hr.pow_left _)]
  rcases (mass_nonneg r).eq_or_lt with hr0|hr0
  · simp [← hr0]
  rw [mul_pos_iff_of_pos_right hr0, mul_pos_iff_of_pos_right hr0, mass_power_step hp]

theorem mass_square {n t : ℕ} (hn : n ≠ 0) (ht : t ≠ 0) :
    0 < coeff false (n*t^2) ↔ 0 < coeff false n := by
  induction t using induction_on_primes with
  | zero => contradiction
  | one => simp
  | prime_mul p t hp ih =>
    have ht' := right_ne_zero_of_mul ht
    rw [mul_pow, ← mul_assoc, mul_right_comm, mass_prime_square (mul_ne_zero hn (pow_ne_zero _ ht')) hp]
    exact ih ht'

theorem square_iff {t : ℕ} (ht : t ≠ 0) :
    (0 < reps A ↑(t^2 : ℕ) ∧ 0 < reps B ↑(t^2 : ℕ)) ↔ 1 ≤ turns t := by
  have hm : 0 < coeff false (t^2) := by
    have e := mass_square one_ne_zero ht
    simpa [coeff_unit] using e.mpr (by simp [coeff_unit])
  rw [both_iff (pow_ne_zero _ ht), and_iff_right hm, pow_two, turns_mul ht ht]
  omega

theorem square_family {n t : ℕ} (hn : n ≠ 0) (ht : t ≠ 0) :
    (0 < reps A ↑(n*t^2 : ℕ) ∧ 0 < reps B ↑(n*t^2 : ℕ)) ↔
      0 < coeff false n ∧ (2 ≤ turns n ∨ 1 ≤ turns t) := by
  rw [both_iff (mul_ne_zero hn (pow_ne_zero _ ht)), mass_square hn ht,
    turns_mul hn (pow_ne_zero _ ht), pow_two, turns_mul ht ht]
  apply and_congr_right
  intro _
  omega

theorem positive_family {t : ℕ} (ht : t ≠ 0) :
    0 < reps A ↑(8388607*t^2 : ℕ) ∧ 0 < reps B ↑(8388607*t^2 : ℕ) := by
  have hm : 0 < coeff false 8388607 := by
    change 0 < coeff false (2^23-1)
    rw [Pair.at_23.2.1]
    norm_num
  have hboth : 0 < reps A ↑(8388607:ℕ) ∧ 0 < reps B ↑(8388607:ℕ) := by
    change 0 < reps A ↑(2^23-1:ℕ) ∧ 0 < reps B ↑(2^23-1:ℕ)
    rw [Pair.at_23.2.2.1, Pair.at_23.2.2.2]
    norm_num
  exact (square_family (by decide) ht).mpr ⟨hm, Or.inl ((both_iff (by decide : (8388607:ℕ) ≠ 0)).mp hboth).2⟩

theorem empty_family {t : ℕ} (ht : t ≠ 0) :
    reps A ↑(89*8388607*t^2 : ℕ) = 0 ∧ reps B ↑(89*8388607*t^2 : ℕ) = 0 := by
  have hm : coeff false (89*8388607) = 0 := by
    rw [(multiplicative false).map_mul_of_coprime (by decide : Nat.Coprime 89 8388607),
      Pair.at_89, zero_mul]
  have hz : coeff false (89*8388607*t^2) = 0 := by
    apply le_antisymm _ (mass_nonneg _)
    exact le_of_not_gt fun h => (ne_of_gt ((mass_square (by decide) ht).mp h)) hm
  exact (Pair.mass_zero (mul_ne_zero (by decide) (pow_ne_zero _ ht)) hz).2

theorem seed {d p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : coeff true p = -1) (hu : coeff true q = -1)
    (hd : p*q ∣ 2^d-1) (hn : 0 < n) (he : d ∣ n) : 2 ≤ turns (2^n-1) := by
  have h : (1:ℕ) < 2^n := one_lt_pow₀ (by decide) hn.ne'
  exact two_turn_divisors hp hq ht hu (by omega)
    (hd.trans ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < (2:ℕ))).mpr he))

theorem turn_three : coeff true 3 = -1 := by
  have hp : Nat.Prime 3 := by decide
  have hr := first_regular hp (from_other
    (other_balance (Nat.prime_iff_prime_int.mp hp) (by decide) (by decide)
      (show B (0,1) = (↑(3:ℕ):ℤ) by decide)))
  rw [hr.2]
  norm_num [paint]

#print axioms mass_power_step
#print axioms mass_prime_square
#print axioms mass_square
#print axioms square_iff
#print axioms square_family
#print axioms positive_family
#print axioms empty_family
#print axioms seed
#print axioms turn_three

private theorem turn_31 : coeff true 31 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 31) (by decide) (x := -4) (y := 1) (by decide)).1

private theorem turn_71 : coeff true 71 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 71) (by decide) (x := 4) (y := 3) (by decide)).1

private theorem turn_73 : coeff true 73 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 73) (by decide) (x := -2) (y := 5) (by decide)).1

private theorem turn_127 : coeff true 127 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 127) (by decide) (x := 4) (y := 5) (by decide)).1

private theorem turn_151 : coeff true 151 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 151) (by decide) (x := -4) (y := 7) (by decide)).1

private theorem turn_233 : coeff true 233 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 233) (by decide) (x := -2) (y := 9) (by decide)).1

private theorem turn_239 : coeff true 239 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 239) (by decide) (x := -4) (y := 9) (by decide)).1

private theorem turn_257 : coeff true 257 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 257) (by decide) (x := 10) (y := 3) (by decide)).1

private theorem turn_439 : coeff true 439 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 439) (by decide) (x := 4) (y := 11) (by decide)).1

private theorem turn_601 : coeff true 601 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 601) (by decide) (x := -14) (y := 11) (by decide)).1

private theorem turn_683 : coeff true 683 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 683) (by decide) (x := -8) (y := 15) (by decide)).1

private theorem turn_1777 : coeff true 1777 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 1777) (by decide) (x := -26) (y := 17) (by decide)).1

private theorem turn_2833 : coeff true 2833 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 2833) (by decide) (x := -38) (y := 11) (by decide)).1

private theorem turn_6361 : coeff true 6361 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 6361) (by decide) (x := -14) (y := 47) (by decide)).1

private theorem turn_8191 : coeff true 8191 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 8191) (by decide) (x := 52) (y := 23) (by decide)).1

private theorem turn_9719 : coeff true 9719 = -1 :=
  (Pair.turn (by norm_num : Nat.Prime 9719) (by decide) (x := -28) (y := 57) (by decide)).1

theorem extra {n : ℕ} (hn : 0 < n) (hd : 6 ∣ n ∨ 10 ∣ n ∨ 14 ∣ n ∨ 15 ∣ n ∨ 16 ∣ n ∨ 22 ∣ n ∨ 25 ∣ n ∨ 26 ∣ n ∨ 35 ∣ n ∨ 58 ∣ n ∨ 63 ∣ n ∨ 65 ∣ n ∨ 74 ∣ n ∨ 86 ∣ n ∨ 91 ∣ n ∨ 106 ∣ n ∨ 117 ∣ n ∨ 118 ∣ n ∨ 119 ∣ n ∨ 145 ∣ n ∨ 146 ∣ n) :
    4*|coeff true (2^n-1)| ≤ coeff false (2^n-1) ∧
    (0 < reps A ↑(2^n-1 : ℕ) ↔ 0 < reps B ↑(2^n-1 : ℕ)) := by
  have h : (1:ℕ) < 2^n := one_lt_pow₀ (by decide) hn.ne'
  have ht : 2 ≤ turns (2^n-1) := by
    rcases hd with hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd|hd
    · exact seed (d := 6) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 3) turn_three turn_three (by decide) hn hd
    · exact seed (d := 10) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 31) turn_three turn_31 (by decide) hn hd
    · exact seed (d := 14) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 127) turn_three turn_127 (by decide) hn hd
    · exact seed (d := 15) (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 151) turn_31 turn_151 (by decide) hn hd
    · exact seed (d := 16) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 257) turn_three turn_257 (by decide) hn hd
    · exact seed (d := 22) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 683) turn_three turn_683 (by decide) hn hd
    · exact seed (d := 25) (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 601) turn_31 turn_601 (by decide) hn hd
    · exact seed (d := 26) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 8191) turn_three turn_8191 (by decide) hn hd
    · exact seed (d := 35) (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 71) turn_31 turn_71 (by decide) hn hd
    · exact seed (d := 58) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 233) turn_three turn_233 (by decide) hn hd
    · exact seed (d := 63) (by norm_num : Nat.Prime 73) (by norm_num : Nat.Prime 127) turn_73 turn_127 (by decide) hn hd
    · exact seed (d := 65) (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 8191) turn_31 turn_8191 (by decide) hn hd
    · exact seed (d := 74) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 1777) turn_three turn_1777 (by decide) hn hd
    · exact seed (d := 86) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 9719) turn_three turn_9719 (by decide) hn hd
    · exact seed (d := 91) (by norm_num : Nat.Prime 127) (by norm_num : Nat.Prime 8191) turn_127 turn_8191 (by decide) hn hd
    · exact seed (d := 106) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 6361) turn_three turn_6361 (by decide) hn hd
    · exact seed (d := 117) (by norm_num : Nat.Prime 73) (by norm_num : Nat.Prime 8191) turn_73 turn_8191 (by decide) hn hd
    · exact seed (d := 118) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 2833) turn_three turn_2833 (by decide) hn hd
    · exact seed (d := 119) (by norm_num : Nat.Prime 127) (by norm_num : Nat.Prime 239) turn_127 turn_239 (by decide) hn hd
    · exact seed (d := 145) (by norm_num : Nat.Prime 31) (by norm_num : Nat.Prime 233) turn_31 turn_233 (by decide) hn hd
    · exact seed (d := 146) (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 439) turn_three turn_439 (by decide) hn hd
  exact ⟨quarter ht,simultaneous (by omega) ht⟩

#print axioms extra
end E31.Double


