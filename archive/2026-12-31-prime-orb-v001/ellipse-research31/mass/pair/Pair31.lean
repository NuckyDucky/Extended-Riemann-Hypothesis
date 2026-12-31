import Mass31
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

noncomputable section
namespace E31.Pair
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open S3Windows

theorem turn {p : ℕ} (hp : p.Prime) (h : 23 < p) {x y : ℤ}
    (hb : B (x,y) = p) : coeff true p = -1 ∧ coeff false p = 2 := by
  have h₂ : ¬ (p : ℤ) ∣ 2 := fun hd => by
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
    omega
  have h₂₃ : ¬ (p : ℤ) ∣ 23 := fun hd => by
    have := Int.le_of_dvd (by decide : (0:ℤ)<23) hd
    omega
  have hr := first_regular hp (from_other
    (other_balance (Nat.prime_iff_prime_int.mp hp) h₂ h₂₃ hb))
  rw [hr.1, hr.2]
  norm_num [paint, parity]

theorem counts {n : ℕ} (hn : n ≠ 0) :
    (reps A n : ℝ) = (2*coeff false n + 4*coeff true n)/3 ∧
    (reps B n : ℝ) = (2*coeff false n - 2*coeff true n)/3 := by
  rw [Mass.count hn, coeff_at true hn]
  simp only [raw, ite_true, FieldTarget.CylinderThesis.Ellipse.diff]
  push_cast
  constructor <;> ring

theorem two_turns {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hp' : 23 < p) (hq' : 23 < q) {x y u v : ℤ} (hpB : B (x,y) = p) (hqB : B (u,v) = q) :
    coeff true (p*q) = 1 ∧ coeff false (p*q) = 4 ∧
    reps A ↑(p*q : ℕ) = 4 ∧ reps B ↑(p*q : ℕ) = 2 := by
  obtain ⟨hs,hm⟩ := turn hp hp' hpB
  obtain ⟨ht,hk⟩ := turn hq hq' hqB
  have e : coeff true (p*q) = 1 := by
    rw [(multiplicative true).map_mul_of_coprime hc, hs, ht]
    norm_num
  have d : coeff false (p*q) = 4 := by
    rw [(multiplicative false).map_mul_of_coprime hc, hm, hk]
    norm_num
  obtain ⟨ha,hb⟩ := counts (mul_ne_zero hp.ne_zero hq.ne_zero)
  rw [e,d] at ha hb
  norm_num at ha hb
  exact ⟨e,d,by exact_mod_cast ha,by exact_mod_cast hb⟩

theorem mass_zero {n : ℕ} (hn : n ≠ 0) (he : coeff false n = 0) :
    coeff true n = 0 ∧ reps A n = 0 ∧ reps B n = 0 := by
  rw [Mass.count hn] at he
  have ha : 0 ≤ (reps A n : ℝ) := by unfold reps; positivity
  have hb : 0 ≤ (reps B n : ℝ) := by unfold reps; positivity
  have a : reps A n = 0 := by exact_mod_cast (show (reps A n : ℝ) = 0 by linarith)
  have b : reps B n = 0 := by exact_mod_cast (show (reps B n : ℝ) = 0 by linarith)
  refine ⟨?_,a,b⟩
  rw [coeff_at true hn]
  simp [raw, FieldTarget.CylinderThesis.Ellipse.diff, a, b]

theorem at_89 : coeff false 89 = 0 := by
  rw [Mass.prime_value (by norm_num : Nat.Prime 89)]
  change 1 + (Eps.diff 89 : ℝ) = 0
  norm_num [Eps.diff, Eps.pref, Eps.table]

theorem at_11 :
    coeff true (2^11-1) = 0 ∧ coeff false (2^11-1) = 0 ∧
    reps A ↑(2^11-1 : ℕ) = 0 ∧ reps B ↑(2^11-1 : ℕ) = 0 := by
  have h : coeff false (2^11-1) = 0 := by
    rw [show 2^11-1 = (23*89 : ℕ) by decide, (multiplicative false).map_mul_of_coprime
      (by decide : Nat.Coprime 23 89), at_89, mul_zero]
  exact ⟨(mass_zero (by decide) h).1, h, (mass_zero (by decide) h).2⟩

theorem prime_178481 : Nat.Prime 178481 := by norm_num

theorem at_23 :
    coeff true (2^23-1) = 1 ∧ coeff false (2^23-1) = 4 ∧
    reps A ↑(2^23-1 : ℕ) = 4 ∧ reps B ↑(2^23-1 : ℕ) = 2 := by
  rw [show 2^23-1 = (47*178481 : ℕ) by decide]
  exact two_turns (by norm_num : Nat.Prime 47) prime_178481 (by decide)
    (by decide) (by decide) (x := -4) (y := 3) (u := 166) (v := 177)
    (by decide) (by decide)

#print axioms turn
#print axioms counts
#print axioms two_turns
#print axioms mass_zero
#print axioms at_89
#print axioms at_11
#print axioms prime_178481
#print axioms at_23
end E31.Pair
