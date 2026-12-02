import DyadicPrimeBox
import PrimeHornFlip829
import Mathlib.Data.Nat.Log

/-! Negative Frobenius partners on the prime-residue marking set. -/
namespace FieldTarget.CylinderWindows

/-- A negative partner hits a marked residue exactly when the modulus divides
the ordinary positive sum. This identity also covers wraparound. -/
theorem neg_partner_eq_iff (M p e q r : ℕ) :
    -((p : ZMod M)^e * q) = r ↔ M ∣ p^e * q + r := by
  rw [neg_eq_iff_add_eq_zero, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add,
    ZMod.natCast_eq_zero_iff]

/-- One modulus protects all of the signed prime-residue paths through depth
t at this cutoff. The positive branch uses the existing prime-tag theorem. -/
theorem signed_short_partners {M x t p q r e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpx : p ≤ x) (hqx : q ≤ x) (hrx : r ≤ x) (he : 0 < e) (het : e ≤ t)
    (hM : x^(t+1) + x < M) :
    ((p : ZMod M)^e * q ≠ r) ∧ (-((p : ZMod M)^e * q) ≠ r) := by
  have hx : 1 ≤ x := hp.one_lt.le.trans hpx
  constructor
  · intro h
    have hc : ((p^e * q : ℕ) : ZMod M) = (r : ZMod M) := by
      simpa only [Nat.cast_pow, Nat.cast_mul] using h
    exact SexticPrimeBox.no_short_prime_tag_return hp hq hr hpx hqx hrx he het
      (by omega : x^(t+1) < M) ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hc)
  · intro h
    have hpow : p^e * q ≤ x^(t+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul ((pow_le_pow_left' hpx _).trans (pow_le_pow_right' hx het)) hqx
    have hpos : 0 < p^e * q + r := Nat.add_pos_right _ hr.pos
    have hle := Nat.le_of_dvd hpos ((neg_partner_eq_iff M p e q r).mp h)
    omega

/-- A one-step collision between actual cycle-prime marks at one level
disappears at the next level. -/
theorem negative_partner_31_73_41 :
    (PrimeHorn.cubicMove 31).coefficient = 1 ∧
    (PrimeHorn.cubicMove 73).coefficient = 1 ∧
    (PrimeHorn.cubicMove 41).coefficient = 1 ∧
    -((31 : ZMod 256) * 73) = 41 ∧ -((31 : ZMod 512) * 73) ≠ 41 := by
  decide +kernel

/-- All prime marks up to x, both signs and every positive step through t. -/
def AvoidsShortPartners (x t M : ℕ) : Prop :=
  ∀ p q r e : ℕ, p.Prime → q.Prime → r.Prime →
    p ≤ x → q ≤ x → r ≤ x → 0 < e → e ≤ t →
    ((p : ZMod M)^e * q ≠ r) ∧ (-((p : ZMod M)^e * q) ≠ r)

/-- Explicit cost of the no-wrap marking scheme, valid at every cutoff. -/
theorem dyadic_avoids_short_partners {x : ℕ} (hx : 0 < x) (t : ℕ) :
    ∃ k : ℕ, 2^k ≤ 2 * (x^(t+1) + x) ∧ AvoidsShortPartners x t (2^k) := by
  let B := x^(t+1) + x
  have hB : 0 < B := Nat.add_pos_right _ hx
  refine ⟨(Nat.log 2 B).succ, ?_, ?_⟩
  · rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hB.ne')
  · exact fun _ _ _ _ hp hq hr hpx hqx hrx he het ↦
      signed_short_partners hp hq hr hpx hqx hrx he het
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B)

/-- Arbitrarily long finite collision tests can pass even on an actual sextic
window whose entire positive smaller volume is created by a green join. -/
theorem avoids_short_partners_with_positive_join (t : ℕ) :
    ∃ k : ℕ, AvoidsShortPartners 853 t (2^k) ∧
      PrimeHorn.negBlock (Real.log 821) (Real.log 829) = 0 ∧
      PrimeHorn.posBlock (Real.log 829) (Real.log 853) = 0 ∧
      0 < min (PrimeHorn.posBlock (Real.log 821) (Real.log 853))
        (PrimeHorn.negBlock (Real.log 821) (Real.log 853)) := by
  obtain ⟨k, _, h⟩ := dyadic_avoids_short_partners (x := 853) (by decide) t
  exact ⟨k, h, PrimeHorn.Flip829.zero_local_minima_positive_join⟩

#print axioms neg_partner_eq_iff
#print axioms signed_short_partners
#print axioms negative_partner_31_73_41
#print axioms dyadic_avoids_short_partners
#print axioms avoids_short_partners_with_positive_join

end FieldTarget.CylinderWindows
