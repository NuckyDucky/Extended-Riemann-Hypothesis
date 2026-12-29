import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
The selected definitions and proofs follow OrbPullback.
The source ledger identifies the original modules and the retained declarations.
The arithmetic scale, band and prime APIs come from OpenAI math, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

noncomputable section
namespace PrimeOrb.Pullback
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
open Real OAI.NumberTheory.ExtendedRiemannHypothesis Primes
variable {q : ℕ} {P : ScaleParams}

theorem lower {s : Scale q P} {u : ℝ} (hu : u ∈ s.H.carrier) {p : Nat.Primes}
    (hp : p ∈ s.core.primes (u/s.X)) :
    (s.m:ℝ)^2 * (s.b:ℝ)^98 ≤ (p.val:ℝ) := by
  have h := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
  have g := h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (s.regH.subset hu).2 s.X_pos.le) (Nat.cast_nonneg _))
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hb s.X_pos,one_mul,s.X_eq] at g
  apply (mul_le_mul_iff_left₀ (pow_pos hb 2)).mp
  convert g using 1 <;> ring

theorem escape {s : Scale q P} {u : ℝ} (hu : u ∈ s.H.carrier) {p : Nat.Primes}
    (hp : p ∈ s.core.primes (u/s.X)) : s.m ≤ p.val := by
  have h : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have g : (1:ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  have e : (s.m:ℝ) ≤ (p.val:ℝ) :=
    (le_self_pow₀ g (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h)).trans (lower hu hp))
  exact_mod_cast e

end PrimeOrb.Pullback
end
#print axioms PrimeOrb.Pullback.lower
#print axioms PrimeOrb.Pullback.escape
