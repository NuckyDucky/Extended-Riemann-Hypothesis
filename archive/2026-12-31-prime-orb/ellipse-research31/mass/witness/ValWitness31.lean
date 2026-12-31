import Eps31
import Mathlib.Tactic.Linarith

namespace E31.ValWitness
open E31.Eps

theorem epsilon_pow (p j : ℕ) : epsilon (p^j) = (epsilon p)^j := by
  induction j with
  | zero => simp [epsilon_eq]
  | succ j ih => rw [pow_succ, epsilon_mul, ih, pow_succ]

theorem exists_prime {n : ℕ} (hn : 0 < n) (he : epsilon n = -1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ Odd (multiplicity p n) := by
  have hm : epsilon.IsMultiplicative :=
    ⟨by simp [epsilon_eq], fun {_ _} _ => epsilon_mul _ _⟩
  by_contra h
  have hpos : 0 ≤ epsilon n := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization epsilon hm hn.ne']
    unfold Finsupp.prod
    apply Finset.prod_nonneg
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    change 0 ≤ epsilon (p ^ n.factorization p)
    rw [epsilon_pow]
    by_cases hneg : epsilon p = -1
    · have hno : ¬ Odd (multiplicity p n) := fun ho => h ⟨p,hp',hneg,ho⟩
      rw [Nat.multiplicity_eq_factorization hp'] at hno
      exact (Nat.not_odd_iff_even.mp hno).pow_nonneg _
    · apply pow_nonneg
      rw [epsilon_eq] at hneg ⊢
      let : Fact (Nat.Prime 23) := ⟨by decide⟩
      by_cases hz : ((p : ℤ) : ZMod 23) = 0
      · rw [(legendreSym.eq_zero_iff 23 _).mpr hz, Int.cast_zero]
      rcases legendreSym.eq_one_or_neg_one 23 hz with ht | ht
      · rw [ht, Int.cast_one]; exact zero_le_one
      · rw [ht, Int.cast_neg, Int.cast_one] at hneg
        contradiction
  linarith

#print axioms epsilon_pow
#print axioms exists_prime
end E31.ValWitness


