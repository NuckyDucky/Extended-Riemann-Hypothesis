import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Clear the first M rational coefficients a(n)/n with one denominator.
On the upper half-window the common gcd has an exact prime divisor test. -/

namespace SuperZetaResearch.LiuComparison

open Chebyshev Nat

def clearedWindowGcd (a : ℕ → ℕ) (M : ℕ) : ℕ :=
  Nat.gcd (lcmUpto M) ((Finset.Icc 1 M).gcd (fun n => (lcmUpto M / n) * a n))

theorem clearedWindowGcd_dvd (a : ℕ → ℕ) (M : ℕ) :
    clearedWindowGcd a M ∣ lcmUpto M := Nat.gcd_dvd_left _ _

theorem clearedWindowGcd_pos (a : ℕ → ℕ) (M : ℕ) :
    0 < clearedWindowGcd a M :=
  Nat.pos_of_dvd_of_pos (clearedWindowGcd_dvd a M) (lcmUpto_pos M)

theorem clearedWindowGcd_log_le (a : ℕ → ℕ) (M : ℕ) :
    Real.log (clearedWindowGcd a M) ≤ (Real.log 4+4)*M := by
  calc
    _ ≤ Real.log (lcmUpto M) := Real.log_le_log (by exact_mod_cast clearedWindowGcd_pos a M)
      (by exact_mod_cast Nat.le_of_dvd (lcmUpto_pos M) (clearedWindowGcd_dvd a M))
    _ = Chebyshev.psi M := (psi_eq_log_lcmUpto M).symm
    _ ≤ _ := psi_le_const_mul_self (by positivity)

private theorem window_denominator_single {p M : ℕ} (hp : p.Prime) (hl : p ≤ M)
    (hr : M < 2*p) : ¬ p^2 ∣ lcmUpto M := by
  rw [hp.pow_dvd_iff_le_factorization (lcmUpto_ne_zero M), factorization_lcmUpto M hp]
  have hpp : 2*p ≤ p*p := Nat.mul_le_mul_right p hp.two_le
  rw [Nat.log_eq_one_iff'.mpr ⟨hl, by omega⟩]
  decide

/-- The only denominator in 1,...,M containing p is n=p. Its valuation is one. -/
theorem clearedWindowGcd_prime_iff (a : ℕ → ℕ) {p M : ℕ} (hp : p.Prime)
    (hl : p ≤ M) (hr : M < 2*p) : p ∣ clearedWindowGcd a M ↔ p ∣ a p := by
  have hd (n : ℕ) (hn : n ∈ Finset.Icc 1 M) : n ∣ lcmUpto M :=
    Finset.dvd_lcm (f := id) hn
  have hpM : p ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hp.pos,hl⟩
  have hnot : ¬ p ∣ lcmUpto M / p := by
    rintro ⟨k,hk⟩
    apply window_denominator_single hp hl hr
    refine ⟨k, ?_⟩
    calc lcmUpto M = lcmUpto M / p * p := (Nat.div_mul_cancel (hd p hpM)).symm
         _ = p^2*k := by rw [hk]; ring
  constructor
  · intro hg
    have hall := Finset.dvd_gcd_iff.mp (hg.trans (Nat.gcd_dvd_right _ _))
    exact (hp.dvd_mul.mp (hall p hpM)).resolve_left hnot
  · intro h
    apply Nat.dvd_gcd (hd p hpM)
    apply Finset.dvd_gcd
    intro n hn
    by_cases he : n=p
    · subst n
      exact dvd_mul_of_dvd_right h _
    · have hnp : ¬ p ∣ n := by
        rintro ⟨k,rfl⟩
        obtain ⟨hne,hle⟩ := Finset.mem_Icc.mp hn
        have hk : k=0 ∨ k=1 ∨ 2≤k := by omega
        rcases hk with rfl | rfl | hk
        · simp at hne
        · simp at he
        · have := Nat.mul_le_mul_left p hk
          omega
      have hprod : p ∣ (lcmUpto M / n)*n := by
        rw [Nat.div_mul_cancel (hd n hn)]
        exact hd p hpM
      exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp hprod).resolve_right hnp) _

theorem clearedWindowGcd_square_free_at (a : ℕ → ℕ) {p M : ℕ} (hp : p.Prime)
    (hl : p ≤ M) (hr : M < 2*p) : ¬ p^2 ∣ clearedWindowGcd a M :=
  fun h => window_denominator_single hp hl hr (h.trans (clearedWindowGcd_dvd a M))

/-- Above sqrt M every multiple of p among the denominators tests its numerator. -/
theorem clearedWindowGcd_dvd_numerator (a : ℕ → ℕ) {p M n : ℕ} (hp : p.Prime)
    (hm : M<p*p) (hn : n ∈ Finset.Icc 1 M) (hpn : p ∣ n)
    (hg : p ∣ clearedWindowGcd a M) : p ∣ a n := by
  have hnD : n ∣ lcmUpto M := Finset.dvd_lcm (f := id) hn
  have hpM := (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hpn).trans (Finset.mem_Icc.mp hn).2
  have hsingle : ¬p^2 ∣ lcmUpto M := by
    rw [hp.pow_dvd_iff_le_factorization (lcmUpto_ne_zero M),factorization_lcmUpto M hp,
      Nat.log_eq_one_iff'.mpr ⟨hpM,hm⟩]
    decide
  have hnot : ¬p ∣ lcmUpto M / n := by
    intro h
    apply hsingle
    simpa only [pow_two,Nat.div_mul_cancel hnD] using Nat.mul_dvd_mul h hpn
  have hall := Finset.dvd_gcd_iff.mp (hg.trans (Nat.gcd_dvd_right _ _))
  exact (hp.dvd_mul.mp (hall n hn)).resolve_left hnot

#print axioms clearedWindowGcd_dvd
#print axioms clearedWindowGcd_pos
#print axioms clearedWindowGcd_log_le
#print axioms clearedWindowGcd_prime_iff
#print axioms clearedWindowGcd_square_free_at
#print axioms clearedWindowGcd_dvd_numerator

end SuperZetaResearch.LiuComparison
