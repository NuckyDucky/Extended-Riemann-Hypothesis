import LiuAverage
import LiuAverageFactorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Dvd

/-!
A single cleaned factorial row selects the open-closed dyadic interval.
The product of arbitrary selected norms need never be materialized.
-/
noncomputable section
namespace FieldTarget.LiuAverage.Angular
open Nat Chebyshev Finset Real

theorem lcm_height (X : ℕ) : Real.log (lcmUpto X : ℝ) ≤ (X:ℝ)*Real.log 4 := by
  rw [← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi, Nat.floor_natCast]
  refine le_trans ?_ (FieldTarget.LiuAverage.psi_bound X)
  exact sum_le_sum_of_subset_of_nonneg
    (by intro n hn; simp only [mem_Ioc] at hn; exact mem_range.mpr (by omega))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

def sieve (X : ℕ) := X.centralBinom / X.centralBinom.gcd (lcmUpto X ^ 2)

theorem sieve_pos (X : ℕ) : 0 < sieve X :=
  Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos X) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (Nat.centralBinom_pos X))

theorem sieve_le (X : ℕ) : sieve X ≤ 4 ^ X :=
  (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow X)

theorem sieve_factor {p : ℕ} (hp : p.Prime) (X : ℕ) :
    (sieve X).factorization p = if X < p ∧ p ≤ 2*X then 1 else 0 := by
  have hle : X.centralBinom.factorization p ≤ Nat.log p (2*X) := by
    rw [← factorization_lcmUpto _ hp]
    exact (Nat.factorization_le_iff_dvd (Nat.centralBinom_pos X).ne'
      (lcmUpto_ne_zero _)).mpr (choose_dvd_lcmUpto (by omega : X ≤ 2*X)) p
  rw [sieve,Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (Nat.centralBinom_pos X).ne' (pow_ne_zero _ (lcmUpto_ne_zero X)),
    Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_lcmUpto _ hp]
  by_cases h : X < p
  · rw [Nat.log_of_lt h]
    by_cases h' : p ≤ 2*X
    · have hdiv : p ∣ X.centralBinom := hp.dvd_choose h (by omega) h'
      have hlo := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos X).ne').mp hdiv
      have hu : X.centralBinom.factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (by nlinarith [hp.two_le] : 2*X < p^2)
      simp [h,h']; omega
    · rw [Nat.log_of_lt (not_le.mp h')] at hle
      simp [h']; omega
  · have hpos := Nat.log_pos hp.one_lt (le_of_not_gt h)
    have hm : 2*X ≤ X*p := by nlinarith [hp.two_le]
    have h1 := Nat.log_mono_right (b := p) hm
    rw [Nat.log_mul_base hp.one_lt (by have := hp.two_le; omega)] at h1
    simp only [h,false_and,ite_false]
    omega

theorem dvd_sieve {p : ℕ} (hp : p.Prime) (X : ℕ) :
    p ∣ sieve X ↔ X < p ∧ p ≤ 2*X := by
  rw [hp.dvd_iff_one_le_factorization (sieve_pos X).ne', sieve_factor hp]
  split <;> simp_all

def clean (X D : ℕ) := (sieve X).gcd D

theorem clean_pos (X D : ℕ) : 0 < clean X D :=
  Nat.gcd_pos_of_pos_left _ (sieve_pos X)

theorem clean_height (X D : ℕ) : Real.log (clean X D : ℝ) ≤ (X:ℝ)*Real.log 4 := by
  have h := (Nat.le_of_dvd (sieve_pos X) (Nat.gcd_dvd_left (sieve X) D)).trans (sieve_le X)
  rw [← Real.log_pow]
  exact log_le_log (by exact_mod_cast clean_pos X D) (by exact_mod_cast h)

theorem clean_dvd_iff {p : ℕ} (hp : p.Prime) (X D : ℕ) :
    p ∣ clean X D ↔ (X < p ∧ p ≤ 2*X) ∧ p ∣ D := by
  rw [clean, Nat.dvd_gcd_iff,dvd_sieve hp]

/-- Inserting the next norm after a modular reduction preserves the gcd. -/
theorem clean_mod (X D : ℕ) : clean X (D % sieve X) = clean X D := by
  unfold clean
  rw [Nat.gcd_rec (sieve X) D, Nat.gcd_comm (D % sieve X)]

theorem modular_step (X D N : ℕ) :
    clean X ((D % sieve X * N) % sieve X) = clean X (D*N) := by
  rw [Nat.mod_mul_mod,clean_mod]

theorem step_size (X D N : ℕ) (hN : N ≤ 2*X) :
    D % sieve X * N ≤ 4^X * (2*X) :=
  Nat.mul_le_mul ((Nat.mod_lt D (sieve_pos X)).le.trans (sieve_le X)) hN

theorem selector {α : Type*} (A : Finset α) (N : α → ℕ) {X p : ℕ}
    (ha : ∀ a ∈ A, X < N a ∧ N a ≤ 2*X) (hp : p.Prime) :
    p ∣ clean X (∏ a ∈ A, N a) ↔ ∃ a ∈ A, N a = p := by
  rw [clean_dvd_iff hp,hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨⟨hl,_⟩,a,hA,hd⟩
    obtain ⟨h₁,h₂⟩ := ha a hA
    refine ⟨a,hA,?_⟩
    obtain ⟨k,hk⟩ := hd
    have hk1 : k < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have : k = 1 := by
      by_contra h
      rw [show k = 0 by omega,mul_zero] at hk
      omega
    simp [hk,this]
  · rintro ⟨a,hA,rfl⟩
    exact ⟨ha a hA,a,hA,dvd_refl _⟩

/-- Outside the annulus no hypothesis on the row is needed. -/
theorem no_leak {p : ℕ} (hp : p.Prime) (X D M : ℕ) (hout : ¬ (X < p ∧ p ≤ 2*X)) :
    (M.gcd (clean X D)).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact hout ((clean_dvd_iff hp X D).mp (Nat.dvd_gcd_iff.mp h).2).1

end FieldTarget.LiuAverage.Angular
end
#print axioms FieldTarget.LiuAverage.Angular.lcm_height
#print axioms FieldTarget.LiuAverage.Angular.sieve_factor
#print axioms FieldTarget.LiuAverage.Angular.clean_height
#print axioms FieldTarget.LiuAverage.Angular.modular_step
#print axioms FieldTarget.LiuAverage.Angular.step_size
#print axioms FieldTarget.LiuAverage.Angular.selector
#print axioms FieldTarget.LiuAverage.Angular.no_leak
