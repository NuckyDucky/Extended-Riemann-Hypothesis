import LiuPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An arithmetic form of the input using just the total and split masses. -/
noncomputable section
namespace FieldTarget.LiuDifference
open LiuPrime Filter Real NumberField Topology
open scoped Classical

def term (δ T : ℝ) (i : ℕ) (p : Nat.Primes) : ℝ :=
  (((p.val:ℝ)-1) / p.val^2 * log p.val) *
    gaussian (δ^2/10^12*T) (log p.val - (T - (i:ℝ)/T))

def total (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) : ℝ := ∑ p ∈ P, a p

variable (K : Type) [Field K] [NumberField K]

def splitMass (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) : ℝ :=
  ∑ p ∈ P, if Split K p then a p else 0

def nonsplit (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) : ℝ :=
  ∑ p ∈ P, if Split K p then 0 else a p

def scale : ℝ := 2 * (1 - theta / Module.finrank ℚ K)

theorem theta_range : 0 < theta ∧ theta < 1/2 := by
  unfold theta
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]⟩

theorem positive : 0 < scale K := by
  have h : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  unfold scale
  linarith [div_le_self theta_range.1.le h,theta_range.2]

def discrepancy (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) : ℝ :=
  (total P a - 1) - theta * (splitMass K P a - 1 / Module.finrank ℚ K)

omit [NumberField K] in
theorem partition (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    splitMass K P a + nonsplit K P a = total P a := by
  rw [splitMass,nonsplit,total,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by split <;> simp_all

theorem mixture (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    discrepancy K P a = (1-theta) * (total P a - 1) +
      theta * (nonsplit K P a - (1 - 1 / Module.finrank ℚ K)) := by
  unfold discrepancy
  rw [← partition K P a]
  ring

/-- A common one-sided bound for total and nonsplit suffices. -/
theorem upper {P : Finset Nat.Primes} {a : Nat.Primes → ℝ} {E : ℝ}
    (hall : total P a - 1 ≤ E)
    (hother : nonsplit K P a - (1 - 1 / Module.finrank ℚ K) ≤ E) :
    discrepancy K P a ≤ E := by
  rw [mixture]
  calc
    _ ≤ (1-theta)*E + theta*E := add_le_add
      (mul_le_mul_of_nonneg_left hall (by linarith [theta_range.2]))
      (mul_le_mul_of_nonneg_left hother theta_range.1.le)
    _ = E := by ring

/-- A failure selects a positive excess, at this very shift. -/
theorem excess {P : Finset Nat.Primes} {a : Nat.Primes → ℝ} {E : ℝ}
    (h : E < discrepancy K P a) :
    E < total P a - 1 ∨ E < nonsplit K P a - (1 - 1 / Module.finrank ℚ K) := by
  by_cases ht : total P a - 1 ≤ E
  · exact Or.inr (lt_of_not_ge (fun hn => h.not_ge (upper K ht hn)))
  · exact Or.inl (lt_of_not_ge ht)

theorem normalize (P : Finset Nat.Primes) (δ T : ℝ) (i : ℕ) :
    (∑ p ∈ P, weight K p * gaussian (δ^2/10^12*T) (log p.val - (T - (i:ℝ)/T))) *
        scale K = discrepancy K P (term δ T i) + 1/2 * scale K := by
  have he : (∑ p ∈ P, weight K p * gaussian (δ^2/10^12*T) (log p.val - (T - (i:ℝ)/T))) *
      scale K = total P (term δ T i) - theta * splitMass K P (term δ T i) := by
    rw [total,splitMass,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    unfold weight term
    rw [show 2 * (1 - theta / Module.finrank ℚ K) = scale K from rfl]
    rw [mul_right_comm,div_mul_cancel₀ _ (positive K).ne']
    split <;> ring
  rw [he,discrepancy,scale]
  ring

def Bound : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, (∀ p, p ∈ P ↔ |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000) ∧
    discrepancy K P (term δ T i) ≤ C * exp ((-1/2+3*δ)*T)

theorem iff_test : Bound K ↔ LiuPrime.Test K := by
  constructor
  · intro h
    apply h.mono
    rintro δ ⟨C,hC⟩
    refine ⟨C / scale K,hC.mono ?_⟩
    intro T good i hi
    obtain ⟨P,hP,hb⟩ := good i hi
    refine ⟨P,hP,(mul_le_mul_iff_left₀ (positive K)).mp ?_⟩
    rw [normalize,add_mul,mul_right_comm (C / scale K),div_mul_cancel₀ _ (positive K).ne']
    linarith only [hb]
  · intro h
    apply h.mono
    rintro δ ⟨C,hC⟩
    refine ⟨C * scale K,hC.mono ?_⟩
    intro T good i hi
    obtain ⟨P,hP,hb⟩ := good i hi
    refine ⟨P,hP,?_⟩
    have h' := mul_le_mul_of_nonneg_right hb (positive K).le
    rw [normalize,add_mul,mul_right_comm C] at h'
    linarith only [h']

end FieldTarget.LiuDifference

#print axioms FieldTarget.LiuDifference.mixture
#print axioms FieldTarget.LiuDifference.excess
#print axioms FieldTarget.LiuDifference.iff_test
