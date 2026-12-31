import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace PrimeOrb.HalfKernel31
open Finset Polynomial
noncomputable section
variable {ι : Type*}
def m (s : Finset ι) (z c : ι → ℂ) (l : ℤ) : ℂ := ∑ i ∈ s, c i * (z i)^l

variable {s : Finset ι} {z : ι → ℂ} {d : ℕ} {P : ℂ[X]}

/-- Pair an arbitrary test polynomial with the translated moment sequence. -/
theorem pairing (c : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) :
    ∑ k ∈ range (2*d+1), P.coeff k * m s z c ((k:ℤ)-d) =
      ∑ i ∈ s, c i * (z i)^(-(d:ℤ)) * P.eval (z i) := by
  unfold m
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hp)),Finset.mul_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [sub_eq_add_neg,zpow_add₀ (hz i hi),zpow_natCast]
  ring

theorem annihilate (c : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0) :
    ∑ k ∈ range (2*d+1), P.coeff k * m s z c ((k:ℤ)-d) = 0 := by
  rw [pairing c hz hp]
  exact sum_eq_zero fun i hi => by rw [he i hi,mul_zero]

variable {c : ι → ℂ}
theorem central (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0)
    (hd : P.coeff d≠0)
    (hm : ∀ l : ℤ, l≠0 → |l| ≤ (d:ℤ) → m s z c l=0) :
    m s z c 0=0 := by
  have e := annihilate c hz hp he
  rw [sum_eq_single_of_mem d (mem_range.mpr (by omega)),sub_self] at e
  · exact (mul_eq_zero.mp e).resolve_left hd
  · intro k hk hkd
    have h := mem_range.mp hk
    rw [hm _ (by omega) (abs_le.mpr (by omega)),mul_zero]

theorem central_pm (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0)
    (hd : P.coeff d≠0)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ d → m s z c k=0 ∧ m s z c (-(k:ℤ))=0) :
    m s z c 0=0 := by
  apply central hz hp he hd
  intro l hl hb
  have h := abs_le.mp hb
  rcases lt_or_gt_of_ne hl with hn|hn
  · have e : l= -(((-l).toNat:ℕ):ℤ) := by omega
    rw [e]
    exact (hm _ (by omega) (by omega)).2
  · have e : l=(l.toNat:ℤ) := by omega
    rw [e]
    exact (hm _ (by omega) (by omega)).1

/-- The full window even accommodates one extra point. -/
theorem recover (hz : ∀ i ∈ s, z i ≠ 0) (hinj : Set.InjOn z (s : Set ι))
    (hs : s.card ≤ 2*d+1)
    (hm : ∀ l : ℤ, |l| ≤ (d:ℤ) → m s z c l=0) :
    ∀ i ∈ s, c i=0 := by
  classical
  intro i hi
  let Q : ℂ[X] := ∏ j ∈ s.erase i, (X-C (z j))
  have hq : Q.degree ≤ ↑(2*d:ℕ) := by
    apply degree_le_of_natDegree_le
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (z j))]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    have e := card_erase_add_one hi
    omega
  have hn : Q.eval (z i)≠0 := by
    unfold Q
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr ?_
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr fun e => hne (hinj hj' hi e.symm)
  have eq := pairing c hz hq
  have he : (∑ k ∈ range (2*d+1), Q.coeff k*m s z c ((k:ℤ)-d))=0 := by
    apply sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    rw [hm _ (abs_le.mpr (by omega)),mul_zero]
  rw [he,sum_eq_single_of_mem i hi] at eq
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right hn)).resolve_right
      (zpow_ne_zero _ (hz i hi))
  · intro j hj hji
    unfold Q
    rw [eval_prod,prod_eq_zero (mem_erase.mpr ⟨hji,hj⟩) (by simp),mul_zero]

theorem all_zero (hz : ∀ i ∈ s, z i ≠ 0) (hinj : Set.InjOn z (s : Set ι))
    (hs : s.card ≤ 2*d)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0)
    (hd : P.coeff d≠0)
    (hm : ∀ l : ℤ, l≠0 → |l| ≤ (d:ℤ) → m s z c l=0) :
    ∀ i ∈ s, c i=0 := by
  apply recover hz hinj (Nat.le_succ_of_le hs)
  intro l hl
  by_cases h : l=0
  · subst l; exact central hz hp he hd hm
  · exact hm l h hl

#print axioms pairing
#print axioms annihilate
#print axioms central
#print axioms central_pm
#print axioms recover
#print axioms all_zero
end

end PrimeOrb.HalfKernel31
