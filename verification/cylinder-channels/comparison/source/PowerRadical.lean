import OAI.NumberTheory.ABC.Basic

namespace FieldTarget.PowerRadical
open OAI.NumberTheory.ABC
open Finset

def difference (A B k : ℕ) : ℕ :=
  max (A^k) (B^(2*k)) - min (A^k) (B^(2*k))

theorem disjoint_products {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T) :
    0 < (∏ p ∈ S, p) ∧ 0 < (∏ p ∈ T, p) ∧ Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ T, p) := by
  refine ⟨prod_pos fun p hp => (hS p hp).pos, prod_pos fun p hp => (hT p hp).pos, ?_⟩
  have aux (U : Finset ℕ) (x : ℕ) (h : ∀ p ∈ U, Nat.Coprime p x) :
      Nat.Coprime (∏ p ∈ U, p) x := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p U hp ih =>
      rw [prod_insert hp]
      exact (h p (mem_insert_self ..)).mul_left (ih fun q hq => h q (mem_insert_of_mem hq))
  refine aux S _ fun p hp => (aux T p fun q hq => ?_).symm
  exact (Nat.coprime_primes (hT q hq) (hS p hp)).mpr fun e =>
    Finset.disjoint_left.mp hd hp (e ▸ hq)

theorem radical_le {n : ℕ} (hn : 0 < n) : radical n ≤ n := by
  have h := Multiset.toFinset_prod_dvd_prod (n.primeFactorsList : Multiset ℕ)
  rw [Multiset.prod_coe, Nat.prod_primeFactorsList hn.ne'] at h
  exact Nat.le_of_dvd hn h

theorem radical_mul_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    radical (x*y) ≤ radical x * radical y := by
  unfold radical
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (prod_pos fun p hp => ?_)
  exact (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos

theorem powered_bound (habc : Conjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ A B k : ℕ, 0 < A → 0 < B → A.Coprime B → 0 < k → A ≠ B^2 →
      ((max A (B^2) : ℕ) : ℝ)^k ≤
        K * ((A:ℝ)*B*radical (difference A B k))^(1+ε) := by
  obtain ⟨K,hK,habc'⟩ := habc ε hε
  refine ⟨K,hK,fun A B k hA hB hc hk hne => ?_⟩
  let x := A^k
  let y := B^(2*k)
  let D := difference A B k
  have hx : 0 < x := pow_pos hA _
  have hy : 0 < y := pow_pos hB _
  have hxy : x ≠ y := by
    change A^k ≠ B^(2*k)
    rw [pow_mul]
    exact fun h => hne (Nat.pow_left_injective hk.ne' h)
  have hcop : x.Coprime y := hc.pow _ _
  have hmin : min x y < max x y := by omega
  have hD : 0 < D := Nat.sub_pos_of_lt hmin
  have he : min x y + D = max x y := Nat.add_sub_of_le hmin.le
  have hm : (min x y).Coprime (max x y) := by
    rcases le_total x y with h|h
    · rwa [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact hcop.symm
  have hh := habc' _ _ _ (lt_min hx hy) hD (hx.trans_le (le_max_left x y)) he
    ((Nat.coprime_sub_self_right hmin.le).mpr hm)
  have heq : min x y * D * max x y = x * y * D := by
    rw [mul_right_comm]
    rcases le_total x y with h|h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm y x]
  have hmax : max x y = (max A (B^2))^k := by
    dsimp only [x,y]
    rw [pow_mul]
    exact (monotone_nat_of_le_succ (fun n => Nat.pow_le_pow_left (Nat.le_succ n) k)).map_max.symm
  have hrad : radical (x*y*D) ≤ A * B * radical D := by
    refine (radical_mul_le (Nat.mul_pos hx hy) hD).trans (Nat.mul_le_mul_right _ ?_)
    refine (radical_mul_le hx hy).trans ?_
    have h1 : radical x = radical A := by unfold radical x; rw [Nat.primeFactors_pow _ hk.ne']
    have h2 : radical y = radical B := by
      unfold radical y
      rw [Nat.primeFactors_pow _ (by omega)]
    rw [h1,h2]
    exact Nat.mul_le_mul (radical_le hA) (radical_le hB)
  rw [heq, hmax, Nat.cast_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) (by positivity)) hK.le)

theorem radical_lower (habc : Conjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ A B k : ℕ, 0 < A → 0 < B → A.Coprime B → 0 < k → A ≠ B^2 →
      ((((max A (B^2) : ℕ) : ℝ)^k / K)^((1+ε)⁻¹)) / ((A:ℝ)*B) ≤
        (radical (difference A B k) : ℝ) := by
  obtain ⟨K,hK,hbound⟩ := powered_bound habc ε hε
  refine ⟨K,hK,fun A B k hA hB hc hk hne => ?_⟩
  have h := hbound A B k hA hB hc hk hne
  rw [mul_comm K] at h
  apply (div_le_iff₀ (by positivity : 0 < (A:ℝ)*B)).mpr
  rw [mul_comm (radical _ : ℝ)]
  refine (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hK).mpr h)
    (by positivity : 0 ≤ (1+ε)⁻¹)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by positivity), Real.rpow_one]

end FieldTarget.PowerRadical
#print axioms FieldTarget.PowerRadical.disjoint_products
#print axioms FieldTarget.PowerRadical.radical_le
#print axioms FieldTarget.PowerRadical.radical_mul_le
#print axioms FieldTarget.PowerRadical.powered_bound
#print axioms FieldTarget.PowerRadical.radical_lower
