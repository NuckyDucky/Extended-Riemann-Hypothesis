import PrimeHornRankArrivals

namespace PrimeHorn

def greenList (n : ℕ) := ((primesBelow (n+1)).filter (· != 23)).filter
  fun p => cubicRootCount p == 3

def threeRoots (p a b c : ℕ) : Prop := p.Prime ∧ a < b ∧ b < c ∧ c < p ∧
  (a^3+p-(a+1))%p = 0 ∧ (b^3+p-(b+1))%p = 0 ∧ (c^3+p-(c+1))%p = 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem blind151 :
    greenList 151 = [59,101] ∧
    ((primesBelow 152).filter (fun p => p != 23 && cubicRootCount p == 0)) =
      [2,3,13,29,31,41,47,71,73,127,131,139,151] ∧
    threeRoots 307 50 100 157 ∧
    threeRoots 317 39 132 146 ∧
    threeRoots 347 43 324 327 ∧
    threeRoots 449 56 194 199 ∧
    threeRoots 463 65 133 265 := by
  unfold threeRoots
  decide +kernel

theorem rank_of_disjoint_witnesses {α : Type*} [DecidableEq α]
    (old fresh through : Finset α) (ho : old ⊆ through) (hf : fresh ⊆ through)
    (hd : Disjoint old fresh) {j : ℕ} (hj : j ≤ old.card + fresh.card) :
    j ≤ through.card := by
  rw [← Finset.card_union_of_disjoint hd] at hj
  exact hj.trans (Finset.card_le_card (Finset.union_subset ho hf))

def normAt (y : ℤ) : ℕ := ((y^3-70*y-1)^2+23*(3*y^2-24)^2).natAbs

theorem prefix_norm_collisions :
    Nat.gcd (normAt (31-139)) (normAt (3-2)) = 307 ∧
    Nat.gcd (normAt (13-47)) (normAt (131-151)) = 49*317 ∧
    Nat.gcd (normAt (3-41)) (normAt (29-31)) = 347 ∧
    Nat.gcd (normAt (73-127)) (normAt (131-47)) = 449 ∧
    Nat.gcd (normAt (47-131)) (normAt (13-29)) = 463 := by decide +kernel

end PrimeHorn
#print axioms PrimeHorn.blind151
#print axioms PrimeHorn.rank_of_disjoint_witnesses
#print axioms PrimeHorn.prefix_norm_collisions
