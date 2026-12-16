import LiuParity

/-!
# Paired readings at odd cutoffs

Each odd cutoff and its double reconstruct the same mark at two.
The reconstruction cancels all odd prime powers, even with arbitrary paint.
The weighted identity therefore supplies a consistency check only.
-/

noncomputable section
namespace FieldTarget.LiuChecksum
open Finset ArithmeticFunction LiuParity
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Change in the painted parity sum when the cutoff advances to n. -/
def delta (x : ℕ → V) (n : ℕ) : V :=
  track (ink x) n - track (ink x) (n-1)

private theorem advance (x : ℕ → V) {n : ℕ} (hn : 0 < n) :
    LiuParity.count (ink x) n =
      LiuParity.count (ink x) (n-1) + ∑ d ∈ n.divisors, ink x d := by
  simpa only [Nat.sub_add_cancel hn] using LiuParity.step (ink x) (n-1)

/-- The only new prime power dividing twice an odd number is two. -/
theorem doubleMass (x : ℕ → V) {n : ℕ} (h : Odd n) :
    (∑ d ∈ (2*n).divisors, ink x d) = Real.log 2 • x 2 + ∑ d ∈ n.divisors, ink x d := by
  classical
  have hc := Nat.coprime_two_left.mpr h
  have aux (d : ℕ) : ink x d = if IsPrimePow d then ink x d else 0 := by
    by_cases hd : IsPrimePow d
    · simp [hd]
    · simp [hd, ink, vonMangoldt_eq_zero_iff.mpr hd]
  have cut (m : ℕ) : (∑ d ∈ m.divisors, ink x d) =
      ∑ d ∈ m.divisors with IsPrimePow d, ink x d := by
    rw [sum_filter]
    exact sum_congr rfl fun d _ => aux d
  rw [cut, cut n, Nat.mul_divisors_filter_prime_pow hc, filter_union,
    sum_union (Nat.disjoint_divisors_filter_isPrimePow hc), ← cut 2]
  simp [Nat.prime_two.divisors, ink, vonMangoldt_apply_prime Nat.prime_two]

/-- Every odd cutoff yields the same reading when paired with its double. -/
theorem paired (x : ℕ → V) {n : ℕ} (h : Odd n) :
    delta x (2*n) + delta x n = Real.log 2 • x 2 := by
  have ho := h
  obtain ⟨k,hk⟩ := ho
  have hn : 0 < n := by omega
  simp only [delta, recut, show (2*n)/2 = n by omega, show (2*n-1)/2 = n-1 by omega,
    show (n-1)/2 = n/2 by omega]
  rw [advance x (show 0 < 2*n by omega), advance x hn, doubleMass x h]
  abel

/-- Both sums use the weight at the original odd index. -/
theorem weighted (x : ℕ → V) (w : ℕ → ℝ) (S : Finset ℕ) (h : ∀ n ∈ S, Odd n) :
    (∑ n ∈ S, w n • delta x (2*n)) + (∑ n ∈ S, w n • delta x n) =
    (∑ n ∈ S, w n) • (Real.log 2 • x 2) := by
  rw [← sum_add_distrib, sum_smul]
  apply sum_congr rfl
  intro n hn
  rw [← smul_add, paired x (h n hn)]

/-- Changing paint away from two moves the readings in opposite directions. -/
theorem blindSpot (x y : ℕ → V) (hxy : x 2 = y 2) {n : ℕ} (h : Odd n) :
    delta x (2*n) - delta y (2*n) = -(delta x n - delta y n) := by
  have e : delta x (2*n) + delta x n = delta y (2*n) + delta y n :=
    (paired x h).trans (by rw [hxy]; exact (paired y h).symm)
  rw [eq_sub_iff_add_eq.mpr e]
  abel

/-- At odd primes the doubled reading complements the actual weighted prime sum. -/
theorem primeWindow (x : ℕ → V) (w : ℕ → ℝ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (ho : ∀ p ∈ S, Odd p) :
    (∑ p ∈ S, w p • delta x (2*p)) + (∑ p ∈ S, w p • (Real.log p • x p)) =
    (∑ p ∈ S, w p) • (Real.log 2 • x 2) := by
  rw [← weighted x w S ho]
  congr 1
  apply sum_congr rfl
  intro p h
  rw [delta, unpaint x p (hp p h)]

end FieldTarget.LiuChecksum
end

#print axioms FieldTarget.LiuChecksum.doubleMass
#print axioms FieldTarget.LiuChecksum.paired
#print axioms FieldTarget.LiuChecksum.weighted
#print axioms FieldTarget.LiuChecksum.blindSpot
#print axioms FieldTarget.LiuChecksum.primeWindow
