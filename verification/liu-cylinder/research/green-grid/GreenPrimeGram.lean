import GreenWaveCell

/-! Prime columns of a common cell table. No division by window width. -/
namespace GreenPrimeGram
open Finset GreenWaveEnergy GreenWaveCell PrimeHorn FieldTarget DyadicPrimeWindow
open SuperZetaResearch.LiuComparison
noncomputable section
variable {ι α : Type*}

/-- Raw weighted covariance numerator. -/
def K (s : Finset ι) (h : ι → ℝ) (f : ι → α → ℝ) (p q : α) : ℝ :=
  (∑ i ∈ s, h i) * (∑ i ∈ s, h i * f i p * f i q) -
  (∑ i ∈ s, h i * f i p) * (∑ i ∈ s, h i * f i q)

theorem diagonal (s : Finset ι) (h : ι → ℝ) (f : ι → α → ℝ) (p : α) :
    K s h f p p = energy s h (fun i => f i p) := by
  simp only [K, energy, sq, mul_assoc]

theorem symm (s : Finset ι) (h : ι → ℝ) (f : ι → α → ℝ) (p q : α) :
    K s h f p q = K s h f q p := by
  unfold K
  congr 1
  · congr 1
    exact sum_congr rfl fun i _ => by ring
  · exact mul_comm _ _

theorem sum_K (s : Finset ι) (P : Finset α) (h : ι → ℝ) (f : ι → α → ℝ) :
    ∑ p ∈ P, ∑ q ∈ P, K s h f p q = energy s h (fun i => ∑ p ∈ P, f i p) := by
  have mass : (∑ i ∈ s, h i * ∑ p ∈ P, f i p) =
      ∑ p ∈ P, ∑ i ∈ s, h i * f i p := by
    simp only [mul_sum]
    exact sum_comm
  have second : (∑ i ∈ s, h i * (∑ p ∈ P, f i p)^2) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ i ∈ s, h i * f i p * f i q := by
    simp only [sq, ← mul_assoc, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring
  unfold energy
  have square (a : α → ℝ) : (∑ p ∈ P, a p)^2 = ∑ p ∈ P, a p * ∑ q ∈ P, a q := by
    rw [sq, sum_mul]
  rw [mass, second, square]
  simp only [K, sum_sub_distrib, mul_sum]

theorem quadratic_nonneg (s : Finset ι) (P : Finset α) (h : ι → ℝ)
    (f : ι → α → ℝ) (c : α → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) :
    0 ≤ ∑ p ∈ P, ∑ q ∈ P, c p * K s h f p q * c q := by
  let g := fun i p => f i p * c p
  have shift (p q : α) : c p * K s h f p q * c q = K s h g p q := by
    have aux : (∑ i ∈ s, h i * g i p * g i q) =
        (∑ i ∈ s, h i * f i p * f i q) * (c p * c q) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by unfold g; ring
    unfold K
    rw [aux]
    simp only [g, ← mul_assoc, ← sum_mul]
    ring
  simp only [shift, sum_K]
  exact energy_nonneg _ _ _ hh

/-- Non-primes and ramified indices have zero arithmetic weight. -/
def F (m p : ℕ) : ℝ :=
  if p ∈ cellIndices m then discriminant23PrimeLogWeight p else 0

def indices (t : Finset ℕ) := t.biUnion cellIndices

theorem sum_F (t : Finset ℕ) {m : ℕ} (hm : m ∈ t) :
    ∑ p ∈ indices t, F m p = X m := by
  unfold X
  have sub : cellIndices m ⊆ indices t :=
    fun p hp => mem_biUnion.mpr ⟨m, hm, hp⟩
  rw [← sum_subset sub (f := F m) (fun p _ hp => by simp [F, hp])]
  exact sum_congr rfl fun p hp => by simp [F, hp]

theorem sextic_energy (U V : ℝ) :
    (∑ p ∈ indices (s U V), ∑ q ∈ indices (s U V), K (s U V) (h U V) F p q) =
    energy (s U V) (h U V) X := by
  rw [sum_K]
  unfold energy
  congr 1
  · congr 1
    exact sum_congr rfl fun m hm => by simp only [sum_F _ hm]
  · congr 1
    exact sum_congr rfl fun m hm => by simp only [sum_F _ hm]

theorem sextic_remainder {U V : ℝ} (hu : 0 ≤ U) (huv : U ≤ V) :
    let J := min (posBlock U V) (negBlock U V)
    (∑ p ∈ indices (s U V), ∑ q ∈ indices (s U V), K (s U V) (h U V) F p q) =
      4 * J * (J + |∑ m ∈ s U V, h U V m * X m|) +
        energy (s U V) (h U V) (fun m => |X m|) := by
  rw [sextic_energy, area_eq_cost hu huv]
  exact GreenWaveEnergy.remainder _ _ _ (fun m _ => h_nonneg U V m)

theorem sextic_bound {U V : ℝ} (hu : 0 ≤ U) (huv : U ≤ V) :
    let J := min (posBlock U V) (negBlock U V)
    4 * J * (J + |∑ m ∈ s U V, h U V m * X m|) ≤
      ∑ p ∈ indices (s U V), ∑ q ∈ indices (s U V), K (s U V) (h U V) F p q := by
  rw [sextic_energy]
  exact GreenWaveCell.bound hu huv

#print axioms diagonal
#print axioms symm
#print axioms sum_K
#print axioms quadratic_nonneg
#print axioms sum_F
#print axioms sextic_energy
#print axioms sextic_remainder
#print axioms sextic_bound
end
end GreenPrimeGram
