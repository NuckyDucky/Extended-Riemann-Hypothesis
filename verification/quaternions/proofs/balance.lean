import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WaveBalance

/-! Integer costs and the two residue indicators. -/

def oddIndicator (R : ℤ) : ℤ :=
  if R % 2 = 0 then 0 else 1

def threeIndicator (W : ℤ) : ℤ :=
  if W % 3 = 0 then 0 else 1

def turnCost (a b : ℤ) : ℤ :=
  (a - b) ^ 2

def swapCost (A B C : ℤ) : ℤ :=
  A ^ 2 + B ^ 2 + C ^ 2 - A * B - B * C - C * A

def fourEnergy (T a b A B C : ℤ) : ℤ :=
  T ^ 2 + 3 * turnCost a b + 4 * swapCost A B C

def minimumFourEnergy (T R W : ℤ) : ℤ :=
  T ^ 2 + 3 * oddIndicator R + 4 * threeIndicator W

def TurnBalanced (a b : ℤ) : Prop :=
  -1 ≤ a - b ∧ a - b ≤ 1

def SwapBalanced (A B C : ℤ) : Prop :=
  (-1 ≤ A - B ∧ A - B ≤ 1) ∧
  (-1 ≤ B - C ∧ B - C ≤ 1) ∧
  (-1 ≤ C - A ∧ C - A ≤ 1)

/-! Elementary integer square estimates. -/

theorem int_sq_ge_one_of_ne_zero (x : ℤ) (hx : x ≠ 0) :
    1 ≤ x ^ 2 := by
  have hp : 0 < x ^ 2 := by
    have hn : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hs : 0 ≤ x ^ 2 := sq_nonneg x
    omega
  omega

theorem int_sq_le_one_of_bounds (x : ℤ)
    (hl : -1 ≤ x) (hu : x ≤ 1) :
    x ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ x + 1 by omega)
    (show 0 ≤ 1 - x by omega)]

theorem int_bounds_of_sq_le_one (x : ℤ) (h : x ^ 2 ≤ 1) :
    -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra hc
    have hx : x ≤ -2 := by omega
    nlinarith [sq_nonneg (x + 2)]
  · by_contra hc
    have hx : 2 ≤ x := by omega
    nlinarith [sq_nonneg (x - 2)]

theorem int_bounds_of_sq_le_two (x : ℤ) (h : x ^ 2 ≤ 2) :
    -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra hc
    have hx : x ≤ -2 := by omega
    nlinarith [sq_nonneg (x + 2)]
  · by_contra hc
    have hx : 2 ≤ x := by omega
    nlinarith [sq_nonneg (x - 2)]

/-! Two turn orientations. -/

theorem turnCost_nonneg (a b : ℤ) :
    0 ≤ turnCost a b := by
  exact sq_nonneg (a - b)

theorem turnCost_lower (a b : ℤ) :
    oddIndicator (a + b) ≤ turnCost a b := by
  unfold oddIndicator turnCost
  split
  · exact sq_nonneg (a - b)
  · apply int_sq_ge_one_of_ne_zero
    omega

theorem turnCost_eq_of_balanced (a b : ℤ)
    (h : TurnBalanced a b) :
    turnCost a b = oddIndicator (a + b) := by
  obtain ⟨hl, hu⟩ := h
  have hc : a - b = -1 ∨ a - b = 0 ∨ a - b = 1 := by
    omega
  unfold turnCost oddIndicator
  rcases hc with hc | hc | hc
  · rw [hc, if_neg (show (a + b) % 2 ≠ 0 by omega)]
    norm_num
  · rw [hc, if_pos (show (a + b) % 2 = 0 by omega)]
    norm_num
  · rw [hc, if_neg (show (a + b) % 2 ≠ 0 by omega)]
    norm_num

theorem turnCost_eq_iff_balanced (a b : ℤ) :
    turnCost a b = oddIndicator (a + b) ↔ TurnBalanced a b := by
  constructor
  · intro h
    have hu : oddIndicator (a + b) ≤ 1 := by
      unfold oddIndicator
      split <;> omega
    apply int_bounds_of_sq_le_one
    change turnCost a b ≤ 1
    rw [h]
    exact hu
  · exact turnCost_eq_of_balanced a b

/-! Three swap axes. -/

theorem twice_swapCost (A B C : ℤ) :
    2 * swapCost A B C =
      (A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2 := by
  unfold swapCost
  ring

theorem twice_swapCost_total (A B C : ℤ) :
    2 * swapCost A B C =
      3 * (A ^ 2 + B ^ 2 + C ^ 2) - (A + B + C) ^ 2 := by
  unfold swapCost
  ring

theorem swapCost_nonneg (A B C : ℤ) :
    0 ≤ swapCost A B C := by
  have h := twice_swapCost A B C
  have h₁ := sq_nonneg (A - B)
  have h₂ := sq_nonneg (B - C)
  have h₃ := sq_nonneg (C - A)
  omega

theorem swapCost_eq_zero_iff (A B C : ℤ) :
    swapCost A B C = 0 ↔ A = B ∧ B = C := by
  constructor
  · intro h
    have hid := twice_swapCost A B C
    have h₁ := sq_nonneg (A - B)
    have h₂ := sq_nonneg (B - C)
    have h₃ := sq_nonneg (C - A)
    constructor
    · by_contra hab
      have hp := int_sq_ge_one_of_ne_zero (A - B) (by omega)
      omega
    · by_contra hbc
      have hp := int_sq_ge_one_of_ne_zero (B - C) (by omega)
      omega
  · rintro ⟨hab, hbc⟩
    subst A
    subst B
    unfold swapCost
    ring

theorem swapCost_lower (A B C : ℤ) :
    threeIndicator (A + B + C) ≤ swapCost A B C := by
  have hn := swapCost_nonneg A B C
  unfold threeIndicator
  split
  · exact hn
  · rename_i hmod
    have hne : swapCost A B C ≠ 0 := by
      intro hz
      obtain ⟨hab, hbc⟩ := (swapCost_eq_zero_iff A B C).mp hz
      omega
    omega

theorem swapCost_le_one_of_balanced (A B C : ℤ)
    (h : SwapBalanced A B C) :
    swapCost A B C ≤ 1 := by
  obtain ⟨⟨hab₁, hab₂⟩, ⟨hbc₁, hbc₂⟩, ⟨hca₁, hca₂⟩⟩ := h
  have h₁ := int_sq_le_one_of_bounds (A - B) hab₁ hab₂
  have h₂ := int_sq_le_one_of_bounds (B - C) hbc₁ hbc₂
  have h₃ := int_sq_le_one_of_bounds (C - A) hca₁ hca₂
  have hid := twice_swapCost A B C
  omega

theorem swapBalanced_of_cost_le_one (A B C : ℤ)
    (h : swapCost A B C ≤ 1) :
    SwapBalanced A B C := by
  have hid := twice_swapCost A B C
  have h₁ := sq_nonneg (A - B)
  have h₂ := sq_nonneg (B - C)
  have h₃ := sq_nonneg (C - A)
  exact ⟨int_bounds_of_sq_le_two (A - B) (by omega),
    int_bounds_of_sq_le_two (B - C) (by omega),
    int_bounds_of_sq_le_two (C - A) (by omega)⟩

theorem swapCost_eq_of_balanced (A B C : ℤ)
    (h : SwapBalanced A B C) :
    swapCost A B C = threeIndicator (A + B + C) := by
  have hu := swapCost_le_one_of_balanced A B C h
  have hl := swapCost_lower A B C
  obtain ⟨⟨hab₁, hab₂⟩, ⟨hbc₁, hbc₂⟩, ⟨hca₁, hca₂⟩⟩ := h
  unfold threeIndicator at hl ⊢
  by_cases hm : (A + B + C) % 3 = 0
  · rw [if_pos hm]
    apply (swapCost_eq_zero_iff A B C).mpr
    omega
  · rw [if_neg hm] at hl ⊢
    omega

theorem swapCost_eq_iff_balanced (A B C : ℤ) :
    swapCost A B C = threeIndicator (A + B + C) ↔
      SwapBalanced A B C := by
  constructor
  · intro h
    apply swapBalanced_of_cost_le_one
    rw [h]
    unfold threeIndicator
    split <;> omega
  · exact swapCost_eq_of_balanced A B C

/-! The combined minimum, including its equality characterization. -/

theorem fourEnergy_lower (T a b A B C : ℤ) :
    minimumFourEnergy T (a + b) (A + B + C) ≤
      fourEnergy T a b A B C := by
  have ht := turnCost_lower a b
  have hs := swapCost_lower A B C
  unfold minimumFourEnergy fourEnergy
  omega

theorem fourEnergy_lower_of_totals
    (T R W a b A B C : ℤ)
    (hR : a + b = R)
    (hW : A + B + C = W) :
    minimumFourEnergy T R W ≤ fourEnergy T a b A B C := by
  rw [← hR, ← hW]
  exact fourEnergy_lower T a b A B C

theorem fourEnergy_eq_of_balanced
    (T a b A B C : ℤ)
    (ht : TurnBalanced a b)
    (hs : SwapBalanced A B C) :
    fourEnergy T a b A B C =
      minimumFourEnergy T (a + b) (A + B + C) := by
  unfold fourEnergy minimumFourEnergy
  rw [turnCost_eq_of_balanced a b ht,
    swapCost_eq_of_balanced A B C hs]

theorem fourEnergy_eq_iff_balanced
    (T a b A B C : ℤ) :
    fourEnergy T a b A B C =
        minimumFourEnergy T (a + b) (A + B + C) ↔
      TurnBalanced a b ∧ SwapBalanced A B C := by
  constructor
  · intro h
    have ht := turnCost_lower a b
    have hs := swapCost_lower A B C
    unfold fourEnergy minimumFourEnergy at h
    constructor
    · apply (turnCost_eq_iff_balanced a b).mp
      omega
    · apply (swapCost_eq_iff_balanced A B C).mp
      omega
  · rintro ⟨ht, hs⟩
    exact fourEnergy_eq_of_balanced T a b A B C ht hs

theorem fourEnergy_eq_iff_balanced_of_totals
    (T R W a b A B C : ℤ)
    (hR : a + b = R)
    (hW : A + B + C = W) :
    fourEnergy T a b A B C = minimumFourEnergy T R W ↔
      TurnBalanced a b ∧ SwapBalanced A B C := by
  rw [← hR, ← hW]
  exact fourEnergy_eq_iff_balanced T a b A B C

/-!
Cyclic attainment.

For a cycle of length k, the count in a consecutive segment is
the difference of two prefix floors. The offset s is the number
of occurrences preceding the segment. The phase j selects a label.

All intervals use the same prefix functions. In particular, neither
the turn cycle nor the swap cycle restarts at an interval endpoint.
-/

def cycleCount (k s n j : ℤ) : ℤ :=
  (s + n + j) / k - (s + j) / k

theorem cycleCount_zero (k s j : ℤ) :
    cycleCount k s 0 j = 0 := by
  simp [cycleCount]

theorem cycleCount_append (k s m n j : ℤ) :
    cycleCount k s (m + n) j =
      cycleCount k s m j + cycleCount k (s + m) n j := by
  unfold cycleCount
  rw [← add_assoc s m n]
  ring

theorem cycleCount_two_step (s n j : ℤ) :
    cycleCount 2 s (n + 1) j =
      cycleCount 2 s n j +
        (if (s + n + j) % 2 = 1 then 1 else 0) := by
  unfold cycleCount
  split <;> omega

theorem cycleCount_three_step (s n j : ℤ) :
    cycleCount 3 s (n + 1) j =
      cycleCount 3 s n j +
        (if (s + n + j) % 3 = 2 then 1 else 0) := by
  unfold cycleCount
  split <;> omega

theorem cycleCount_two_nonneg (s n j : ℤ) (hn : 0 ≤ n) :
    0 ≤ cycleCount 2 s n j := by
  unfold cycleCount
  omega

theorem cycleCount_three_nonneg (s n j : ℤ) (hn : 0 ≤ n) :
    0 ≤ cycleCount 3 s n j := by
  unfold cycleCount
  omega

theorem cycleCount_two_total (s n : ℤ) :
    cycleCount 2 s n 0 + cycleCount 2 s n 1 = n := by
  unfold cycleCount
  omega

theorem cycleCount_three_total (s n : ℤ) :
    cycleCount 3 s n 0 + cycleCount 3 s n 1 +
      cycleCount 3 s n 2 = n := by
  unfold cycleCount
  omega

theorem cycleCount_two_bounds (s n j : ℤ) :
    n / 2 ≤ cycleCount 2 s n j ∧
      cycleCount 2 s n j ≤ n / 2 + 1 := by
  unfold cycleCount
  omega

theorem cycleCount_three_bounds (s n j : ℤ) :
    n / 3 ≤ cycleCount 3 s n j ∧
      cycleCount 3 s n j ≤ n / 3 + 1 := by
  unfold cycleCount
  omega

theorem cyclic_turn_balanced (s R : ℤ) :
    TurnBalanced (cycleCount 2 s R 0) (cycleCount 2 s R 1) := by
  have h₀ := cycleCount_two_bounds s R 0
  have h₁ := cycleCount_two_bounds s R 1
  unfold TurnBalanced
  omega

theorem cyclic_swap_balanced (s W : ℤ) :
    SwapBalanced
      (cycleCount 3 s W 0)
      (cycleCount 3 s W 1)
      (cycleCount 3 s W 2) := by
  have h₀ := cycleCount_three_bounds s W 0
  have h₁ := cycleCount_three_bounds s W 1
  have h₂ := cycleCount_three_bounds s W 2
  unfold SwapBalanced
  omega

theorem cyclic_turn_attains (s R : ℤ) :
    turnCost (cycleCount 2 s R 0) (cycleCount 2 s R 1) =
      oddIndicator R := by
  rw [turnCost_eq_of_balanced _ _ (cyclic_turn_balanced s R),
    cycleCount_two_total]

theorem cyclic_swap_attains (s W : ℤ) :
    swapCost
        (cycleCount 3 s W 0)
        (cycleCount 3 s W 1)
        (cycleCount 3 s W 2) =
      threeIndicator W := by
  rw [swapCost_eq_of_balanced _ _ _ (cyclic_swap_balanced s W),
    cycleCount_three_total]

/-!
The two independent offsets u and v are the preceding numbers of
turns and swaps in the full stream. The trace T is held fixed.
-/

def cyclicFourEnergy (T u v R W : ℤ) : ℤ :=
  fourEnergy T
    (cycleCount 2 u R 0)
    (cycleCount 2 u R 1)
    (cycleCount 3 v W 0)
    (cycleCount 3 v W 1)
    (cycleCount 3 v W 2)

theorem cyclic_fourEnergy_attains (T u v R W : ℤ) :
    cyclicFourEnergy T u v R W =
      T ^ 2 + 3 * oddIndicator R + 4 * threeIndicator W := by
  unfold cyclicFourEnergy fourEnergy
  rw [cyclic_turn_attains, cyclic_swap_attains]

theorem cyclic_fourEnergy_minimum (T u v R W : ℤ) :
    cyclicFourEnergy T u v R W = minimumFourEnergy T R W := by
  exact cyclic_fourEnergy_attains T u v R W

theorem cyclic_fourEnergy_le_any
    (T u v R W a b A B C : ℤ)
    (hR : a + b = R)
    (hW : A + B + C = W) :
    cyclicFourEnergy T u v R W ≤ fourEnergy T a b A B C := by
  rw [cyclic_fourEnergy_minimum]
  exact fourEnergy_lower_of_totals T R W a b A B C hR hW

/-! Actual minima over nonnegative integer counts. -/

def admissibleFourEnergies (T R W : ℤ) : Set ℤ :=
  {e | ∃ a b A B C : ℤ,
    0 ≤ a ∧ 0 ≤ b ∧
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
    a + b = R ∧ A + B + C = W ∧
    e = fourEnergy T a b A B C}

theorem cyclic_fourEnergy_mem
    (T u v R W : ℤ)
    (hR : 0 ≤ R)
    (hW : 0 ≤ W) :
    cyclicFourEnergy T u v R W ∈ admissibleFourEnergies T R W := by
  exact ⟨cycleCount 2 u R 0,
    cycleCount 2 u R 1,
    cycleCount 3 v W 0,
    cycleCount 3 v W 1,
    cycleCount 3 v W 2,
    cycleCount_two_nonneg u R 0 hR,
    cycleCount_two_nonneg u R 1 hR,
    cycleCount_three_nonneg v W 0 hW,
    cycleCount_three_nonneg v W 1 hW,
    cycleCount_three_nonneg v W 2 hW,
    cycleCount_two_total u R,
    cycleCount_three_total v W,
    rfl⟩

theorem cyclic_fourEnergy_isLeast
    (T u v R W : ℤ)
    (hR : 0 ≤ R)
    (hW : 0 ≤ W) :
    IsLeast (admissibleFourEnergies T R W)
      (cyclicFourEnergy T u v R W) := by
  constructor
  · exact cyclic_fourEnergy_mem T u v R W hR hW
  · intro e he
    obtain ⟨a, b, A, B, C, _, _, _, _, _, hr, hw, rfl⟩ := he
    exact cyclic_fourEnergy_le_any T u v R W a b A B C hr hw

theorem minimumFourEnergy_isLeast
    (T R W : ℤ)
    (hR : 0 ≤ R)
    (hW : 0 ≤ W) :
    IsLeast (admissibleFourEnergies T R W)
      (minimumFourEnergy T R W) := by
  rw [← cyclic_fourEnergy_minimum T 0 0 R W]
  exact cyclic_fourEnergy_isLeast T 0 0 R W hR hW

/-!
Simultaneous attainment on every interval of an arbitrary stream.

turnPrefix and swapPrefix count occurrences strictly before each
endpoint. Monotonicity permits empty intervals and intervals with
no occurrences of either class. Initial phases remain fixed globally.
-/

theorem simultaneous_interval_minima
    (turnPrefix swapPrefix : ℕ → ℤ)
    (trace : ℕ → ℕ → ℤ)
    (ht : Monotone turnPrefix)
    (hs : Monotone swapPrefix)
    (turnPhase swapPhase : ℤ) :
    ∀ i j : ℕ, i ≤ j →
      let R := turnPrefix j - turnPrefix i
      let W := swapPrefix j - swapPrefix i
      let T := trace i j
      let E₄ := cyclicFourEnergy T
        (turnPhase + turnPrefix i)
        (swapPhase + swapPrefix i) R W
      E₄ = T ^ 2 + 3 * oddIndicator R + 4 * threeIndicator W ∧
        IsLeast (admissibleFourEnergies T R W) E₄ := by
  intro i j hij
  dsimp only
  constructor
  · exact cyclic_fourEnergy_attains _ _ _ _ _
  · exact cyclic_fourEnergy_isLeast _ _ _ _ _
      (sub_nonneg.mpr (ht hij))
      (sub_nonneg.mpr (hs hij))

end WaveBalance

#print axioms WaveBalance.int_sq_ge_one_of_ne_zero
#print axioms WaveBalance.int_sq_le_one_of_bounds
#print axioms WaveBalance.int_bounds_of_sq_le_one
#print axioms WaveBalance.int_bounds_of_sq_le_two
#print axioms WaveBalance.turnCost_nonneg
#print axioms WaveBalance.turnCost_lower
#print axioms WaveBalance.turnCost_eq_of_balanced
#print axioms WaveBalance.turnCost_eq_iff_balanced
#print axioms WaveBalance.twice_swapCost
#print axioms WaveBalance.twice_swapCost_total
#print axioms WaveBalance.swapCost_nonneg
#print axioms WaveBalance.swapCost_eq_zero_iff
#print axioms WaveBalance.swapCost_lower
#print axioms WaveBalance.swapCost_le_one_of_balanced
#print axioms WaveBalance.swapBalanced_of_cost_le_one
#print axioms WaveBalance.swapCost_eq_of_balanced
#print axioms WaveBalance.swapCost_eq_iff_balanced
#print axioms WaveBalance.fourEnergy_lower
#print axioms WaveBalance.fourEnergy_lower_of_totals
#print axioms WaveBalance.fourEnergy_eq_of_balanced
#print axioms WaveBalance.fourEnergy_eq_iff_balanced
#print axioms WaveBalance.fourEnergy_eq_iff_balanced_of_totals
#print axioms WaveBalance.cycleCount_zero
#print axioms WaveBalance.cycleCount_append
#print axioms WaveBalance.cycleCount_two_step
#print axioms WaveBalance.cycleCount_three_step
#print axioms WaveBalance.cycleCount_two_nonneg
#print axioms WaveBalance.cycleCount_three_nonneg
#print axioms WaveBalance.cycleCount_two_total
#print axioms WaveBalance.cycleCount_three_total
#print axioms WaveBalance.cycleCount_two_bounds
#print axioms WaveBalance.cycleCount_three_bounds
#print axioms WaveBalance.cyclic_turn_balanced
#print axioms WaveBalance.cyclic_swap_balanced
#print axioms WaveBalance.cyclic_turn_attains
#print axioms WaveBalance.cyclic_swap_attains
#print axioms WaveBalance.cyclic_fourEnergy_attains
#print axioms WaveBalance.cyclic_fourEnergy_minimum
#print axioms WaveBalance.cyclic_fourEnergy_le_any
#print axioms WaveBalance.cyclic_fourEnergy_mem
#print axioms WaveBalance.cyclic_fourEnergy_isLeast
#print axioms WaveBalance.minimumFourEnergy_isLeast
#print axioms WaveBalance.simultaneous_interval_minima
