import Mathlib

/-!
# Twisted fixed slots: Deuring's reduction read off the spire clock

Step 3 of the cylinder map (`../README.md`). Group side only: Frobenius is not yet in the picture.

Cylinder sources (Nick's work):
* the regular action of `G` on `|G|` slots and the fixed-slot reading
  (`OrbitAnalyticTurn.fixed`, cylinder-channels, Lean 4.37);
* the spire projection `R_j(z) = (1/12) ∑_k (z ρ^{12-j})^k`, with
  `R_j(ρ^a) = 1_{a=j}` (`SpireReader.response_eq`).

Here the clock of order 12 becomes the clock of order `n = orderOf g` on the
cyclic layer `⟨g⟩`. The slot at `σ` is read through `σ⁻¹ x σ`. It is nonzero
exactly when `x` fixes the slot `σ⟨g⟩`, and there it records which hour of
`⟨g⟩` the element lands on.

Result (`spire_deuring`): for all `g x : G`,
`|G| · mass_g(x) = ∑_{j<n} ζ^{-j} · W_j(x)`, where `W_j = slotReading / n`
is the twisted fixed-slot reading and `|G| · mass_g(x)` is the centralizer
count on the class of `g` and `0` off it. The `j = 0` hand is the untwisted
fixed-slot reading.

OPENAI MARKS (comparison only, nothing imported):
* [OpenAI] `Primes/FrobExpansion.lean` `frobExpansion` has this same shape,
  `[K:ℚ]·mass g p = ∑ c_i · weight(χ_i, p)` with `c = eval · g⁻¹`, but it
  goes through `CFT.Reciprocity` and the abelian subextension. Here the
  coefficients are the clock hands `ζ^{-j}` and the proof is finite
  counting on the slots.
* [OpenAI] `Primes.mass g p = 1/|class of g|`. `scaledMass` below is the group
  side of `|G| · mass`. Equality with `|G|/|class|` is orbit–stabilizer, not
  yet stated here.
Tensor arguments: none in this file.
-/

namespace ClassChebotarev.SpireDeuring

open Finset Complex
noncomputable section

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The spire clock of order `n`. -/
def ζ (n : ℕ) : ℂ := exp (2 * Real.pi * I / n)

theorem ζ_prim {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (ζ n) n := by
  simpa [ζ] using Complex.isPrimitiveRoot_exp n hn

/-- One full turn of a hand: the clock orthogonality of `response_eq`. -/
theorem clock_sum {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    ∑ j ∈ range n, (ζ n ^ m) ^ j = if n ∣ m then (n : ℂ) else 0 := by
  have hp := ζ_prim hn
  split_ifs with h
  · rw [(hp.pow_eq_one_iff_dvd m).mpr h]
    simp
  · have hd : ζ n ^ m ≠ 1 := fun e => h ((hp.pow_eq_one_iff_dvd m).mp e)
    have ha := geom_sum_mul (ζ n ^ m) n
    rw [← pow_mul, mul_comm m n, pow_mul, hp.pow_eq_one, one_pow, sub_self] at ha
    exact (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hd)

theorem dvd_iff_one_mod {n a : ℕ} (hn : 0 < n) (ha : a < n) :
    n ∣ a + (n - 1) ↔ a = 1 % n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    have h0 : a = 0 := by omega
    subst h0
    simp
  · rw [Nat.mod_eq_of_lt h]
    constructor
    · intro hd
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      omega
    · rintro rfl
      rw [show 1 + (n - 1) = n by omega]

/-- The `j`-th hand read at `y`: `ζ^{j a}` when `y = g^a` with `a < n`,
and `0` off the layer `⟨g⟩`. -/
def hand (g : G) (j : ℕ) (y : G) : ℂ :=
  ∑ a ∈ range (orderOf g), if y = g ^ a then ζ (orderOf g) ^ (j * a) else 0

/-- Spire projection on the cyclic layer: weighting hand `j` by `ζ^{-j}`
(written `ζ^{j(n-1)}`) detects the hour `g` itself. -/
theorem project (g y : G) :
    ∑ j ∈ range (orderOf g), ζ (orderOf g) ^ (j * (orderOf g - 1)) * hand g j y =
      if y = g then (orderOf g : ℂ) else 0 := by
  have hn : 0 < orderOf g := orderOf_pos g
  have hg1 : g ^ (1 % orderOf g) = g := by rw [pow_mod_orderOf, pow_one]
  simp only [hand, mul_sum]
  rw [sum_comm]
  generalize hn_def : orderOf g = n at hn hg1 ⊢
  have step : ∀ a ∈ range n, (∑ j ∈ range n, ζ n ^ (j * (n - 1)) *
      (if y = g ^ a then ζ n ^ (j * a) else 0)) =
      if y = g ^ a then (if a = 1 % n then (n : ℂ) else 0) else 0 := by
    intro a ha
    rw [mem_range] at ha
    by_cases hy : y = g ^ a
    · rw [if_pos hy]
      simp only [if_pos hy]
      have hj : ∀ j, ζ n ^ (j * (n - 1)) * ζ n ^ (j * a) = (ζ n ^ (a + (n - 1))) ^ j := by
        intro j
        rw [← pow_add, ← pow_mul, add_mul, mul_comm a j, mul_comm (n - 1) j, add_comm]
      simp only [hj]
      rw [clock_sum hn.ne']
      exact if_congr (dvd_iff_one_mod hn ha) rfl rfl
    · rw [if_neg hy]
      simp [hy]
  rw [sum_congr rfl step, sum_eq_single_of_mem (1 % n) (mem_range.mpr (Nat.mod_lt _ hn))]
  · rw [hg1]
    simp
  · intro b _ hne
    simp [hne]

/-- The twisted fixed-slot reading: every slot `σ`, read through `σ⁻¹ x σ`.
Each fixed coset `σ⟨g⟩` occurs `n` times. -/
def slotReading (g x : G) (j : ℕ) : ℂ := ∑ σ : G, hand g j (σ⁻¹ * x * σ)

theorem twisted_fixed (g x : G) :
    ∑ j ∈ range (orderOf g), ζ (orderOf g) ^ (j * (orderOf g - 1)) * slotReading g x j =
      (orderOf g : ℂ) * ((univ.filter fun σ : G => σ⁻¹ * x * σ = g).card : ℂ) := by
  simp only [slotReading, mul_sum]
  rw [sum_comm]
  simp only [project]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Slots landing exactly on `g` correspond, by a left shift, to the centralizer of `g`. -/
theorem fiber_card (g x c : G) (hc : x = c * g * c⁻¹) :
    (univ.filter fun σ : G => σ⁻¹ * x * σ = g).card =
      (univ.filter fun τ : G => g * τ = τ * g).card := by
  subst hc
  apply Finset.card_bij' (fun σ _ => c⁻¹ * σ) (fun τ _ => c * τ)
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    calc g * (c⁻¹ * σ) = (c⁻¹ * σ) * (σ⁻¹ * (c * g * c⁻¹) * σ) := by group
      _ = c⁻¹ * σ * g := by rw [hσ]
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    calc (c * τ)⁻¹ * (c * g * c⁻¹) * (c * τ) = τ⁻¹ * (g * τ) := by group
      _ = τ⁻¹ * (τ * g) := by rw [hτ]
      _ = g := by group
  · intro σ _
    group
  · intro τ _
    group

/-- `|G| · mass_g(x)` on the group side: the centralizer count on the class of `g`. -/
def scaledMass (g x : G) : ℕ :=
  if IsConj g x then (univ.filter fun τ : G => g * τ = τ * g).card else 0

theorem fiber_eq_scaledMass (g x : G) :
    (univ.filter fun σ : G => σ⁻¹ * x * σ = g).card = scaledMass g x := by
  unfold scaledMass
  split_ifs with h
  · obtain ⟨c, hc⟩ := isConj_iff.mp h
    exact fiber_card g x c hc.symm
  · apply Finset.card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro σ _ hσ
    apply h
    refine isConj_iff.mpr ⟨σ, ?_⟩
    rw [← hσ]
    group

/-- **Spire Deuring.** `|G| · mass_g(x)` is the spire projection of the twisted
fixed-slot readings `W_j = slotReading / n` with clock coefficients `ζ^{-j}`. -/
theorem spire_deuring (g x : G) :
    (scaledMass g x : ℂ) =
      ∑ j ∈ range (orderOf g),
        ζ (orderOf g) ^ (j * (orderOf g - 1)) * (slotReading g x j / orderOf g) := by
  have hn : (orderOf g : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos g).ne'
  simp only [← mul_div_assoc]
  rw [← sum_div, twisted_fixed, mul_div_cancel_left₀ _ hn, fiber_eq_scaledMass]

/-- The trivial hand (`j = 0`) has coefficient `1`, matching the normalization
`∑_{χ_i = 1} c_i = 1` in the OpenAI shape. -/
theorem trivial_hand_coeff (g : G) :
    ζ (orderOf g) ^ (0 * (orderOf g - 1)) = 1 := by simp

end
end ClassChebotarev.SpireDeuring

#print axioms ClassChebotarev.SpireDeuring.clock_sum
#print axioms ClassChebotarev.SpireDeuring.project
#print axioms ClassChebotarev.SpireDeuring.twisted_fixed
#print axioms ClassChebotarev.SpireDeuring.fiber_eq_scaledMass
#print axioms ClassChebotarev.SpireDeuring.spire_deuring
