import GreenGridRows
import GreenGridSweep

/-! A failure needs a large centered contribution even after deleting
arbitrary sparse rows. Preserve the sign before squaring. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

variable {s : Scale q P} {g : Gal(K/ℚ)} {t : ℝ}
abbrev Choices := ℝ → Nat.Primes → Finset Nat.Primes

def remaining (s : Scale q P) (g : Gal(K/ℚ)) (t : ℝ)
    (R : Nat.Primes → Finset Nat.Primes) :=
  (∑ p ∈ active s t, primeWeight g⁻¹ p *
    ∑ r ∈ active s t \ R p, primeWeight g⁻¹ r) -
    2*base K q * reading s g t + (base K q)^2

theorem split_rows {R : Nat.Primes → Finset Nat.Primes} (hR : sparse s t R) :
    remaining s g t R + selected (active s t) R (primeWeight g⁻¹) =
      (reading s g t - base K q)^2 := by
  have h : (∑ p ∈ active s t, primeWeight g⁻¹ p *
      ∑ r ∈ active s t \ R p, primeWeight g⁻¹ r) +
      selected (active s t) R (primeWeight g⁻¹) = (reading s g t)^2 := by
    rw [selected,← sum_add_distrib,reading,sq,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mul_add,sum_sdiff (hR p hp).1]
  unfold remaining
  linarith only [h]

def response (s : Scale q P) (g : Gal(K/ℚ)) (R : Choices) (u : ℝ) :=
  if base K q < reading s g (exp u) then remaining s g (exp u) (R u) else 0

theorem forced {ε : ℝ} (hε : 3*(limitLog s)^2*(1+limitLog s) / s.b ≤ ε)
    (hex : s.Excess g) {u : ℝ} (hu : exp u ∈ s.H.carrier)
    {R : Choices} (hR : sparse s (exp u) (R u)) :
    (1-ε)*(edge s)^2 ≤ response s g R u := by
  have hh : base K q + edge s ≤ reading s g (exp u) := hex _ hu
  have hp := edge_pos s
  have hsq := pow_le_pow_left₀ hp.le
    (show edge s ≤ reading s g (exp u) - base K q by linarith only [hh]) 2
  rw [response,ite_eq_left (by linarith only [hp,hh])]
  linarith only [hsq, split_rows (g := g) hR, charge g⁻¹ hu hR,
    mul_le_mul_of_nonneg_right hε (sq_nonneg (edge s))]

theorem local_rows (s : Scale q P) (u : ℝ) :
    sparse s (exp u) (nearSet (active s (exp u)) (s.b^99)) :=
  fun p _ => ⟨filter_subset _ _, count_near _ (pow_pos s.b_pos 99) p⟩

/-- Forced for any phase, any segment length δ below c, any dyadic
depth and any row choices. The same k cutoff works for every label. -/
theorem many (hq : 1 < q) (P : ScaleParams) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q^k → ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ R : Choices, (∀ u, sparse s (exp u) (R u)) →
    ∀ δ a : ℝ, 0 ≤ δ → δ < P.c → 0 ≤ a → a < P.c-δ → ∀ n : ℕ,
    P.c * log s.m ≤ ((hits s.b P.c δ a (fun y =>
      (1-ε)*(edge s)^2 ≤ sweep (response s g R) n y (y+δ))).card:ℝ) := by
  filter_upwards [negligible hq P he] with k hk s hb g hex R hR δ a hδ hd _ ha n
  refine frequent_hits (s := s) hδ hd ha _ (fun y hy => survives n
    (le_add_of_nonneg_right hδ) ?_)
  exact fun u hu => forced (hk s hb) hex (hy u hu) (hR u)

def RowCheck (K : Type) [Field K] [NumberField K] (J : ℕ) (use : Gal(K/ℚ) → Prop) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    Along q P (fun s => ∀ g : Gal(K/ℚ), use g →
      ∃ R : Choices, (∀ u, sparse s (exp u) (R u)) ∧
        rare s ((1-ε)*(edge s)^2) (response s g R))

theorem row_guard {J : ℕ} {use : Gal(K/ℚ) → Prop} (h : RowCheck K J use) :
    Guard K J use := by
  intro P hp
  obtain ⟨q,hq,ε,he,_,h⟩ := h P hp
  refine ⟨q,hq,(h.and_eventually (many (K := K) hq P he)).mono ?_⟩
  intro k hk s hb g hg hex
  obtain ⟨R,hR,δ,a,hδ,hd,ha,ha',n,hn⟩ := hk.1 s hb g hg
  exact hn.not_ge (hk.2 s hb g hex R hR δ a hδ hd ha ha' n)

theorem row_pair {J : ℕ} (hr : RowCheck ℚ J (fun g => g = 1))
    (hf : RowCheck K J (fun g => g ≠ 1)) : Pair K J := ⟨row_guard hr,row_guard hf⟩

#print axioms split_rows
#print axioms forced
#print axioms local_rows
#print axioms many
#print axioms row_guard
#print axioms row_pair
end GreenGrid.Direct
