import OrbitRegular
import OrbitZeroField

/-!
# Exact range of the unrecentered band test

The index set is any inhabited family of prime readings. The same result
specializes to the Frobenius weights of a field. All quantifiers are at
the physical exponent in this file.
-/
namespace FieldTarget.OrbitRange
open Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {ι : Type*} {q J d : ℕ} {c : ℝ} {w : ι → Nat.Primes → ℝ}

def Bound (q J d : ℕ) (c : ℝ) (w : ι → Nat.Primes → ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop,
    let m := b^J
    ∀ u : ℕ, m = q^u → ∀ L core H, RegularL b m q L core → RegularH b m c H →
      ∀ i, ¬ BandExcess b m q H core d (w i)

def InhabitedBound (q J d : ℕ) (c : ℝ) (w : ι → Nat.Primes → ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop,
    let m := b^J
    ∀ u : ℕ, m = q^u → ∀ L core H, RegularL b m q L core → RegularH b m c H →
      H.carrier.Nonempty → ∀ i, ¬ BandExcess b m q H core d (w i)

theorem zero [Nonempty ι] (hq : 2 ≤ q) (hc : 0 < c) : ¬ Bound q 0 d c w := by
  intro h
  obtain ⟨b,hb,L,core,H,hL,hH,_,he⟩ := (h.and (OrbitZero.degenerate hq c hc)).exists
  obtain ⟨i⟩ := ‹Nonempty ι›
  simp only [pow_zero] at hb
  exact hb 0 (pow_zero q).symm L core H hL hH i (he d (w i))

theorem inhabited (h : 1 ≤ J → Bound q J d c w) : InhabitedBound q J d c w := by
  unfold InhabitedBound
  rcases Nat.eq_zero_or_pos J with rfl|hJ
  · filter_upwards with b
    intro m u hu L core H hL hH hn
    have hh : RegularH b 1 c H := by simpa [m] using hH
    exact (hn.ne_empty (OrbitZero.empty_of_regular hh)).elim
  · filter_upwards [h hJ] with b hb
    exact fun u hu L core H hL hH _ => hb u hu L core H hL hH

theorem exact_range [Nonempty ι] (hq : 2 ≤ q) (hc : 0 < c)
    (h : InhabitedBound q J d c w) : Bound q J d c w ↔ 0 < J := by
  constructor
  · intro hh
    by_contra! hJ
    obtain rfl := Nat.eq_zero_of_le_zero hJ
    exact zero hq hc hh
  · intro hJ
    unfold Bound
    filter_upwards [eventually_ge_atTop 2,h] with b hb hh
    exact fun u hu L core H hL hH =>
      hh u hu L core H hL hH (OrbitRegular.carrier hb hJ hc hH)

end FieldTarget.OrbitRange

#print axioms FieldTarget.OrbitRange.zero
#print axioms FieldTarget.OrbitRange.inhabited
#print axioms FieldTarget.OrbitRange.exact_range
