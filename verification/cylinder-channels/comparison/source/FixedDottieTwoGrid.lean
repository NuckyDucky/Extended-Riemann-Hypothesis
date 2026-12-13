import FixedDottieTwoTest

/-! # A single cutoff and row count for an entire finite grid

Each address can have its own rational inverse. The integer m is shared,
both as the row count and as the exponent of the radial cutoff 2^m.
The finite equivalence is independent of any global zero hypothesis.
-/

namespace FieldTarget.FixedDottieMesh

open Metric Filter ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient

variable (K : Type) [Field K] [NumberField K]

def TwoGrid (N H m : ℕ) : Prop :=
  ∀ a ∈ grid N H, ∃ d ≤ m, ∃ b : Fin d → ℚ × ℚ, twoScore K a b m m < 1

def TwoBox (N H : ℕ) : Prop := ∃ m, TwoGrid K N H m

private theorem clear_at_iff (a : Address) :
    (∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0) ↔
    (∀ z ∈ closedBall (point a) (size a), mixedThetaCompletedReading K z ≠ 0) := by
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  have hs := outer_strip a (closedBall_subset_closedBall (size_lt_outer a).le hz)
  exact not_congr (mixedThetaCompletedReading_zero_iff K z
    (by linarith only [hs.1]) (by linarith only [hs.2])).symm

theorem twoGrid_sound {N H m : ℕ} (h : TwoGrid K N H m) : Clear K N H := by
  intro a ha
  obtain ⟨_, _, b, hb⟩ := h a ha
  exact (clear_at_iff K a).mpr (two_no_zero K a b hb)

/-- All addresses use a common threshold. The same column at each address
works for any larger m and any larger radial exponent J, independently. -/
theorem twoGrid_uniform {N H : ℕ} (h : Clear K N H) :
    ∀ᶠ L : ℕ in atTop, ∀ a ∈ grid N H, ∃ (d : ℕ) (b : Fin d → ℚ × ℚ),
      ∀ m ≥ L, ∀ J ≥ L, d ≤ m ∧ twoScore K a b m J < 1 := by
  rw [eventually_all_finset]
  intro a ha
  obtain ⟨d, b, L, hL⟩ := eventually_two_moments K a ((clear_at_iff K a).mp (h a ha))
  filter_upwards [eventually_ge_atTop L] with R hR
  exact ⟨d, b, fun m hm J hJ => hL m (hR.trans hm) J (hR.trans hJ)⟩

theorem twoGrid_eventually {N H : ℕ} (h : Clear K N H) :
    ∀ᶠ m : ℕ in atTop, TwoGrid K N H m := by
  filter_upwards [twoGrid_uniform K h] with m hm
  intro a ha
  obtain ⟨d, b, hb⟩ := hm a ha
  obtain ⟨hd, hs⟩ := hb m le_rfl m le_rfl
  exact ⟨d, hd, b, hs⟩

theorem twoBox_iff_clear (N H : ℕ) : TwoBox K N H ↔ Clear K N H :=
  ⟨fun ⟨_, h⟩ => twoGrid_sound K h, fun h => (twoGrid_eventually K h).exists⟩

theorem twoGrid_restrict {N H m n h : ℕ} (hp : TwoGrid K N H m)
    (hn : n ≤ N) (hh : h ≤ H) : TwoGrid K n h m := by
  intro a ha
  obtain ⟨hk, hj⟩ := mem_grid.mp ha
  have hr : rows a.1 h ≤ rows a.1 H := by
    unfold rows
    gcongr
  exact hp a (mem_grid.mpr ⟨hk.trans hn, hj.trans_le hr⟩)

theorem rh_iff_cofinal_two : DedekindZetaRH K ↔ CofinalBoxes (TwoBox K) :=
  cofinal_criterion K (fun N H => (twoBox_iff_clear K N H).mp)
    (fun h N H => (twoBox_iff_clear K N H).mpr (clear_of_rh K h N H))

/-- One diagonal test at each stage serves every smaller box. -/
theorem rh_iff_two_prefixes : DedekindZetaRH K ↔
    ∀ n : ℕ, ∃ m ≥ n, ∀ N ≤ n, ∀ H ≤ n, TwoGrid K N H m := by
  constructor
  · intro h n
    obtain ⟨m, hm, hp⟩ := ((eventually_ge_atTop n).and
      (twoGrid_eventually K (clear_of_rh K h n n))).exists
    exact ⟨m, hm, fun _ hN _ hH => twoGrid_restrict K hp hN hH⟩
  · intro h
    apply (rh_iff_cofinal_two K).mpr
    intro n
    obtain ⟨m, _, hp⟩ := h n
    exact ⟨n, le_rfl, n, le_rfl, m, hp n le_rfl n le_rfl⟩

end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.twoGrid_sound
#print axioms FieldTarget.FixedDottieMesh.twoGrid_uniform
#print axioms FieldTarget.FixedDottieMesh.twoGrid_eventually
#print axioms FieldTarget.FixedDottieMesh.twoBox_iff_clear
#print axioms FieldTarget.FixedDottieMesh.twoGrid_restrict
#print axioms FieldTarget.FixedDottieMesh.rh_iff_cofinal_two
#print axioms FieldTarget.FixedDottieMesh.rh_iff_two_prefixes
