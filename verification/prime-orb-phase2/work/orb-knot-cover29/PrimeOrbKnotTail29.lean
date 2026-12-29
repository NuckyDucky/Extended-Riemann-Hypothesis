import Mathlib

/-! # From bounds on the knots to bounds on a full tail -/

namespace PrimeOrb.KnotTail

/-- For an unbounded set of knots choose a fixed left knot above the threshold
and a right knot beyond each test point. The bounded case has a separate input. -/
theorem tail (D : ℝ → Prop) (ok : ℝ → Prop)
    (hgap : ∀ L R : ℝ, 0 ≤ L → L ≤ R → ok L → ok R →
      (∀ b, D b → b ∈ Set.Icc L R → ok b) → ∀ x ∈ Set.Icc L R, ok x)
    (small : (∃ B : ℝ, ∀ b : ℝ, D b → b ≤ B) → ∃ Y : ℝ, ∀ y ≥ Y, ok y) :
    (∃ X : ℝ, ∀ x ≥ X, ok x) ↔ (∃ X : ℝ, ∀ x ≥ X, D x → ok x) := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X, fun x hx _ => hX x hx⟩
  rintro ⟨X, hX⟩
  by_cases h : BddAbove {b : ℝ | D b}
  · obtain ⟨B, hB⟩ := h
    exact small ⟨B, fun _ hb => hB hb⟩
  have cofinal := not_bddAbove_iff.mp h
  obtain ⟨L, hL, hXL⟩ := cofinal (max 0 X)
  have h0 : 0 ≤ L := (le_max_left _ _).trans hXL.le
  have hstart : X ≤ L := (le_max_right _ _).trans hXL.le
  refine ⟨L, ?_⟩
  intro x hx
  obtain ⟨R, hR, hxR⟩ := cofinal x
  have hLR := hx.trans hxR.le
  exact hgap L R h0 hLR (hX L hstart hL) (hX R (hstart.trans hLR) hR)
    (fun b hb hmem => hX b (hstart.trans hmem.1) hb) x ⟨hx, hxR.le⟩

/-- A knot bound cuts off every contributing prime at the same scale. -/
theorem bounded (D : ℝ → Prop) (a : ℕ → ℝ)
    (h : ∀ p : ℕ, p.Prime → a p ≠ 0 → ∃ b : ℝ, D b ∧ (p:ℝ) ≤ 2*b)
    (B : ℝ) (bound : ∀ b, D b → b ≤ B) :
    ∀ y : ℝ, 4*B ≤ y → ∀ p : ℕ, p.Prime → a p ≠ 0 → 2*(p:ℝ) ≤ y := by
  intro y hy p hp ha
  obtain ⟨b, hb, hpb⟩ := h p hp ha
  linarith only [hy, bound b hb, hpb]

end PrimeOrb.KnotTail

#print axioms PrimeOrb.KnotTail.tail
#print axioms PrimeOrb.KnotTail.bounded
