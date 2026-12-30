import PrimeOrbScales29

noncomputable section
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace PrimeOrb.Assist.Splits

variable {w r g C : ℕ}

/-- At each scale some term must defeat both alternatives in the gap test. -/
theorem covers (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) (s : ℕ) (hs : s ≤ 2*w) :
    ∃ j, s < 2*(t j).v+g ∧ 2*w < 2*(t j).u+s+g := by
  by_contra no
  have gap : Rectangle.Gap t s g := by
    intro j
    by_cases h : 2*(t j).v+g ≤ s
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun h' => no ⟨j,lt_of_not_ge h,h'⟩)
  obtain ⟨f,hf,hz,hn⟩ := Rectangle.height_one hw hs t
    (fun j => Rectangle.bits (ht j)) gap (by simpa using room)
  apply fail
  refine ⟨f,fun x => (hf x).trans ?_,hz,hn⟩
  rw [zero_mul,pow_zero]
  exact one_le_pow₀ (by decide)

/-- The half-open interval is clipped at both endpoints of the scale range. -/
def window (g : ℕ) (a : Term w) : Finset ℕ :=
  Ico (2*w+1-(2*a.u+g)) (min (2*w+1) (2*a.v+g))

theorem mem_window (a : Term w) (s : ℕ) :
    s ∈ window g a ↔ s ≤ 2*w ∧ s < 2*a.v+g ∧ 2*w < 2*a.u+s+g := by
  rw [window, mem_Ico, lt_min_iff]
  omega

theorem window_bound (a : Term w) :
    (window g a).card ≤ 2*g-1 := by
  have h := a.width
  rw [window, Nat.card_Ico]
  omega

theorem weighted (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) :
    2*w+1 ≤ ∑ j ∈ univ.filter (fun j => w < (t j).u+(t j).v+g),
      (window g (t j)).card := by
  let S := univ.filter (fun j => w < (t j).u+(t j).v+g)
  have sub : range (2*w+1) ⊆ S.biUnion (fun j => window g (t j)) := by
    intro s hs
    have h := Nat.le_of_lt_succ (mem_range.mp hs)
    obtain ⟨j,hv,hu⟩ := covers hw t ht room fail s h
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,
      (mem_window (t j) s).mpr ⟨h,hv,hu⟩⟩
  simpa only [card_range] using (card_le_card sub).trans card_biUnion_le

theorem count (hw : 0 < w) (hg : 0 < g) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) :
    2*w+1 ≤ (2*g-1) * (univ.filter (fun j => w < (t j).u+(t j).v+g)).card := by
  have _ := hg
  refine (weighted hw t ht room fail).trans ?_
  calc
    _ ≤ ∑ _j ∈ univ.filter (fun j => w < (t j).u+(t j).v+g), (2*g-1) :=
      sum_le_sum fun j _ => window_bound (t j)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end PrimeOrb.Assist.Splits
end

#print axioms PrimeOrb.Assist.Splits.covers
#print axioms PrimeOrb.Assist.Splits.mem_window
#print axioms PrimeOrb.Assist.Splits.window_bound
#print axioms PrimeOrb.Assist.Splits.weighted
#print axioms PrimeOrb.Assist.Splits.count
