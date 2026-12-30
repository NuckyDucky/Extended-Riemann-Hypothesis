import OrbSplits29

noncomputable section
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace PrimeOrb.Assist.Splits

variable {w r g C : ℕ}

def widths (g : ℕ) (t : Fin r → Term w) : Finset ℕ :=
  (univ.filter (fun j => w < (t j).u+(t j).v+g)).image (fun j => (t j).v)

theorem nearby (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) (s : ℕ) (hs : s ≤ 2*w) :
    ∃ v ∈ widths g t, s < 2*v+g ∧ 2*v < s+g := by
  obtain ⟨j,hv,hu⟩ := covers hw t ht room fail s hs
  have cap := (t j).width
  refine ⟨(t j).v,?_,hv,by omega⟩
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩

theorem endpoints (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) :
    (∃ v ∈ widths g t, 2*v < g) ∧ (∃ v ∈ widths g t, 2*w < 2*v+g) := by
  obtain ⟨a,ha,_,al⟩ := nearby hw t ht room fail 0 (Nat.zero_le _)
  obtain ⟨b,hb,br,_⟩ := nearby hw t ht room fail (2*w) le_rfl
  exact ⟨⟨a,ha,by omega⟩,⟨b,hb,br⟩⟩

/-- The first scale outside the band at x requires a strictly intermediate width. -/
theorem between (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) (x : ℕ) (hx : 2*x+g ≤ 2*w) :
    ∃ v ∈ widths g t, x < v ∧ v < x+g := by
  obtain ⟨v,hv,h₁,h₂⟩ := nearby hw t ht room fail (2*x+g) hx
  exact ⟨v,hv,by omega,by omega⟩

theorem consecutive (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t)
    {x y : ℕ} (hx : x ∈ widths g t) (hy : y ∈ widths g t) (hxy : x < y)
    (adj : ∀ v ∈ widths g t, x < v → y ≤ v) : y-x < g := by
  have _ := hx
  have h : y ≤ w := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have cap := (t j).width
    omega
  by_contra! big
  obtain ⟨v,hv,h₁,h₂⟩ := between hw t ht room fail x (by omega)
  have := adj v hv h₁
  omega

/-- Count only scales of the parity of g. The strict endpoints remove one
more scale per distinct width than rounding the all-scale estimate up. -/
theorem parity_count (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (room : (1+3*w)*r ≤ 2^g) (fail : ¬ Separates C t) :
    w+1-g%2 ≤ (g-1) * (widths g t).card := by
  let band := fun v : ℕ => Ico (v+1-(g+1)/2) (v+g/2)
  have sub : range (w+1-g%2) ⊆ (widths g t).biUnion band := by
    intro i hi
    have bound := mem_range.mp hi
    obtain ⟨v,hv,hl,hr⟩ := nearby hw t ht room fail (2*i+g%2) (by omega)
    refine mem_biUnion.mpr ⟨v,hv,?_⟩
    change i ∈ Ico (v+1-(g+1)/2) (v+g/2)
    rw [mem_Ico]
    omega
  calc
    w+1-g%2 = (range (w+1-g%2)).card := (card_range _).symm
    _ ≤ ((widths g t).biUnion band).card := card_le_card sub
    _ ≤ ∑ v ∈ widths g t, (band v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ widths g t, (g-1) := by
      apply sum_le_sum
      intro v _
      change (Ico (v+1-(g+1)/2) (v+g/2)).card ≤ g-1
      rw [Nat.card_Ico]
      omega
    _ = (g-1) * (widths g t).card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem room_quarters {k : ℕ} (hk : 7 ≤ k) : 1+3*(4*k) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

/-- The middle half may be empty even for exponentially many terms. Only
terms spending more than half the width need the outer-quarter restriction. -/
theorem outer_quarters {k : ℕ} (hk : 7 ≤ k) (t : Fin r → Term (4*k))
    (ht : ∀ j, Binary (t j)) (hr : r ≤ 2^k)
    (outer : ∀ j, 2*k < (t j).u+(t j).v → (t j).v ≤ k ∨ 3*k ≤ (t j).v) :
    Separates 0 t := by
  have room : (1+3*(4*k))*r ≤ 2^(2*k) := by
    rw [two_mul k, pow_add]
    exact Nat.mul_le_mul (room_quarters hk) hr
  by_contra fail
  obtain ⟨v,hv,hl,hu⟩ := between (by omega) t ht room fail k (by omega)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have he := (mem_filter.mp hj).2
  have := outer j (by omega)
  omega

end PrimeOrb.Assist.Splits
end

#print axioms PrimeOrb.Assist.Splits.nearby
#print axioms PrimeOrb.Assist.Splits.endpoints
#print axioms PrimeOrb.Assist.Splits.between
#print axioms PrimeOrb.Assist.Splits.consecutive
#print axioms PrimeOrb.Assist.Splits.parity_count
#print axioms PrimeOrb.Assist.Splits.outer_quarters
