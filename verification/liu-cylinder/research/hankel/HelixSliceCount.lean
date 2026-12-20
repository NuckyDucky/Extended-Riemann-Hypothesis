import HelixDigitWitness

/-! Count the three slices to bound any fixed schedule from below. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ι : Type*} [Fintype ι]

def sliceSet (q : ι → Fin 3 → ℕ) (a : Fin 3) :=
  univ.filter fun l => a ≠ missed (q l 0)

/-- Each visit can contribute to exactly two of the three slices. -/
theorem slice_total (q : ι → Fin 3 → ℕ) :
    (sliceSet q 0).card + (sliceSet q 1).card + (sliceSet q 2).card = 2*Fintype.card ι := by
  have step (x : Fin 3) : ∑ a : Fin 3, (if a ≠ x then 1 else 0 : ℕ) = 2 := by
    fin_cases x <;> decide
  have h : ∑ a : Fin 3, (sliceSet q a).card = 2*Fintype.card ι := by
    simp only [sliceSet,card_filter]
    rw [sum_comm]
    simp only [step]
    simp [mul_comm]
  simpa [Fin.sum_univ_three,add_assoc] using h

theorem slice_min (q : ι → Fin 3 → ℕ) (a : Fin 3)
    (h : ∀ b c : Fin 3, b ≠ 0 ∨ c ≠ 0 → ∃ l, hits (q l) a b c) :
    3 ≤ (sliceSet q a).card := by
  classical
  by_contra! hl
  obtain ⟨l,hl'⟩ := h 1 1 (Or.inl (by decide))
  have h₀ : l ∈ sliceSet q a := mem_filter.mpr ⟨mem_univ _,hl'.1⟩
  obtain ⟨i,j,hs⟩ : ∃ i j : ι, ∀ t ∈ sliceSet q a, t = i ∨ t = j := by
    by_cases he : (sliceSet q a).card = 2
    · obtain ⟨i,j,_,hij⟩ := card_eq_two.mp he
      exact ⟨i,j,by simp [hij]⟩
    · have h1 : (sliceSet q a).card ≤ 1 := by omega
      exact ⟨l,l,fun t ht => Or.inl (card_le_one.mp h1 t ht l h₀)⟩
  obtain ⟨b,c,hn,hi,hj⟩ := hide_square (q i) (q j)
  obtain ⟨t,ht⟩ := h b c hn
  rcases hs t (mem_filter.mpr ⟨mem_univ _,ht.1⟩) with rfl|rfl
  · exact hi.elim ht.2.1 ht.2.2
  · exact hj.elim ht.2.1 ht.2.2

/-- The two nonzero first digits require three visits each.
The zero slice needs at least one further contribution. -/
theorem four_lower {q : ι → Fin 3 → ℕ} (h : covers 330 q) : 4 ≤ Fintype.card ι := by
  have h3 (a : Fin 3) (ha : a ≠ 0) : 3 ≤ (sliceSet q a).card := by
    apply slice_min
    intro b c hbc
    obtain ⟨x,hx,hy,hz,hd,_⟩ := digit_witness a b c
    obtain ⟨l,hl⟩ := h x (hd ⟨ha,hbc⟩)
    exact ⟨l,by rw [← hx,← hy,← hz];exact (hits_iff _ _).mpr hl⟩
  obtain ⟨l,hl⟩ := h ![3,1,1] (by rw [three_weight];decide)
  have hv := (hits_iff _ _).mpr hl
  have h0 : 0 < (sliceSet q 0).card :=
    card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hv.1⟩⟩
  have h1 := h3 1 (by decide)
  have h2 := h3 2 (by decide)
  have he := slice_total q
  omega

/-- Two powers of three already force three contributions in every slice. -/
theorem five_lower {q : ι → Fin 3 → ℕ} (h : covers N q) (hn : 990 ∣ N) :
    5 ≤ Fintype.card ι := by
  have h3 (a : Fin 3) : 3 ≤ (sliceSet q a).card := by
    apply slice_min
    intro b c hbc
    obtain ⟨x,hx,hy,hz,_,hd⟩ := digit_witness a b c
    obtain ⟨l,hl⟩ := h x (dvd_trans (hd hbc) hn)
    exact ⟨l,by rw [← hx,← hy,← hz];exact (hits_iff _ _).mpr hl⟩
  have h0 := h3 0
  have h1 := h3 1
  have h2 := h3 2
  have he := slice_total q
  omega

#print axioms slice_total
#print axioms slice_min
#print axioms four_lower
#print axioms five_lower
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
