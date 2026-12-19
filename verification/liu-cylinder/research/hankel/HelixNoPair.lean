import HelixPhaseReflection

/-! Why two fixed visits are never the minimum. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- With one of each scarce digit available, no pair of phases covers
the cube. Choose different axes to spoil the two readings. The only
obstruction to doing so forces both phases to miss the same digit. -/
theorem escape_pair (e f : Fin 3 → ℕ) :
    ∃ a b c : Fin 3, usesDigit 0 a b c ≤ 1 ∧ usesDigit 2 a b c ≤ 1 ∧
      ¬ hits e a b c ∧ ¬ hits f a b c := by
  have cheap : ∀ a b : Fin 3, a ≠ b →
      (usesDigit 0 a b 1 ≤ 1 ∧ usesDigit 2 a b 1 ≤ 1) ∧
      (usesDigit 0 a 1 b ≤ 1 ∧ usesDigit 2 a 1 b ≤ 1) ∧
      (usesDigit 0 1 a b ≤ 1 ∧ usesDigit 2 1 a b ≤ 1) := by decide +kernel
  by_cases h : missed (e 0) = missed (f 1)
  · by_cases g : missed (e 0) = missed (f 2)
    · by_cases j : missed (e 1) = missed (f 2)
      · have single : ∀ a : Fin 3, usesDigit 0 1 a 1 ≤ 1 ∧ usesDigit 2 1 a 1 ≤ 1 := by
          decide +kernel
        have hj := j.trans (g.symm.trans h)
        exact ⟨1,missed (e 1),1,(single _).1,(single _).2,
          fun he => he.2.1 rfl,fun hf => hf.2.1 hj⟩
      · have z := (cheap _ _ j).2.2
        exact ⟨_,_,_,z.1,z.2,fun he => he.2.1 rfl,fun hf => hf.2.2 rfl⟩
    · have z := (cheap _ _ g).2.1
      exact ⟨_,_,_,z.1,z.2,fun he => he.1 rfl,fun hf => hf.2.2 rfl⟩
  · have z := (cheap _ _ h).1
    exact ⟨_,_,_,z.1,z.2,fun he => he.1 rfl,fun hf => hf.2.1 rfl⟩

variable {ι : Type*} [Fintype ι] {q : ι → Fin 3 → ℕ} {k s : ℕ}

theorem coversDigits.nonempty (h : coversDigits k s q) : 1 ≤ Fintype.card ι := by
  obtain ⟨l,_⟩ := h 1 1 1 (Nat.zero_le _) (Nat.zero_le _)
  exact Fintype.card_pos_iff.mpr ⟨l⟩

theorem need_three (h : coversDigits 1 1 q) : 3 ≤ Fintype.card ι := by
  classical
  by_contra! hn
  obtain ⟨l,_⟩ := h 1 1 1 (by decide) (by decide)
  obtain ⟨i,j,ht⟩ : ∃ i j : ι, ∀ t, t = i ∨ t = j := by
    by_cases hc : (univ : Finset ι).card = 2
    · obtain ⟨i,j,_,hu⟩ := card_eq_two.mp hc
      exact ⟨i,j,fun t => by
        have hx := mem_univ t
        rw [hu] at hx
        simpa using hx⟩
    · rw [card_univ] at hc
      have hh : (univ : Finset ι).card ≤ 1 := by rw [card_univ];omega
      exact ⟨l,l,fun t => Or.inl (card_le_one.mp hh t (mem_univ _) l (mem_univ _))⟩
  obtain ⟨a,b,c,h₀,h₂,hi,hj⟩ := escape_pair (q i) (q j)
  obtain ⟨t,he⟩ := h a b c h₀ h₂
  rcases ht t with rfl | rfl
  · exact hi he
  · exact hj he

#print axioms escape_pair
#print axioms coversDigits.nonempty
#print axioms need_three
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
