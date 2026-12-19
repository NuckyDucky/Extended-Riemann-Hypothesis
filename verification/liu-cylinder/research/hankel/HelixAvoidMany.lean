import HelixAvoid

/-! A common offset for finitely many comparisons in any finite dimension. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {α ι : Type*} [DecidableEq ι]

/-- Each prohibited coincidence is either permanent or it excludes at most one value
on each coordinate line. A witness that escapes it rules out permanence everywhere. -/
theorem dodge_many (T : Finset α) (bad : α → (ι → ℕ) → Prop)
    (h : ∀ t ∈ T, ∀ x i r s, bad t (Function.update x i r) →
          bad t (Function.update x i s) → r = s ∨ bad t x)
    (hw : ∀ t ∈ T, ∃ x, ¬ bad t x)
    (S : Finset ι) :
    ∃ z : ι → ℕ, (∀ i ∈ S, z i ≤ T.card) ∧
      ∀ t ∈ T, ∃ x, (∀ i ∈ S, x i = z i) ∧ ¬bad t x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,?_⟩
    intro t ht
    obtain ⟨x,hx⟩ := hw t ht
    exact ⟨x,by simp,hx⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz,good⟩ := ih
    have hw' (t : α) : ∃ x, t ∈ T → (∀ j ∈ S, x j = z j) ∧ ¬bad t x := by
      by_cases ht : t ∈ T
      · obtain ⟨x,hx⟩ := good t ht
        exact ⟨x,fun _ => hx⟩
      · exact ⟨z,fun he => (ht he).elim⟩
    choose w hgood using hw'
    obtain ⟨n,hn,hout⟩ := dodge T (fun t a => bad t (Function.update (w t) i a))
      (fun t ht r s hr hs => (h t ht (w t) i r s hr hs).resolve_right (hgood t ht).2)
    refine ⟨Function.update z i n,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using hn
      · have hne : j ≠ i := fun he => hi (he ▸ hj)
        simpa [hne] using hz j hj
    · intro t ht
      refine ⟨Function.update (w t) i n,?_,hout t ht⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp
      · have hne : j ≠ i := fun he => hi (he ▸ hj)
        simpa [hne] using (hgood t ht).1 j hj

theorem dodge_all [Fintype ι] (T : Finset α) (bad : α → (ι → ℕ) → Prop)
    (h : ∀ t ∈ T, ∀ x i r s, bad t (Function.update x i r) →
          bad t (Function.update x i s) → r = s ∨ bad t x)
    (hw : ∀ t ∈ T, ∃ x, ¬ bad t x) :
    ∃ z : ι → ℕ, (∀ i, z i ≤ T.card) ∧ ∀ t ∈ T, ¬bad t z := by
  obtain ⟨z,hz,hwz⟩ := dodge_many T bad h hw univ
  refine ⟨z,fun i => hz i (mem_univ _),?_⟩
  intro t ht
  obtain ⟨x,hx,hn⟩ := hwz t ht
  have he : x = z := funext fun i => hx i (mem_univ i)
  exact he ▸ hn

#print axioms dodge_many
#print axioms dodge_all
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
