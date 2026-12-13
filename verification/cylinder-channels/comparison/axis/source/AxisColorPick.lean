import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# One polynomial positive on many closed cells

First choose the most frequent winner at left endpoints. Each failed
cell for this winner costs a distinct real root, including failure at
the right endpoint. Only the degree of that one polynomial is spent.
-/
namespace FieldTarget.AxisColor
open Finset
open scoped Classical

variable {ι G : Type*}

/-- If a positive left endpoint does not suffice, a real root intervenes. -/
private theorem failed {P : Polynomial ℝ} {x y : ℝ}
    (hx : 0 < P.eval x) (h : ¬ ∀ u ∈ Set.Icc x y, 0 < P.eval u) :
    ∃ u ∈ Set.Icc x y, u ∈ P.roots.toFinset := by
  push Not at h
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc' hu.1 P.continuousOn
    (show (0:ℝ) ∈ Set.Icc (P.eval u) (P.eval x) from ⟨he,hx.le⟩)
  have hn : P ≠ 0 := by
    intro hp
    simp [hp] at hx
  exact ⟨v,⟨hv.1,hv.2.trans hu.2⟩,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hn).mpr hv0)⟩

theorem keep (S : Finset ι) (x y : ι → ℝ) (P : Polynomial ℝ)
    (hsep : ∀ i j, i ≠ j → y i < x j ∨ y j < x i)
    (hp : ∀ i ∈ S, 0 < P.eval (x i)) {k : ℕ} (hk : k + P.natDegree ≤ S.card) :
    ∃ T : Finset ι, T.card = k ∧
      ∀ i ∈ T, ∀ u ∈ Set.Icc (x i) (y i), 0 < P.eval u := by
  let good (i : ι) := ∀ u ∈ Set.Icc (x i) (y i), 0 < P.eval u
  let bad := S.filter (fun i => ¬good i)
  have bad_root (i : ι) (hi : i ∈ bad) :
      ∃ u ∈ Set.Icc (x i) (y i), u ∈ P.roots.toFinset :=
    failed (hp i (mem_filter.mp hi).1) (mem_filter.mp hi).2
  choose! r hr hmem using bad_root
  have hb : bad.card ≤ P.roots.toFinset.card := by
    apply card_le_card_of_injOn r (fun i hi => hmem i hi)
    intro i hi j hj he
    by_contra hne
    obtain ⟨hi₁,hi₂⟩ := hr i hi
    obtain ⟨hj₁,hj₂⟩ := hr j hj
    rcases hsep i j hne with h | h
    · exact h.not_ge (hj₁.trans (he ▸ hi₂))
    · exact h.not_ge (hi₁.trans (he.symm ▸ hj₂))
  have hbad : bad.card ≤ P.natDegree :=
    hb.trans ((Multiset.toFinset_card_le P.roots).trans P.card_roots')
  have htot : (S.filter good).card + bad.card = S.card :=
    card_filter_add_card_filter_not good
  obtain ⟨T,hs,hc⟩ := exists_subset_card_eq (show k ≤ (S.filter good).card by omega)
  exact ⟨T,hc,fun _ hi => (mem_filter.mp (hs hi)).2⟩

theorem pick [Fintype ι] [Fintype G] [Nonempty G] (x y : ι → ℝ) (Q : G → Polynomial ℝ)
    (hsep : ∀ i j, i ≠ j → y i < x j ∨ y j < x i)
    (hw : ∀ i, ∃ g, 0 < (Q g).eval (x i)) {k D : ℕ}
    (hd : ∀ g, (Q g).natDegree ≤ D)
    (hk : Fintype.card G * (k + D) ≤ Fintype.card ι) :
    ∃ g, ∃ T : Finset ι, T.card = k ∧
      ∀ i ∈ T, ∀ u ∈ Set.Icc (x i) (y i), 0 < (Q g).eval u := by
  choose winner hwinner using hw
  have h : (univ : Finset G).card * (k + D) ≤ (univ : Finset ι).card := by
    simpa only [card_univ] using hk
  obtain ⟨g,_,hg⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun i _ => mem_univ (winner i)) univ_nonempty h
  refine ⟨g,keep _ x y (Q g) hsep ?_ ((Nat.add_le_add_left (hd g) k).trans hg)⟩
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact hwinner i

end FieldTarget.AxisColor

#print axioms FieldTarget.AxisColor.keep
#print axioms FieldTarget.AxisColor.pick
