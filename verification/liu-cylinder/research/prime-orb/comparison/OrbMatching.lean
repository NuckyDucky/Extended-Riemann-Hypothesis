import OrbRowCover
import Mathlib.Combinatorics.Hall.Basic

/-!
# A matching of bad entries

Hall's theorem keeps the full bound on the number of distinct rows
and makes the columns distinct at the same time.
-/
noncomputable section
namespace PrimeOrb.Rows
open Finset Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

theorem hall {α : Type} [Fintype α] (X : Finset (α × α)) (h : ℕ)
    (cover : ∀ S : Finset α, (∀ x ∈ X, x.1 ∈ S ∨ x.2 ∈ S) → h < 2*S.card) :
    ∃ M : Finset (α × α), M ⊆ X ∧ h < 2*M.card ∧
      Set.InjOn Prod.fst (M : Set (α × α)) ∧ Set.InjOn Prod.snd (M : Set (α × α)) := by
  let d := Fintype.card α - (h/2+1)
  have top := cover univ (fun _ _ => Or.inl (mem_univ _))
  rw [card_univ] at top
  let rel (x : α) : α ⊕ Fin d → Prop := Sum.elim (fun y => (x,y) ∈ X) (fun _ => True)
  have cond : ∀ A : Finset α, A.card ≤ (univ.filter fun y => ∃ x ∈ A, rel x y).card := by
    intro A
    by_cases ha : A.Nonempty
    · let N := univ.filter (fun y => ∃ x ∈ A, (x,y) ∈ X)
      have c := cover (Aᶜ ∪ N) (by
        intro x hx
        by_cases l : x.1 ∈ A
        · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x.1,l,hx⟩))
        · exact Or.inl (mem_union_left _ (mem_compl.mpr l)))
      have u := card_union_le Aᶜ N
      rw [card_compl] at u
      have sub : N.disjSum (univ : Finset (Fin d)) ⊆
          (univ.filter fun y => ∃ x ∈ A, rel x y) := by
        intro z hz
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        cases z with
        | inl y => exact (mem_filter.mp (inl_mem_disjSum.mp hz)).2
        | inr i =>
          obtain ⟨x,hx⟩ := ha
          exact ⟨x,hx,True.intro⟩
      apply le_trans _ (card_le_card sub)
      rw [card_disjSum,card_univ,Fintype.card_fin]
      have := A.card_le_univ
      unfold d
      omega
    · simp [not_nonempty_iff_eq_empty.mp ha]
  obtain ⟨f,inj,edge⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp cond
  let M := univ.filter (fun x : α × α => f x.1 = Sum.inl x.2)
  have sub : univ.image f ⊆ (M.image Prod.snd).disjSum (univ : Finset (Fin d)) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    cases eq : f x with
    | inl y =>
      exact inl_mem_disjSum.mpr (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩)
    | inr i => exact inr_mem_disjSum.mpr (mem_univ _)
  have big := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,card_disjSum,card_univ,Fintype.card_fin] at big
  have img : (M.image Prod.snd).card ≤ M.card := card_image_le
  have m {x : α × α} (hx : x ∈ M) : f x.1 = Sum.inl x.2 := (mem_filter.mp hx).2
  refine ⟨M,?_,by unfold d at big; omega,?_,?_⟩
  · intro x hx
    have e := edge x.1
    rw [m hx] at e
    exact e
  · intro x hx y hy eq
    exact Prod.ext eq (Sum.inl.inj ((m hx).symm.trans ((congrArg f eq).trans (m hy))))
  · intro x hx y hy eq
    exact Prod.ext (inj ((m hx).trans ((congrArg Sum.inl eq).trans (m hy).symm))) eq

variable {C B D w k n r : ℕ}

theorem matching (hw : 0 < w) (tests : Tests C D w) (eq : 2^w = k*n)
    (t : Fin r → Term w) (ht : ∀ j, (t j).Small B)
    (bound : r * (B*w+1)^4 * (k*2) ≤ 2^(w/D)) (b : Fin r → ℝ) :
    ∃ M : Finset (Quad w), M ⊆ Erasure.errors (C+4) t b ∧ k*2^w < 2*M.card ∧
      Set.InjOn Prod.fst (M : Set (Quad w)) ∧ Set.InjOn Prod.snd (M : Set (Quad w)) :=
  hall _ _ (many hw tests eq t ht bound b)

/-- One exponential allowance for the list and the same factor again
on top of the alphabet size in the number of disjoint errors. -/
theorem frequent (s : Separation) :
    ∃ A E : ℕ, 0 < E ∧ ∀ B : ℕ, ∃ᶠ w : ℕ in atTop,
      ∀ r : ℕ, r ≤ 2^(w/E) → ∀ t : Fin r → Term w, (∀ j, (t j).Small B) →
        ∀ b : Fin r → ℝ, ∃ M : Finset (Quad w), M ⊆ Erasure.errors A t b ∧
          2^(w/E)*2^w < 2*M.card ∧ Set.InjOn Prod.fst (M : Set (Quad w)) ∧ Set.InjOn Prod.snd (M : Set (Quad w)) := by
  obtain ⟨C,D,hd,f⟩ := s
  let E := (D+1)*2
  refine ⟨C+4,E,by unfold E; omega,fun B => ?_⟩
  apply (f.and_eventually ((eventually_gt_atTop 0).and (Digits.count hd (2*B+1)))).mono
  rintro w ⟨ok,hw,cost⟩ r hr t ht b
  have eq : 2^w = 2^(w/E) * (2:ℕ)^(w-w/E) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.div_le_self ..)]
  apply matching hw ok eq t ht _ b
  have twice : 2^(w/E)*2^(w/E) ≤ (2:ℕ)^(w/(D+1)) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold E
    rw [← Nat.div_div_eq_div_mul]
    omega
  have gap : (B*w+1)^4 * 2 ≤ ((2*B+1)*w+1)^4 := by
    have e : 2*(B*w+1) ≤ (2*B+1)*w+1 := by nlinarith
    apply le_trans _ (Nat.pow_le_pow_left e 4)
    rw [mul_pow]
    omega
  calc
    _ = r * 2^(w/E) * ((B*w+1)^4 * 2) := by ring
    _ ≤ _ := (Nat.mul_le_mul ((Nat.mul_le_mul_right _ hr).trans twice) gap).trans cost

end PrimeOrb.Rows
end
#print axioms PrimeOrb.Rows.hall
#print axioms PrimeOrb.Rows.matching
#print axioms PrimeOrb.Rows.frequent
