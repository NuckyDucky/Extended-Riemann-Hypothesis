import LibrarianHelixSpan29

noncomputable section
namespace PrimeOrb.HelixSums29
open Finset FieldTarget.CylinderThesis.Ellipse
variable {d N : ℕ} {ps : List ℕ}

def fromSet (p : Bool) (s : Finset (Fin d)) : Mask d :=
  fun i => if i ∈ s then !p else p

@[simp] theorem changes_fromSet (p : Bool) (s : Finset (Fin d)) :
    changes p (fromSet p s) = s := by
  ext i
  cases p <;> by_cases h : i ∈ s <;> simp [changes,fromSet,h]

theorem changesEquiv (p : Bool) : Function.Bijective (changes (d := d) p) :=
  ⟨changes_injective p, fun s => ⟨fromSet p s,changes_fromSet p s⟩⟩

theorem overlap_mask (h : d ≤ cost false N + cost true N) :
    ∃ t : Mask d, (changes false t).card ≤ cost false N ∧
      (changes true t).card ≤ cost true N := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show min d (cost false N) ≤ (univ : Finset (Fin d)).card by simp)
  let t := fromSet false s
  have he : (changes false t).card = min d (cost false N) := by
    rw [show changes false t = s from changes_fromSet false s,hs]
  have hh := changes_true t
  rw [← changes_false] at hh
  exact ⟨t,by omega,by omega⟩

theorem binary_agree (t e : Mask d) :
    column false t (vertex e) = column true t (vertex e) := by
  apply prod_congr rfl
  intro i _
  unfold vertex
  cases e i <;> cases t i <;> norm_num [row]

theorem at_three (p : Bool) (t : Mask d) (i : Fin d) :
    column p t (fun j => if j = i then 3 else 0) = row p (t i) 3 := by
  unfold column
  rw [prod_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hji
    cases p <;> cases t j <;> norm_num [row,hji]

theorem binary_obstruction (hi : independent ps) (hn : 0 < N) (hd : 0 < ps.length)
    (h : ps.length ≤ cost false N + cost true N) :
    ∃ f ∈ mixtures ps N, ∃ g ∈ mixtures ps N, f ≠ g ∧
      ∀ e : Mask ps.length, f (vertex e) = g (vertex e) := by
  obtain ⟨t,ha,hb⟩ := overlap_mask h
  refine ⟨_,column_mem hi hn false t ha,_,column_mem hi hn true t hb,?_,binary_agree t⟩
  let i : Fin ps.length := ⟨0,hd⟩
  intro he
  have ht := congrFun he (fun j => if j = i then 3 else 0)
  rw [at_three,at_three] at ht
  cases hti : t i <;> norm_num [row,hti] at ht

theorem binary_iff (hi : independent ps) (hn : 0 < N) (hd : 0 < ps.length) :
    Set.InjOn (fun f : Reading ps.length => fun e : Mask ps.length => f (vertex e))
      (mixtures ps N : Set (Reading ps.length)) ↔ cost false N + cost true N < ps.length := by
  refine ⟨fun h => ?_,binary_of_lt hi hn⟩
  by_contra hle
  obtain ⟨f,hf,g,hg,hne,he⟩ := binary_obstruction hi hn hd (le_of_not_gt hle)
  exact hne (h hf hg (funext he))

#print axioms overlap_mask
#print axioms binary_obstruction
#print axioms binary_iff
end PrimeOrb.HelixSums29
end
