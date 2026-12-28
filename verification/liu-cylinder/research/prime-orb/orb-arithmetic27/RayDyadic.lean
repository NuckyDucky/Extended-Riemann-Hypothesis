import RayCut

/-! ## Finite dyadic cells with uniform prefix control -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

abbrev Cell := ℝ × ℝ

def hit (v : ℝ) (p : Cell) : Prop := p.1 ≤ v ∧ v < p.2

structure Tree (n : ℕ) (l r : ℝ) (C : Finset Cell) : Prop where
  root : (l,r) ∈ C
  sub : ∀ p ∈ C, l ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ r
  count : C.card + 1 ≤ 2^(n+1)
  cover : ∀ v, (C.filter (hit v)).card ≤ n+1
  prefix_le : ∀ (F : ℝ → ℝ) (L E : ℝ), 0 ≤ L → 0 ≤ E →
    (∀ p ∈ C, |F p.2-F p.1| ≤ L) →
    (∀ x ∈ Set.Icc l r, ∀ y ∈ Set.Icc l r, x ≤ y → y-x ≤ (r-l)/2^n → |F y-F x| ≤ E) →
    ∀ x ∈ Set.Icc l r, |F x-F l| ≤ n*L+E

namespace Tree
variable {n : ℕ} {l r a : ℝ} {C A B : Finset Cell}

lemma outside (t : Tree n l r C) (v : ℝ) (hv : ¬(l ≤ v ∧ v < r)) :
    C.filter (hit v) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨mem,x,y⟩ := mem_filter.mp hp
  obtain ⟨s,_,q⟩ := t.sub p mem
  exact hv ⟨s.trans x,y.trans_le q⟩

lemma merge (t : Tree n l a A) (s : Tree n a r B) (ha : 2*a = l+r)
    (al : l < a) (ar : a < r) : Tree (n+1) l r (insert (l,r) (A ∪ B)) := by
  refine ⟨mem_insert_self ..,?_,?_,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨le_rfl,al.trans ar,le_rfl⟩
    rcases mem_union.mp hp with i | i
    · obtain ⟨x,y,z⟩ := t.sub p i
      exact ⟨x,y,z.trans ar.le⟩
    · obtain ⟨x,y,z⟩ := s.sub p i
      exact ⟨al.le.trans x,y,z⟩
  · have hi := card_insert_le (l,r) (A ∪ B)
    have hu := card_union_le A B
    have hl := t.count
    have hr := s.count
    rw [pow_succ (2:ℕ) (n+1)]
    omega
  · intro v
    have huv : ((A ∪ B).filter (hit v)).card ≤ n+1 := by
      rw [filter_union]
      rcases lt_or_ge v a with h | h
      · rw [s.outside v (fun bad => h.not_ge bad.1),union_empty]
        exact t.cover v
      · rw [t.outside v (fun bad => bad.2.not_ge h),empty_union]
        exact s.cover v
    rw [filter_insert]
    split
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right huv 1)
    · exact huv.trans (Nat.le_succ _)
  intro F L E hL hE ht small x hx
  have left : ∀ p ∈ A, |F p.2 - F p.1| ≤ L := fun p hp =>
    ht p (mem_insert_of_mem (mem_union_left _ hp))
  have right : ∀ p ∈ B, |F p.2 - F p.1| ≤ L := fun p hp =>
    ht p (mem_insert_of_mem (mem_union_right _ hp))
  have eq₁ : (a-l)/2^n = (r-l)/2^(n+1) := by rw [pow_succ]; field_simp; linarith
  have eq₂ : (r-a)/2^n = (r-l)/2^(n+1) := by rw [pow_succ]; field_simp; linarith
  have sub₁ := Set.Icc_subset_Icc (le_refl l) ar.le
  have sub₂ := Set.Icc_subset_Icc al.le (le_refl r)
  rcases le_total x a with h | h
  · have b := t.prefix_le F L E hL hE left (fun u hu v hv uv q =>
      small u (sub₁ hu) v (sub₁ hv) uv (q.trans_eq eq₁)) x ⟨hx.1,h⟩
    push_cast
    linarith only [b,hL]
  · have b := s.prefix_le F L E hL hE right (fun u hu v hv uv q =>
      small u (sub₂ hu) v (sub₂ hv) uv (q.trans_eq eq₂)) x ⟨h,hx.2⟩
    have d : |F a-F l| ≤ L := left _ t.root
    push_cast
    exact (abs_sub_le _ (F a) _).trans ((add_le_add b d).trans (by linarith))

theorem exists_tree (n : ℕ) (l r : ℝ) (lr : l < r) : ∃ C, Tree n l r C := by
  induction n generalizing l r with
  | zero =>
    refine ⟨{(l,r)},mem_singleton_self _,?_,by simp,?_,?_⟩
    · intro p hp
      rw [mem_singleton.mp hp]
      exact ⟨le_rfl,lr,le_rfl⟩
    · intro v
      exact (card_filter_le _ _).trans (by simp)
    intro F L E _ _ _ small x hx
    simpa using small l ⟨le_rfl,lr.le⟩ x hx hx.1 (by rw [pow_zero,div_one]; exact sub_le_sub hx.2 le_rfl)
  | succ n ih =>
    obtain ⟨A,t⟩ := ih l ((l+r)/2) (by linarith)
    obtain ⟨B,s⟩ := ih ((l+r)/2) r (by linarith)
    exact ⟨_,merge t s (by ring) (by linarith) (by linarith)⟩

end Tree

#print axioms Tree.merge
#print axioms Tree.exists_tree
end OrbArithmetic.Sharp
