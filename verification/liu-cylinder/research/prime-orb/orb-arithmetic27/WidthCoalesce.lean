import WidthTiles

/-! ## Joining touching pieces without changing the measured set -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

def Starts (L : Band) (x : ℝ) : Prop :=
  (∃ i ∈ L.intervals, i.1 = x) ∧ ∀ j ∈ L.intervals, j.2 ≠ x

lemma follows {L : Band} {i j : ℝ × ℝ} (hi : i ∈ L.intervals) (hj : j ∈ L.intervals)
    (e : i.2 = j.1) :
    ∃ M : Band, M.card < L.card ∧ M.carrier = L.carrier ∧
      (∀ x, Starts M x → Starts L x) := by
  have li := L.lt i hi
  have lj := L.lt j hj
  have ij : i ≠ j := by intro h;rw [h] at e;exact lj.ne e.symm
  let R := (L.intervals.erase i).erase j
  let t := (i.1,j.2)
  have rest (p) : p ∈ R ↔ p ≠ j ∧ p ≠ i ∧ p ∈ L.intervals := by
    simp only [R,mem_erase]
  have dis (p) (hp : p ∈ R) : p.2 ≤ t.1 ∨ t.2 ≤ p.1 := by
    obtain ⟨pj,pi,mem⟩ := (rest p).mp hp
    rcases L.separated _ mem _ hi pi with a|a
    · exact Or.inl a
    rcases L.separated _ mem _ hj pj with b|b
    · linarith only [a,b,e,L.lt p mem]
    exact Or.inr b
  have starts (p) (hp : p ∈ insert t R) : ∃ k ∈ L.intervals, k.1 = p.1 := by
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨i,hi,rfl⟩
    exact ⟨p,((rest p).mp h).2.2,rfl⟩
  have clear (p) (hp : p ∈ insert t R) : i.2 ≠ p.1 := by
    rcases mem_insert.mp hp with rfl|h
    · exact li.ne'
    have lp := L.lt p ((rest p).mp h).2.2
    rcases dis p h with a|a
    · exact (lp.trans_le a |>.trans li).ne'
    exact (e.trans_lt (lj.trans_le a)).ne
  let M : Band := {
    intervals := insert t R
    pos := by
      intro p hp
      obtain ⟨k,mem,hk⟩ := starts p hp
      exact (L.pos k mem).trans_eq hk
    lt := by
      intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact li.trans (e.trans_lt lj)
      exact L.lt _ ((rest p).mp h).2.2
    separated := by
      intro p hp q hq ne
      rcases mem_insert.mp hp with rfl|a <;> rcases mem_insert.mp hq with rfl|b
      · exact (ne rfl).elim
      · exact (dis _ b).symm
      · exact dis _ a
      · exact L.separated _ ((rest p).mp a).2.2 _ ((rest q).mp b).2.2 ne }
  refine ⟨M,?_,?_,?_⟩
  · have h := Finset.card_erase_add_one hi
    have k := Finset.card_erase_add_one (mem_erase.mpr ⟨ij.symm,hj⟩)
    have a := Finset.card_insert_le t R
    change (insert t R).card < L.intervals.card
    unfold R at a ⊢
    omega
  · ext x
    rw [Band.mem_carrier,Band.mem_carrier]
    constructor
    · rintro ⟨p,hp,l,u⟩
      rcases mem_insert.mp hp with rfl|h
      · by_cases he : x ≤ i.2
        · exact ⟨i,hi,l,he⟩
        exact ⟨j,hj,e.symm.trans_le (le_of_not_ge he),u⟩
      exact ⟨p,((rest p).mp h).2.2,l,u⟩
    · rintro ⟨p,hp,l,u⟩
      by_cases pi : p = i
      · subst p
        exact ⟨t,mem_insert_self ..,l,u.trans (e.trans_le lj.le)⟩
      by_cases pj : p = j
      · subst p
        exact ⟨t,mem_insert_self ..,(li.le.trans_eq e).trans l,u⟩
      exact ⟨p,mem_insert_of_mem ((rest p).mpr ⟨pj,pi,hp⟩),l,u⟩
  · rintro x ⟨⟨p,hp,rfl⟩,first⟩
    refine ⟨starts _ hp,fun k hk => ?_⟩
    by_cases ki : k = i
    · subst k;exact clear _ hp
    by_cases kj : k = j
    · subst k;exact first t (mem_insert_self ..)
    exact first k (mem_insert_of_mem ((rest k).mpr ⟨kj,ki,hk⟩))

theorem compress (L : Band) :
    ∃ M : Band, M.card ≤ L.card ∧ M.carrier = L.carrier ∧
      ∀ i ∈ M.intervals, Starts L i.1 := by
  suffices h : ∀ n : ℕ, ∀ T : Band, T.card ≤ n →
      ∃ M : Band, M.card ≤ T.card ∧ M.carrier = T.carrier ∧
        ∀ i ∈ M.intervals, Starts T i.1 from h L.card L le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T ht
    by_cases e : ∃ i ∈ T.intervals, ∃ j ∈ T.intervals, i.2 = j.1
    · obtain ⟨i,hi,j,hj,h⟩ := e
      obtain ⟨U,lt,eq,start⟩ := follows hi hj h
      obtain ⟨M,c,a,f⟩ := ih _ (lt.trans_le ht) U le_rfl
      exact ⟨M,c.trans lt.le,a.trans eq,fun k hk => start _ (f k hk)⟩
    · exact ⟨T,le_rfl,rfl,fun i hi => ⟨⟨i,hi,rfl⟩,fun j hj h => e ⟨j,hj,i,hi,h⟩⟩⟩

#print axioms follows
#print axioms compress
end OrbArithmetic.Sampling
