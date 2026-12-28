import WidthRunsCount
import WidthRetention

/-! ## At most one occupied run per prime -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

namespace Frame

variable (F : Frame)

variable {F} {p : Nat.Primes} {i j a c : ℕ}

lemma Address.index_eq (h : F.Address p i a) (k : F.Address p j c) : i = j := by
  have n : F.Near 1 := by
    have := F.dr
    have := zero_lt_one.trans F.qreal
    rw [Near,sub_self,abs_zero]
    positivity
  have x := h.inside n
  have y := k.inside n
  by_contra ne
  rcases F.separate (a := a) (c := c) h.mem k.mem (Or.inl ne) with u|u
  · linarith only [u,x.2,y.1,F.margin_pos]
  · linarith only [u,x.1,y.2,F.margin_pos]

theorem addresses {P : Finset Nat.Primes} (list : ∀ p, F.Target p → p ∈ P) :
    ∃ B : Finset ℕ, B.Nonempty ∧ B.card ≤ max 1 P.card ∧
      ∀ p i c, F.Address p i c → i ∈ B := by
  let B := F.indices.filter (fun i => ∃ p c, F.Address p i c)
  have h (i) (hi : i ∈ B) : ∃ p c, F.Address p i c := (mem_filter.mp hi).2
  by_cases e : B.Nonempty
  · choose! f g hfg using h
    refine ⟨B,e,?_,fun p i c a => mem_filter.mpr ⟨a.mem,p,c,a⟩⟩
    refine le_trans (Finset.card_le_card_of_injOn f
      (fun i hi => list _ (hfg i hi).hit) ?_) (le_max_right _ _)
    intro i hi j hj eq
    have u := hfg i hi
    rw [eq] at u
    exact u.index_eq (hfg j hj)
  · refine ⟨{F.D},singleton_nonempty _,by rw [card_singleton];exact le_max_left ..,?_⟩
    intro p i c h
    exact (e ⟨i,mem_filter.mpr ⟨h.mem,p,c,h⟩⟩).elim

theorem enough {P : Finset Nat.Primes} (list : ∀ p, F.Target p → p ∈ P)
    {m : ℕ} (hm : 2 ≤ m) (b : F.b ≤ m) (d : F.q*F.D ≤ m^3)
    (S : Nat.Primes → Prop) :
    ∃ T C : Band, RegularL F.b m F.q T C ∧ T.card ≤ m^3 ∧
      (∀ u, F.Near u → ∀ p : Nat.Primes,
      (F.atPrime u p ∈ T.carrier ↔ F.Target p ∧ S p) ∧
      (F.atPrime u p ∈ C.carrier ↔ F.Target p ∧ S p)) ∧
      ∀ U : Band, (∀ t ∈ U.intervals, Starts T t.1) → U.card ≤ max 1 P.card := by
  obtain ⟨B,hb,sz,use⟩ := addresses list
  obtain ⟨σ,mono,land,fix⟩ := retract B hb
  obtain ⟨a,ha,sel⟩ := F.pick S
  have right (p i c) (h : F.Address p i c) : (a ∘ σ) i = c ↔ S p := by
    rw [Function.comp_apply,fix i (use p i c h)]
    exact sel p i c h
  have cap (i) : (a ∘ σ) i ≤ F.r := ha _
  obtain ⟨C,reg,read⟩ := F.regular_at hm b d S (a ∘ σ) cap (F.read_at S _ cap right)
  refine ⟨F.band (a ∘ σ),C,reg,?_,read,fun U h => (piece_count mono land U h).trans sz⟩
  exact (F.count _).trans_le ((Nat.sub_le ..).trans d)

end Frame

#print axioms Frame.Address.index_eq
#print axioms Frame.addresses
#print axioms Frame.enough
end OrbArithmetic.Sampling
