import PrimeOrbCut29

/-!
# Compact initial polygons

The link interface and final partition verification are adapted from
OpenAI math, Tensor/Diagonal/PatchInitial at revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).

Each endpoint message at a vertex has at most 2^w attainable values.
Reject impossible messages at the other site by a local mask and
use just w bits for the equality. Keep the exact energy of each link.
-/

noncomputable section
namespace PrimeOrb.Depth
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {N w : ℕ} {X : Space}

/-- Cost of the sorted chord with endpoints i,j. -/
def fee (N i j : ℕ) : ℕ := Nat.dist i j * (N - Nat.dist i j)

def Rect (P : X.el → Prop) : Prop :=
  ∀ S x y, P x → P y → P (X.mix S x y)

theorem Rect.and {P Q : X.el → Prop} (p : Rect P) (q : Rect Q) :
    Rect (fun x => P x ∧ Q x) :=
  fun S x y h k => ⟨p S x y h.1 k.1, q S x y h.2 k.2⟩

theorem short_eq {i j : ℕ} {a b : X.el → Msg w} (ha : Local i a) (hb : Local j b)
    (few : Nat.card (Set.range a) ≤ 2^w) :
    ∃ (u v : X.el → Label w) (P : X.el → Prop),
      Local i u ∧ Local j v ∧ Rect P ∧
      ∀ z, u z = v z ∧ P z ↔ send (a z) = send (b z) := by
  classical
  let _ := Fintype.ofFinite (Set.range a)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Set.range a) ≤ Fintype.card (Label w) by
      rw [Fintype.card_eq_nat_card, Fintype.card_fin]
      exact few)
  let enc (u : Msg w) := if h : u ∈ Set.range a then e ⟨u,h⟩ else (default : Label w)
  refine ⟨_, _, fun z => b z ∈ Set.range a, ha.post enc, hb.post enc, ?_, ?_⟩
  · intro S x y hx hy
    rw [hb]
    split <;> assumption
  · intro z
    rw [send_inj.eq_iff]
    have hz : a z ∈ Set.range a := ⟨z,rfl⟩
    constructor
    · rintro ⟨eq,h⟩
      simp only [enc, dite_eq_left hz, dite_eq_left h] at eq
      exact congrArg Subtype.val (e.injective eq)
    · intro h
      change enc (a z) = enc (b z) ∧ b z ∈ Set.range a
      rw [← h]
      exact ⟨rfl,hz⟩

theorem link (W : Web N X) {i j : ℕ} (hi : i < N) (hj : j < N)
    {a b : X.el → Msg w} (ha : Local i a) (hb : Local j b)
    (few : Nat.card (Set.range a) ≤ 2^w) :
    ∃ (U : Web N X) (P : X.el → Prop), Rect P ∧
      (∀ z, U.Ok z ∧ P z ↔ W.Ok z ∧ send (a z) = send (b z)) ∧
      (∀ p, U.cost (inc p) = W.cost (inc p) + w * (hit p i + hit p j)) ∧
      U.cost potential = W.cost potential + w * fee N i j := by
  obtain ⟨u,v,P,hu,hv,hP,eq⟩ := short_eq ha hb few
  rcases le_total i j with h|h
  · obtain ⟨U,ok,cost⟩ := W.add (e := ⟨i,j,h,hj⟩) ⟨w,u,v,hu,hv⟩
    refine ⟨U,P,hP,fun z => ?_,fun p => cost _,?_⟩
    · rw [ok,and_assoc,← eq]
      rfl
    · rw [fee,Nat.dist_eq_sub_of_le h]
      exact cost _
  · obtain ⟨U,ok,cost⟩ := W.add (e := ⟨j,i,h,hi⟩) ⟨w,v,u,hv,hu⟩
    refine ⟨U,P,hP,fun z => ?_,fun p => ?_,?_⟩
    · rw [ok,and_assoc,← eq,show u z = v z ↔ v z = u z from eq_comm]
      rfl
    · rw [add_comm (hit p i)]
      exact cost _
    · rw [fee,Nat.dist_comm, Nat.dist_eq_sub_of_le h]
      exact cost _

variable {I : Type}

theorem links (W : Web N X) (s : Finset I)
    (f g : I → Dart ℕ)
    (hfN : ∀ i, (f i).1 < N) (hgN : ∀ i, (g i).1 < N)
    {a b : I → X.el → Msg w} (ha : ∀ i, Local (f i).1 (a i)) (hb : ∀ i, Local (g i).1 (b i))
    (few : ∀ i, Nat.card (Set.range (a i)) ≤ 2^w) :
    ∃ (U : Web N X) (P : X.el → Prop), Rect P ∧
      (∀ z, U.Ok z ∧ P z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, U.cost (inc p) = W.cost (inc p) + w * ∑ i ∈ s, (hit p (f i).1 + hit p (g i).1)) ∧
      U.cost potential = W.cost potential + w * ∑ i ∈ s, fee N (f i).1 (g i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨W, fun _ => True, fun _ _ _ _ _ => trivial, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,P,hP,ok,cost,energy⟩ := ih
    obtain ⟨U',P',hP',ok',cost',energy'⟩ := link U (hfN i) (hgN i) (ha i) (hb i) (few i)
    refine ⟨U',_,hP'.and hP,fun z => ?_,fun p => ?_,?_⟩
    · rw [← and_assoc,ok',and_right_comm,ok,Finset.forall_mem_insert,and_assoc]
      exact and_congr_right (fun _ => and_comm)
    · rw [cost',cost,Finset.sum_insert hi, mul_add w (hit _ _ + hit _ _) (∑ _ ∈ s, _)]
      omega
    · rw [energy',energy,Finset.sum_insert hi,mul_add]
      omega

end PrimeOrb.Depth
end

#print axioms PrimeOrb.Depth.links
