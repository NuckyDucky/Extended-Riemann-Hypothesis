import PrimeOrbFibreBasis29

/-!
# Pointwise reflected ranks suffice

Only m selected letters need a rank bound on the first family. The
second family may have a separate basis at each output letter. The
triangular equations are extended back to the original entries before
the two factors are paired, preserving the matching of their indices.
-/
noncomputable section
namespace PrimeOrb.Fibres
open PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}


variable {n s : ℕ}

theorem projected [Fintype P] [Fintype Q] (A B : P → Form w) (U : Q → Form w)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hb : 0 < b) (hh : 0 < h)
    (hA : ∀ i a u, |A i a u| ≤ 2^w) (hB : ∀ i a u, |B i a u| ≤ 2^w)
    (hU : ∀ i a u, |U i a u| ≤ 2^w)
    (d : Fin m → Label w) (hd : Function.Injective d)
    (ra : ∀ k, rank (atLetter A (d k)) ≤ n)
    (rb : ∀ c, rank (atLetter B c) ≤ n)
    (ru : rank (whole U) ≤ s) (hr : Room w m b h n s) :
    ∃ (F : Pair w → ℤ) (q : Pair w), (∀ p, |F p| ≤ 2^((h+b+2)*w)) ∧ F q ≠ 0 ∧
      (∀ i, ∑ p, F p * U i p.1 p.2 = 0) ∧ Vanish A B F q := by
  obtain ⟨A',a,a'⟩ := letters A hA n
  obtain ⟨B',u,u'⟩ := letters B hB n
  obtain ⟨U',v,v'⟩ := all_rows U hU ru
  have room : Room w m b h (Fintype.card (Fin n)) (Fintype.card (Fin s)) := by
    simpa only [Fintype.card_fin] using hr
  obtain ⟨x,c,hx⟩ := frame A' d hw hb a room.1 m le_rfl
  obtain ⟨z,hz⟩ := make A' B' U' d c x hw hm hn hh a u v hx.bound room.2
  obtain ⟨lx,lz⟩ := lift_before (A := A) (B := B) (U := U)
    (fun k => a' _ (ra k)) (fun k => u' _ (rb _)) v' hx hz
  obtain ⟨q,hq,hkill⟩ := chooseOutput hd lx lz
  exact ⟨mask d x z,q,bound_mask d x z hw hn hx.bound hz.bound,hq,lz.kill,hkill⟩

open FieldTarget.CylinderShop

def left (t : Fin r → Term w) (T : Finset (Fin r)) :
    Channels T (fun j => (t j).u) → Form w :=
  fun i a d => top (CylinderShop.flip (t i.1)) a d i.2.1 i.2.2

def right (t : Fin r → Term w) (T : Finset (Fin r)) :
    Channels T (fun j => (t j).u) → Form w :=
  fun i a c => bottom (CylinderShop.flip (t i.1)) c a i.2.2 i.2.1

def ordinary (t : Fin r → Term w) (S : Finset (Fin r)) :
    Channels S (fun j => (t j).v) → Form w :=
  fun i a u => top (t i.1) a u i.2.1 i.2.2

/-- The list has arbitrary cardinality. Even the bases of the two
reflected factors can vary independently with the selected output letter. -/
theorem by_rank (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (S T : Finset (Fin r)) (all : ∀ j, j ∈ S ∨ j ∈ T)
    (hw : 0 < w) (hm : 0 < m) (hn : m ≤ 2^w) (hb : 0 < b) (hh : 0 < h)
    (d : Fin m → Label w) (hd : Function.Injective d)
    (ra : ∀ k, rank (atLetter (left t T) (d k)) ≤ n)
    (rb : ∀ c, rank (atLetter (right t T) c) ≤ n)
    (ru : rank (whole (ordinary t S)) ≤ s) (hr : Room w m b h n s) :
    Separates (h+b+2) t := by
  obtain ⟨F,z,height,nz,kill,vanish⟩ := projected (left t T) (right t T) (ordinary t S)
    hw hm hn hb hh (fun i _ _ => small_top (flip_binary (ht i.1)) _ _ _ _)
    (fun i _ _ => small_bottom (flip_binary (ht i.1)) _ _ _ _)
    (fun i _ _ => small_top (ht i.1) _ _ _ _) d hd ra rb ru hr
  apply singleton t F z height nz
  intro j
  rcases all j with s|s
  · simp only [trace_split,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    have zero := kill ⟨⟨j,s⟩,k⟩
    change (∑ p, F p * top (t j) p.1 p.2 k.1 k.2) = 0 at zero
    rw [zero,zero_mul]
  · simp_rw [← flip_eq (t j) _ _ z.1 z.2,trace_split,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun k _ => vanish ⟨⟨j,s⟩,k⟩


theorem simple {n s : ℕ} (hp : 4*(n+1)*m ≤ 2^w) (hm : 0 < m)
    (hq : 4*s ≤ 5*2^w*m) : Room w m 1 42 n s := by
  constructor
  · rw [mul_assoc,add_mul,one_mul] at hp
    rw [one_mul]
    omega
  · have cap := Nat.mul_le_mul_right (m+1) hp
    have anti : 2^w ≤ 2^w*m := Nat.le_mul_of_pos_right _ hm
    nlinarith

theorem wide (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (S T : Finset (Fin r)) (all : ∀ j, j ∈ S ∨ j ∈ T)
    (hw : 0 < w) (hm : 0 < m) (d : Fin m → Label w) (hd : Function.Injective d)
    (ra : ∀ k, rank (atLetter (left t T) (d k)) ≤ n)
    (rb : ∀ c, rank (atLetter (right t T) c) ≤ n)
    (hp : 4*(n+1)*m ≤ 2^w)
    (hq : 4*rank (whole (ordinary t S)) ≤ 5*2^w*m) :
    Separates 45 t := by
  have hn : m ≤ 2^w := (Nat.le_mul_of_pos_left _ (by positivity)).trans hp
  exact by_rank t ht S T all hw hm hn one_pos (by decide) d hd ra rb le_rfl (simple hp hm hq)

end PrimeOrb.Fibres
end
#print axioms PrimeOrb.Fibres.projected
#print axioms PrimeOrb.Fibres.by_rank
#print axioms PrimeOrb.Fibres.wide
