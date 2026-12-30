import PrimeOrbEnergy29

/-!
# Recording all chord widths along an uncrossing

Every step acts on the entire edge cost functional at once. A signed
test is written as the difference of two natural costs. The child proof
uses the same new web for the bound, the evaluation and the transfer.
It adapts PrimeOrbPatchChild29 and OpenAI math, Tensor/Diagonal/PatchUncross,
Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
namespace PrimeOrb

abbrev Quote (N : ℕ) := (Edge N → ℕ) → ℕ

variable {N k : ℕ}

inductive Flow (k : ℕ) : Quote N → Quote N → Prop where
  | refl (A) : Flow k A A
  | step {A B C} (prev : Flow k A B) (q : Quad N) (u v : ℕ) (budget : u+v ≤ k)
      (eq : ∀ f, C f + k*q.cross f = B f + (u*q.horiz f + v*q.vert f)) : Flow k A C

namespace Flow

variable {A B C : Quote N}

theorem trans (ab : Flow k A B) (bc : Flow k B C) : Flow k A C := by
  induction bc with
  | refl => exact ab
  | step _ q u v h e ih => exact step ih q u v h e

/-- A signed cost f−g may charge the sides negatively. The crossing must
still have nonnegative cost, since slack may delete both diagonals. -/
theorem signed (ab : Flow k A B) {f g : Edge N → ℕ}
    (ok : ∀ q : Quad N, q.cross g ≤ q.cross f ∧
      q.horiz f + q.cross g ≤ q.horiz g + q.cross f ∧
      q.vert f + q.cross g ≤ q.vert g + q.cross f) :
    B f + A g ≤ A f + B g := by
  induction ab with
  | refl => exact le_rfl
  | step _ q u v h e ih =>
    obtain ⟨hc,hu,hv⟩ := ok q
    have hx := Nat.mul_le_mul_left (k-(u+v)) hc
    have hy := Nat.mul_le_mul_left u hu
    have hz := Nat.mul_le_mul_left v hv
    simp only [Nat.sub_mul, add_mul, mul_add] at hx hy hz
    have hf := Nat.mul_le_mul_right (q.cross f) h
    have hg := Nat.mul_le_mul_right (q.cross g) h
    rw [add_mul] at hf hg
    have := e f
    have := e g
    omega

theorem mono (ab : Flow k A B) {f : Edge N → ℕ}
    (ok : ∀ q : Quad N, q.horiz f ≤ q.cross f ∧ q.vert f ≤ q.cross f) :
    B f ≤ A f := by
  induction ab with
  | refl => exact le_rfl
  | step _ q u v h e ih =>
    have h' := add_le_add (Nat.mul_le_mul_left u (ok q).1) (Nat.mul_le_mul_left v (ok q).2)
    rw [← add_mul] at h'
    have := h'.trans (Nat.mul_le_mul_right _ h)
    have := e f
    omega

theorem load (ab : Flow k A B) (i : ℕ) : B (inc i) ≤ A (inc i) :=
  ab.mono fun q => ⟨(q.horiz_inc i).le, (q.vert_inc i).le⟩

end Flow
end PrimeOrb

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
open Crossing
variable {N w s k C B : ℕ} {P : Polygon N w s}
namespace Spot
variable (spt : P.Spot k) (t : Term k)

theorem child_flow (budget : t.u+t.v ≤ k) {C B : ℕ} (hk : k ≤ w) (hP : P.Small C) (ht : t.Small B) :
    ∃ Q : Polygon N w s,
      Q.Small (C + 4*B + 4) ∧ Q.energy + 2*k ≤ P.energy ∧
      PrimeOrb.Flow k P.web.cost Q.web.cost ∧
      ∀ x, Q.eval x =
        ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, ?_, fun x => ?_⟩
  · change Fintype.card (P.Ω.el × (spt.aux t).el) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hP.card (spt.aux_by_budget t budget)).trans ?_
    rw [← pow_add, add_mul, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro z
    change |spt.newKernel t z| ≤ _
    rw [newKernel, abs_mul]
    refine (mul_le_mul (hP.weight _) (spt.weight_bound t ht ..)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, add_mul, add_mul, mul_assoc]
    have := Nat.mul_le_mul_left B hk
    exact pow_le_pow_right₀ (by decide) (by omega)
  · intro i
    change W.cost _ ≤ _
    refine le_trans ?_ (hP.load i)
    rw [cost, spt.cost]
    exact (PrimeOrb.PatchGap.load_iff spt.q (fun j => spt.core.cost (inc j))).mpr budget i
  · change W.cost _ + 2*k ≤ P.web.cost _
    rw [cost, spt.cost, add_assoc]
    exact add_le_add le_rfl (PrimeOrb.PatchGap.drop_two spt.q budget)
  · refine PrimeOrb.Flow.step (.refl _) spt.q t.u t.v budget ?_
    intro f
    change W.cost f + _ = _
    rw [cost, spt.cost]
    omega
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl

end Spot
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
end

#print axioms PrimeOrb.Flow.signed
#print axioms PrimeOrb.Flow.load
#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child_flow
