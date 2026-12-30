import PrimeOrbWidthBudget29
import PrimeOrbPatchTransfer29

/-!
# Applying the exact energy bound to a polygon child

We strengthen the child construction from PrimeOrbWidthBudget29, adapted
from OpenAI math, Tensor/Diagonal/PatchUncross, Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1. Incidence is checked against
the actual core. The new bound uses the gaps of the four sites.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
open Crossing
variable {N w s k C B : ℕ} {P : Polygon N w s}
namespace Spot
variable (spt : P.Spot k) (t : Term k)

theorem child_double (budget : t.u+t.v ≤ k) {C B : ℕ} (hk : k ≤ w) (hP : P.Small C) (ht : t.Small B) :
    ∃ Q : Polygon N w s,
      Q.Small (C + 4*B + 4) ∧ Q.energy + 2*k ≤ P.energy ∧
      ∀ x, Q.eval x =
        ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, fun x => ?_⟩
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
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl

/-- A signed raw column passing the single placement check supplies
a child with unchanged site ceiling and a drop of at least 2*k.
The packed term has exponent zero. -/
theorem raw_child (x : PrimeOrb.RawWitness.Raw k)
    (pass : PrimeOrb.PatchTransfer.at_one_placement x)
    (ht : PrimeOrb.RawWitness.Binary x) (hk : k ≤ w) (hP : P.Small C) :
    ∃ Q : Polygon N w s, Q.Small (C + 4) ∧ Q.energy + 2*k ≤ P.energy ∧
      ∀ z, Q.eval z = ∑ y : P.Ω.el, spt.kernel (z,y) *
        spt.resolved (PrimeOrb.PatchTransfer.pack x
          ((PrimeOrb.PatchTransfer.single_iff x).mp pass)) (z,y) := by
  have budget := (PrimeOrb.PatchTransfer.single_iff x).mp pass
  let t := PrimeOrb.PatchTransfer.pack x budget
  have small : t.Small 0 := by
    simp only [Term.Small, t, PrimeOrb.PatchTransfer.pack, Nat.zero_mul, Nat.cast_zero,
      abs_zero, le_refl, true_and, pow_zero]
    exact ht
  simpa only [Nat.mul_zero, Nat.add_zero] using spt.child_double t budget hk hP small

end Spot
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
end

#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child_double
#print axioms OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.raw_child
