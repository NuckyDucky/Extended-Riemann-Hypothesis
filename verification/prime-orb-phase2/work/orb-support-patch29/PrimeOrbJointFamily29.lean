import PrimeOrbJoint29

/-!
# Arbitrary families of placements

If a single pair of widths has to survive a family, two selected
members suffice to enforce width whenever the whole family does.
If one can choose a different pair per placement, the same two
axis pairs suffice to evade any family without a single detector.
-/

namespace PrimeOrb.PatchGap.Joint
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Minimum

variable {k : ℕ} {ι : Type*} {N : ι → ℕ}

private theorem descend {u v a b H V : ℕ}
    (h : a+b ≤ u+v) (ha : a ≤ u) (hV : V ≤ H) :
    a*H+b*V ≤ u*H+v*V := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hV
  linarith only [Nat.mul_le_mul_right V h, Nat.mul_le_mul_right z ha]

/-- Cardinality and the cyclic sizes can be arbitrary. The required drop
may also vary. Both selected placements can be the same. -/
theorem two_of_family (p : ∀ i, Quad (N i)) (j : ι → ℕ)
    (h : ∀ u v, (∀ i, Pass (p i) k (j i) u v) → u+v ≤ k) :
    ∃ a b, ∀ u v, Pass (p a) k (j a) u v → Pass (p b) k (j b) u v → u+v ≤ k := by
  classical
  let L : ℕ → Prop := fun t => ∃ i, (p i).vert potential ≤ (p i).horiz potential ∧
    ¬ Pass (p i) k (j i) t (k+1-t)
  have first {t : ℕ} (ht : t ≤ k+1) (g : L t) :
      ∃ i, ∀ u v, k < u+v → t ≤ u → ¬ Pass (p i) k (j i) u v := by
    obtain ⟨i,hs,bad⟩ := g
    refine ⟨i,?_⟩
    intro u v big hu good
    apply bad
    apply le_trans _ good
    exact Nat.add_le_add_right (descend (by omega) hu hs) _
  have last {t : ℕ} (ht : t ≤ k+1) (g : ¬ L t) :
      ∃ i, ∀ u v, k < u+v → k+1-t ≤ v → ¬ Pass (p i) k (j i) u v := by
    have fail : ¬ ∀ i, Pass (p i) k (j i) t (k+1-t) := by
      intro ok
      have := h _ _ ok
      omega
    obtain ⟨i,bad⟩ := not_forall.mp fail
    have hs : (p i).horiz potential ≤ (p i).vert potential :=
      le_of_not_ge (fun a => g ⟨i,a,bad⟩)
    refine ⟨i,?_⟩
    intro u v big hv good
    apply bad
    apply le_trans _ good
    apply Nat.add_le_add_right
    rw [add_comm,add_comm (u*_)]
    exact descend (by omega) hv hs
  by_cases endL : L (k+1)
  · have existsL : ∃ t, L t := ⟨_,endL⟩
    let t := Nat.find existsL
    have ht : t ≤ k+1 := Nat.find_min' existsL endL
    obtain ⟨a,ha⟩ := first ht (Nat.find_spec existsL)
    by_cases z : t=0
    · refine ⟨a,a,?_⟩
      intro u v g _
      exact le_of_not_gt (fun big => ha u v big (by omega) g)
    have prev : ¬ L (t-1) := Nat.find_min existsL (show t-1 < t by omega)
    obtain ⟨b,hb⟩ := last (by omega) prev
    refine ⟨a,b,?_⟩
    intro u v g f
    by_contra! big
    by_cases hu : t ≤ u
    · exact ha u v big hu g
    · exact hb u v big (by omega) f
  · obtain ⟨b,hb⟩ := last le_rfl endL
    refine ⟨b,b,?_⟩
    intro u v g _
    exact le_of_not_gt (fun big => hb u v big (by omega) g)

/-- A menu of two illegal pairs suffices whenever an adaptive choice works. -/
theorem adaptive_axes (p : ∀ i, Quad (N i)) (j : ι → ℕ) :
    (∀ i, ∃ u v, k < u+v ∧ Pass (p i) k (j i) u v) ↔
    ∀ i, Pass (p i) k (j i) (k+1) 0 ∨ Pass (p i) k (j i) 0 (k+1) := by
  constructor
  · intro h i
    obtain ⟨u,v,big,good⟩ := h i
    have nd : ¬ Detects (p i) k (j i) := fun e => Nat.not_le_of_gt big (e u v good)
    rw [cheaper,not_lt] at nd
    unfold Pass
    simp only [zero_mul,add_zero,zero_add]
    rcases le_total ((p i).horiz potential) ((p i).vert potential) with h₁|h₁
    · left
      rwa [min_eq_left h₁] at nd
    · right
      rwa [min_eq_right h₁] at nd
  · intro h i
    rcases h i with a|a
    · exact ⟨k+1,0,by omega,a⟩
    · exact ⟨0,k+1,by omega,a⟩

end PrimeOrb.PatchGap.Joint

#print axioms PrimeOrb.PatchGap.Joint.two_of_family
#print axioms PrimeOrb.PatchGap.Joint.adaptive_axes
