import CylinderCore

/-!
# Normalize the rectangle to its whole width

Unused indices give zero rows on each local face. Enlarge the first
hidden alphabet and keep the cyclic order unchanged.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {u v w : ℕ}

theorem sum_injection {I K : Type} [Fintype I] [Fintype K] (e : I → K)
    (inj : Function.Injective e) (f : I → ℤ) (g : K → ℤ)
    (inside : ∀ i, g (e i) = f i) (outside : ∀ k, (∀ i, e i ≠ k) → g k = 0) :
    ∑ k, g k = ∑ i, f i := by
  rw [← sum_extend_zero_of_injective f inj (fun i => mem_univ (e i))]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : ∃ i, e i = k
  · obtain ⟨i,rfl⟩ := h
    rw [inj.extend_apply, inside]
  · push Not at h
    rw [outside k h,Function.extend_apply' _ _ _ (not_exists.mpr h)]
    rfl

def widen {s : ℕ} (e : Label u → Label s) (T : Table w u v) : Table w s v :=
  fun a j b => Function.extend e (fun i => T a i b) 0 j

theorem widen_in {s : ℕ} {e : Label u → Label s} (inj : Function.Injective e)
    (T : Table w u v) (a i b) : widen e T a (e i) b = T a i b :=
  inj.extend_apply _ _ _

theorem widen_out {s : ℕ} {e : Label u → Label s} (T : Table w u v) (a j b)
    (h : ∀ i, e i ≠ j) : widen e T a j b = 0 := Function.extend_apply' _ _ _ (not_exists.mpr h)

def inclusion (t : Term w) : Label t.u → Label (w-t.v) :=
  Fin.castLE (Nat.pow_le_pow_right (by decide) (by have := t.width; omega))

theorem include_inj (t : Term w) : Function.Injective (inclusion t) := by
  intro a b e
  exact Fin.ext (congrArg (fun i => i.val) e)

def pad (t : Term w) : Term w :=
  ⟨w-t.v,t.v,by have := t.width; omega,
    widen (inclusion t) t.t₁, widen (inclusion t) t.t₂,
    widen (inclusion t) t.t₃, widen (inclusion t) t.t₄,0⟩

theorem pad_read (t : Term w) (x : Quad w) : read (pad t) x = read t x := by
  simp only [read,Term.contract,pad]
  refine sum_injection (inclusion t) (include_inj t) _ _ (fun i => ?_) (fun i hi => ?_)
  · refine sum_injection (inclusion t) (include_inj t) _ _ (fun j => ?_) (fun j hj => ?_)
    · simp only [widen_in (include_inj t)]
      rfl
    · simp [widen_out _ _ _ _ hj]
  · simp [widen_out _ _ _ _ hi]

theorem pad_binary {t : Term w} (h : Binary t) : Binary (pad t) := by
  have keep (T : Table w t.u t.v) (ok : ∀ a i x, |T a i x| ≤ 1)
      (a i x) : |widen (inclusion t) T a i x| ≤ 1 := by
    by_cases e : ∃ j, inclusion t j = i
    · obtain ⟨j,rfl⟩ := e
      rw [widen_in (include_inj t)]
      exact ok _ _ _
    · push Not at e
      rw [widen_out _ _ _ _ e]
      norm_num
  exact ⟨keep _ h.1,keep _ h.2.1,keep _ h.2.2.1,keep _ h.2.2.2⟩

theorem pad_width (t : Term w) : (pad t).u + (pad t).v = w := by
  have := t.width
  simp only [pad]
  omega

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.pad_read
#print axioms FieldTarget.CylinderTest.pad_binary
#print axioms FieldTarget.CylinderTest.pad_width
