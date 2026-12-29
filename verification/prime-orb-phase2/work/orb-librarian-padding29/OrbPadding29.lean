import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

namespace PrimeOrb.Padding29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
open scoped Classical
noncomputable section

variable {I A J B : Type*} {w u v : ℕ}

def pad (e : I ↪ Label u) (g : B ↪ Label v) (f : Label w → I → B → ℤ) :
    Table w u v := fun x y z =>
  if hi : ∃ i, e i = y then
    if hb : ∃ b, g b = z then f x hi.choose hb.choose else 0
  else 0

theorem pad_on (e : I ↪ Label u) (g : B ↪ Label v) (f : Label w → I → B → ℤ)
    (x : Label w) (i : I) (b : B) : pad e g f x (e i) (g b) = f x i b := by
  have hi : ∃ k, e k = e i := ⟨i,rfl⟩
  have hb : ∃ k, g k = g b := ⟨b,rfl⟩
  rw [pad, dite_eq_left hi, dite_eq_left hb, e.injective hi.choose_spec, g.injective hb.choose_spec]

theorem pad_bound (e : I ↪ Label u) (g : B ↪ Label v) (f : Label w → I → B → ℤ)
    {M : ℤ} (hm : 0 ≤ M) (hf : ∀ x i b, |f x i b| ≤ M) :
    ∀ x y z, |pad e g f x y z| ≤ M := by
  intro x y z
  unfold pad
  split
  · split
    · exact hf _ _ _
    · simpa only [abs_zero] using hm
  · simpa only [abs_zero] using hm

theorem restrict_sum {X Y : Type*} [Fintype X] [Fintype Y] (e : X ↪ Y)
    (f : Y → ℤ) (g : X → ℤ) (hon : ∀ x, f (e x) = g x)
    (hoff : ∀ y, (¬ ∃ x, e x = y) → f y = 0) :
    (∑ y, f y) = ∑ x, g x := by
  calc
    _ = ∑ y ∈ univ.image e, f y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      exact hoff y (fun ⟨x,hx⟩ => hy (mem_image.mpr ⟨x,mem_univ _,hx⟩))
    _ = _ := by
      rw [sum_image e.injective.injOn]
      exact sum_congr rfl (fun x _ => hon x)

def embed (X : Type*) [Fintype X] (h : Fintype.card X ≤ 2^u) : X ↪ Label u where
  toFun x := ⟨(Fintype.equivFin X x).val, (Fintype.equivFin X x).isLt.trans_le h⟩
  inj' := by
    intro x y hxy
    apply (Fintype.equivFin X).injective
    apply Fin.ext
    exact congrArg (fun z : Label u => z.val) hxy

/-- In cyclic order the edges 12, 23, 34, 41 have alphabets I, A, J, B.
The same term works simultaneously for every nonnegative face bound. -/
theorem padding [Fintype I] [Fintype A] [Fintype J] [Fintype B]
    (hw : u + v ≤ w)
    (hi : Fintype.card I ≤ 2^u) (ha : Fintype.card A ≤ 2^v)
    (hj : Fintype.card J ≤ 2^u) (hb : Fintype.card B ≤ 2^v)
    (f₁ : Label w → I → B → ℤ) (f₂ : Label w → I → A → ℤ)
    (f₃ : Label w → J → A → ℤ) (f₄ : Label w → J → B → ℤ) :
    ∃ t : Term w, t.u = u ∧ t.v = v ∧ t.e = 0 ∧
      (∀ M : ℤ, 0 ≤ M →
        (∀ x i b, |f₁ x i b| ≤ M) → (∀ x i a, |f₂ x i a| ≤ M) →
        (∀ x j a, |f₃ x j a| ≤ M) → (∀ x j b, |f₄ x j b| ≤ M) →
        (∀ x i b, |t.t₁ x i b| ≤ M) ∧ (∀ x i a, |t.t₂ x i a| ≤ M) ∧
        (∀ x j a, |t.t₃ x j a| ≤ M) ∧ (∀ x j b, |t.t₄ x j b| ≤ M)) ∧
      ∀ x y z r, t.contract x y z r =
        ∑ i, ∑ j, ∑ a, ∑ b, f₁ x i b * f₂ y i a * f₃ z j a * f₄ r j b := by
  let ei := embed I hi
  let ea := embed A ha
  let ej := embed J hj
  let eb := embed B hb
  refine ⟨⟨u,v,hw,pad ei eb f₁,pad ei ea f₂,pad ej ea f₃,pad ej eb f₄,0⟩,
    rfl,rfl,rfl,?_,?_⟩
  · intro M hm h₁ h₂ h₃ h₄
    exact ⟨pad_bound ei eb f₁ hm h₁, pad_bound ei ea f₂ hm h₂,
      pad_bound ej ea f₃ hm h₃, pad_bound ej eb f₄ hm h₄⟩
  intro x y z r
  simp only [Term.contract]
  refine restrict_sum ei _ _ (fun i => ?_) (fun k hk => by simp [pad,hk])
  refine restrict_sum ej _ _ (fun j => ?_) (fun k hk => by simp [pad,hk])
  refine restrict_sum ea _ _ (fun a => ?_) (fun k hk => by simp [pad,hk])
  refine restrict_sum eb _ _ (fun b => ?_) (fun k hk => by simp [pad,hk])
  simp only [pad_on]

#print axioms pad_on
#print axioms pad_bound
#print axioms restrict_sum
#print axioms padding
end
end PrimeOrb.Padding29
