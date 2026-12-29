import OrbTwoRoutes29
import OrbPadding29
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Choose

namespace PrimeOrb.Six29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
open scoped Classical
noncomputable section

variable {w x y z t d e p q h u v k : ℕ} {M : ℤ}

/-- The perimeter is x,y,z,t in cyclic order. Diagonals d and e join
sites 02 and 13 respectively. -/
structure Faces (w x y z t d e : ℕ) where
  f₀ : Label w → Label x → Label t → Label d → ℤ
  f₁ : Label w → Label x → Label y → Label e → ℤ
  f₂ : Label w → Label z → Label y → Label d → ℤ
  f₃ : Label w → Label z → Label t → Label e → ℤ

variable (F : Faces w x y z t d e)

def Faces.Bounded (M : ℤ) : Prop :=
  (∀ a i l r, |F.f₀ a i l r| ≤ M) ∧ (∀ a i j s, |F.f₁ a i j s| ≤ M) ∧
  (∀ a m j r, |F.f₂ a m j r| ≤ M) ∧ (∀ a m l s, |F.f₃ a m l s| ≤ M)

def Faces.slice (r : Label d) (s : Label e) (a b c g : Label w) : ℤ :=
  ∑ i, ∑ m, ∑ j, ∑ l,
    F.f₀ a i l r * F.f₁ b i j s * F.f₂ c m j r * F.f₃ g m l s

def Height (T : Term w) (M : ℤ) : Prop :=
  T.e = 0 ∧ (∀ a i l, |T.t₁ a i l| ≤ M) ∧ (∀ a i j, |T.t₂ a i j| ≤ M) ∧
  (∀ a m j, |T.t₃ a m j| ≤ M) ∧ (∀ a m l, |T.t₄ a m l| ≤ M)

theorem capacity (hx : x+p ≤ u) : Fintype.card (Label x × Label p) ≤ 2^u := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hx

theorem reorder {X P Z Q : Type*} [Fintype X] [Fintype P] [Fintype Z] [Fintype Q]
    (f : X × P → Z × Q → ℤ) :
    (∑ i, ∑ m, f i m) = ∑ r : P, ∑ s : Q, ∑ i : X, ∑ m : Z, f (i,r) (m,s) := by
  rw [Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro r _
  symm
  rw [sum_comm]
  symm
  apply sum_congr rfl
  intro i _
  exact Fintype.sum_prod_type_right (f (i,r))

/-- A single outer label fixes the 13 diagonal and the residual 02 bits.
The same contraction identity works for any residual width and any packing. -/
theorem outer (hw : u+v ≤ w) (hx : x+p ≤ u) (hy : y+p ≤ v)
    (hz : z+q ≤ u) (ht : t+q ≤ v)
    (pack : (Label p × Label q) × Label h → Label d)
    (hm : 0 ≤ M) (hf : F.Bounded M) (o : Label e × Label h) :
    ∃ T : Term w, T.u = u ∧ T.v = v ∧ Height T M ∧
      ∀ a b c g, T.contract a b c g =
        ∑ r : Label p, ∑ s : Label q, F.slice (pack ((r,s),o.2)) o.1 a b c g := by
  let A := fun (a : Label w) (i : Label x × Label p) (l : Label t × Label q) =>
    F.f₀ a i.1 l.1 (pack ((i.2,l.2),o.2))
  let B := fun (b : Label w) (i : Label x × Label p) (j : Label y × Label p) =>
    if j.2 = i.2 then F.f₁ b i.1 j.1 o.1 else 0
  let C := fun (c : Label w) (m : Label z × Label q) (j : Label y × Label p) =>
    F.f₂ c m.1 j.1 (pack ((j.2,m.2),o.2))
  let D := fun (g : Label w) (m : Label z × Label q) (l : Label t × Label q) =>
    if l.2 = m.2 then F.f₃ g m.1 l.1 o.1 else 0
  obtain ⟨T,hu,hv,he,hbound,heq⟩ := Padding29.padding hw
    (capacity hx) (capacity hy) (capacity hz) (capacity ht) A B C D
  refine ⟨T,hu,hv,⟨he,hbound M hm (fun _ _ _ => hf.1 _ _ _ _) ?_
    (fun _ _ _ => hf.2.2.1 _ _ _ _) ?_⟩,?_⟩
  · intro b i j
    unfold B
    split
    · exact hf.2.1 _ _ _ _
    · simpa only [abs_zero] using hm
  · intro g m l
    unfold D
    split
    · exact hf.2.2.2 _ _ _ _
    · simpa only [abs_zero] using hm
  intro a b c g
  rw [heq, reorder]
  unfold Faces.slice
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ =>
    sum_congr rfl (fun i _ => sum_congr rfl (fun m _ => ?_))))
  rw [Fintype.sum_prod_type_right, sum_eq_single r]
  · apply sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type_right, sum_eq_single s]
    · simp [A,B,C,D]
    · intro s' _ hs
      simp [D,hs]
    · simp
  · intro r' _ hr
    simp [B,hr]
  · simp

/-- Unrotated six-edge sum. One family of terms works for all site values. -/
theorem six (h₀ : x+t+d ≤ w) (h₂ : y+z+d ≤ w)
    (h₁ : x+y ≤ w) (h₃ : z+t ≤ w) (he : e < k)
    (hm : 0 ≤ M) (hf : F.Bounded M) :
    ∃ h : ℕ, h ≤ 1 ∧ e+h ≤ k ∧ Fintype.card (Label e × Label h) ≤ 2^k ∧
      ∃ T : Label e × Label h → Term w,
        (∀ o, Height (T o) M) ∧
        ∀ a b c g, (∑ r, ∑ s, F.slice r s a b c g) =
          ∑ o, (T o).contract a b c g := by
  obtain ⟨p,q,h,u,v,_,hh,hk,hx,hz,hy,ht,hw,hcard,pack,hs⟩ :=
    Routing29.pad h₀ h₂ h₁ h₃ he F.slice
  choose T hT using outer F hw.le hx hy hz ht pack hm hf
  refine ⟨h,hh,hk,hcard,T,fun o => (hT o).2.2.1,?_⟩
  intro a b c g
  have heq := congrFun (congrFun (congrFun (congrFun hs a) b) c) g
  simp only [Finset.sum_apply] at heq
  exact heq.trans (sum_congr rfl (fun o _ => ((hT o).2.2.2 a b c g).symm))

#print axioms capacity
#print axioms reorder
#print axioms outer
#print axioms six
end
end PrimeOrb.Six29
