import OrbSix29
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Coordinate form of the signed identity in PrimeOrb.Triangle.Unit.
Each selected entry is an old entry or its negative. -/
noncomputable section
namespace PrimeOrb.Bit29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Six29 Finset
open scoped Classical
set_option maxHeartbeats 2000000

def skew (B : Fin 2 → ℤ) (s : Fin 2) : ℤ :=
  if s = 0 then B 1 else -B 0

theorem bound {B : Fin 2 → ℤ} {M : ℤ} (hb : ∀ s, |B s| ≤ M) (s : Fin 2) :
    |skew B s| ≤ M := by
  unfold skew
  split
  · exact hb _
  · rw [abs_neg]
    exact hb _

theorem bit (A B C D : Fin 2 → ℤ) :
    (∑ r, ∑ s, A r * B s * C r * D s) =
      (∑ r, ∑ s, A r * skew B r * C s * skew D s) +
      (∑ s, ∑ r, A r * B s * C s * D r) := by
  simp [Fin.sum_univ_two,skew]
  ring

variable {I K J L : Type} [Fintype I] [Fintype K] [Fintype J] [Fintype L]
    {w u v : ℕ} {M : ℤ}

private theorem bit_card {X : Type} [Fintype X] {a : ℕ} (h : Fintype.card X ≤ 2^a) :
    Fintype.card (X × Fin 2) ≤ 2^(a+1) := by
  rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
  exact Nat.mul_le_mul_right 2 h

theorem merge (hw : u+v+1 ≤ w)
    (hi : Fintype.card I ≤ 2^u) (hj : Fintype.card J ≤ 2^v)
    (hk : Fintype.card K ≤ 2^u) (hl : Fintype.card L ≤ 2^v)
    (A : Label w → I → L → Fin 2 → ℤ) (B : Label w → I → J → Fin 2 → ℤ)
    (C : Label w → K → J → Fin 2 → ℤ) (D : Label w → K → L → Fin 2 → ℤ)
    (hm : 0 ≤ M)
    (ha : ∀ a i l r, |A a i l r| ≤ M) (hb : ∀ b i j s, |B b i j s| ≤ M)
    (hc : ∀ c m j r, |C c m j r| ≤ M) (hd : ∀ g m l s, |D g m l s| ≤ M) :
    ∃ T : Fin 2 → Term w, (∀ i, Height (T i) M) ∧
      ∀ a b c g, (∑ i, ∑ m, ∑ j, ∑ l, ∑ r, ∑ s,
        A a i l r * B b i j s * C c m j r * D g m l s) =
          ∑ k, (T k).contract a b c g := by
  obtain ⟨X,_,_,ex,bx,sx⟩ := Padding29.padding (w := w)
    (show u+1+v ≤ w by omega) (bit_card hi) hj (bit_card hk) hl
    (fun a i l => A a i.1 l i.2) (fun b i j => skew (B b i.1 j) i.2)
    (fun c m j => C c m.1 j m.2) (fun g m l => skew (D g m.1 l) m.2)
  obtain ⟨Y,_,_,ey,byd,sy⟩ := Padding29.padding (w := w)
    (show u+(v+1) ≤ w by omega) hi (bit_card hj) hk (bit_card hl)
    (fun a i l => A a i l.1 l.2) (fun b i j => B b i j.1 j.2)
    (fun c m j => C c m j.1 j.2) (fun g m l => D g m l.1 l.2)
  have bhX : Height X M := ⟨ex,bx M hm
    (fun _ _ _ => ha _ _ _ _) (fun b i j => bound (hb b i.1 j) i.2)
    (fun _ _ _ => hc _ _ _ _) (fun g m l => bound (hd g m.1 l) m.2)⟩
  have bhY : Height Y M := ⟨ey,byd M hm
    (fun _ _ _ => ha _ _ _ _) (fun _ _ _ => hb _ _ _ _)
    (fun _ _ _ => hc _ _ _ _) (fun _ _ _ => hd _ _ _ _)⟩
  refine ⟨fun k => if k = 0 then X else Y,?_,?_⟩
  · intro k
    change Height (if k = 0 then X else Y) M
    split
    · exact bhX
    · exact bhY
  intro a b c g
  conv_rhs => rw [Fin.sum_univ_two]
  change _ = X.contract a b c g + Y.contract a b c g
  rw [sx, sy]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  simpa only [Fin.sum_univ_two] using bit (A a i l) (B b i j) (C c m j) (D g m l)

#print axioms bound
#print axioms bit
#print axioms merge
end PrimeOrb.Bit29
end
