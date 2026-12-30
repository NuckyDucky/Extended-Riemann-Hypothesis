import OrbSix29

namespace PrimeOrb.Six29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
noncomputable section

variable {w x y z t d e k : ℕ} {M : ℤ}

theorem turn_sum {X Z Y L : Type*} [Fintype X] [Fintype Z] [Fintype Y] [Fintype L]
    (f : X → Z → Y → L → ℤ) :
    (∑ i, ∑ m, ∑ j, ∑ l, f i m j l) = ∑ j, ∑ l, ∑ m, ∑ i, f i m j l := by
  calc
    _ = ∑ j, ∑ l, ∑ i, ∑ m, f i m j l := by
      simpa only [Fintype.sum_prod_type] using
        (sum_comm (s := univ) (t := univ)
          (f := fun (a : X × Z) (b : Y × L) => f a.1 a.2 b.1 b.2))
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- Put the last face first and exchange the two wire types. -/
def restore (T : Term w) : Term w :=
  ⟨T.v,T.u,by rw [Nat.add_comm]; exact T.width,
    fun a i l => T.t₄ a l i, fun b i j => T.t₁ b j i,
    fun c m j => T.t₂ c j m, fun g m l => T.t₃ g l m,T.e⟩

theorem restore_height (T : Term w) (ht : Height T M) : Height (restore T) M :=
  ⟨ht.1,fun a i l => ht.2.2.2.2 a l i,fun b i j => ht.2.1 b j i,
    fun c m j => ht.2.2.1 c j m,fun g m l => ht.2.2.2.1 g l m⟩

theorem restore_contract (T : Term w) (a b c g : Label w) :
    (restore T).contract a b c g = T.contract b c g a := by
  refine (turn_sum (fun (i m : Label T.v) (j l : Label T.u) =>
    T.t₄ a l i * T.t₁ b j i * T.t₂ c j m * T.t₃ g l m)).trans ?_
  unfold Term.contract
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))))
  ac_rfl

variable (F : Faces w x y z t d e)

def Faces.turn : Faces w y z t x e d :=
  ⟨fun b j i s => F.f₁ b i j s,fun c j m r => F.f₂ c m j r,
    fun g l m s => F.f₃ g m l s,fun a l i r => F.f₀ a i l r⟩

theorem turn_bound (hf : F.Bounded M) : F.turn.Bounded M :=
  ⟨fun b j i s => hf.2.1 b i j s,fun c j m r => hf.2.2.1 c m j r,
    fun g l m s => hf.2.2.2 g m l s,fun a l i r => hf.1 a i l r⟩

theorem turn_slice (r : Label d) (s : Label e) (a b c g : Label w) :
    F.slice r s a b c g = F.turn.slice s r b c g a := by
  simp only [Faces.slice,Faces.turn]
  rw [turn_sum]
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))))
  ac_rfl

/-- Choose the smaller diagonal for the outer sum. The external site order
is unchanged on both sides of the conclusion. -/
theorem six_min (h₀ : x+t+d ≤ w) (h₂ : y+z+d ≤ w)
    (h₁ : x+y+e ≤ w) (h₃ : z+t+e ≤ w) (small : min d e < k)
    (hm : 0 ≤ M) (hf : F.Bounded M) :
    ∃ h : ℕ, h ≤ 1 ∧ min d e+h ≤ k ∧ Fintype.card (Label (min d e) × Label h) ≤ 2^k ∧
      ∃ T : Label (min d e) × Label h → Term w,
        (∀ o, Height (T o) M) ∧
        ∀ a b c g, (∑ r, ∑ s, F.slice r s a b c g) =
          ∑ o, (T o).contract a b c g := by
  by_cases he : e ≤ d
  · rw [min_eq_right he]
    exact six F h₀ h₂ (by omega) (by omega) (by omega) hm hf
  rw [min_eq_left (by omega : d ≤ e)]
  obtain ⟨h,hh,hk,hcard,T,ht,hs⟩ := six F.turn (k := k)
    (by omega) (by omega) (by omega) (by omega) (by omega) hm (turn_bound F hf)
  refine ⟨h,hh,hk,hcard,fun o => restore (T o),fun o => restore_height _ (ht o),?_⟩
  intro a b c g
  rw [sum_comm]
  simp only [turn_slice F,restore_contract]
  exact hs b c g a

#print axioms turn_sum
#print axioms restore_height
#print axioms restore_contract
#print axioms turn_bound
#print axioms turn_slice
#print axioms six_min
end
end PrimeOrb.Six29
