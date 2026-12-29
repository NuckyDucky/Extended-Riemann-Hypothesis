import OrbRouting29
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

namespace PrimeOrb.Routing29

variable {x y z t d e w k : ℕ} {M : Type*} [AddCommMonoid M]

abbrev Labels (a : ℕ) := Fin (2^a)

/-- Isolate all e bits and h of the d bits. The two routed labels have
widths p and q. Each pair of opposite edges is padded to a common width. -/
def Padded (x y z t w k : ℕ) (f : Labels d → Labels e → M) : Prop :=
  ∃ p q h u v : ℕ, p+q+h = d ∧ h ≤ 1 ∧ e+h ≤ k ∧
    x+p ≤ u ∧ z+q ≤ u ∧ y+p ≤ v ∧ t+q ≤ v ∧ u+v = w ∧
    Fintype.card (Labels e × Labels h) ≤ 2^k ∧
    ∃ pack : (Labels p × Labels q) × Labels h ≃ Labels d,
      (∑ a, ∑ b, f a b) =
        ∑ c : Labels e × Labels h, ∑ i : Labels p, ∑ j : Labels q,
          f (pack ((i,j),c.2)) c.1

theorem pad (h₁ : x+t+d ≤ w) (h₃ : y+z+d ≤ w)
    (h₂ : x+y ≤ w) (h₄ : z+t ≤ w) (he : e < k)
    (f : Labels d → Labels e → M) : Padded x y z t w k f := by
  obtain ⟨p,q,h,hd,hh,hw⟩ := route h₁ h₃ h₂ h₄
  let u := max (x+p) (z+q)
  have cap : e+h ≤ k := by omega
  refine ⟨p,q,h,u,w-u,hd,hh,cap,le_max_left _ _,le_max_right _ _,?_,?_,?_,?_,?_⟩
  · unfold u; omega
  · unfold u; omega
  · unfold u; omega
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) cap
  let pack : (Labels p × Labels q) × Labels h ≃ Labels d :=
    Fintype.equivOfCardEq (by
      simp only [Labels,Fintype.card_prod,Fintype.card_fin,← pow_add,hd])
  refine ⟨pack,?_⟩
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [← pack.sum_comp (fun a => f a b),Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro c _
  exact Fintype.sum_prod_type (fun ij => f (pack (ij,c)) b)

/-- Rotate if the first diagonal is smaller. The swapped function only
exchanges the two finite sums, so the same total is represented. -/
theorem two_diagonals (h₁ : x+t+d ≤ w) (h₃ : y+z+d ≤ w)
    (h₂ : x+y+e ≤ w) (h₄ : z+t+e ≤ w) (small : min d e < k)
    (f : Labels d → Labels e → M) :
    Padded x y z t w k f ∨ Padded y z t x w k (fun b a => f a b) := by
  by_cases he : e ≤ d
  · exact Or.inl (pad h₁ h₃ (by omega) (by omega) (by omega) f)
  · exact Or.inr (pad (x := y) (y := z) (z := t) (t := x) (d := e) (e := d)
      (w := w) (k := k) (by omega) h₄ (by omega) (by omega) (by omega) (fun b a => f a b))

#print axioms pad
#print axioms two_diagonals

end PrimeOrb.Routing29
