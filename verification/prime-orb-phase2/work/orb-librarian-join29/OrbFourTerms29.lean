import OrbPolygonTerms29
import Mathlib.Data.Fin.VecNotation

/-! Terminal maps are fixed before any inputs are supplied. The four-face
formula below has no load or noncrossing premise. -/
namespace PrimeOrb.PolygonTerms29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing

variable {w H k : ℕ} (P : Polygon 4 w 4)
    (a b c d : Label w → Msg w)

private theorem terminal_four (x y z l : Label w) :
    (fun i : Fin 4 => (![a,b,c,d] i) (![x,y,z,l] i)) = ![a x,b y,c z,d l] := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

theorem four_faces (hp : P.Small H) :
    ∃ F : Faces29.Tables P, F.Bounded (2^(2*H*w)) ∧
      ∀ x y z l, P.eval ![a x,b y,c z,d l] = ∑ r, ∑ s, F.slice r s x y z l := by
  obtain ⟨F,hf,he⟩ := Faces29.faces P ![a,b,c,d] hp
  refine ⟨F,hf,?_⟩
  intro x y z l
  rw [← terminal_four a b c d x y z l]
  exact he ![x,y,z,l]

theorem term_small {T : Term w} (h : Six29.Height T (2^(2*H*w))) :
    T.Small (2*H) := by
  refine ⟨?_,h.2⟩
  rw [h.1,abs_zero]
  exact Int.ofNat_nonneg _

theorem four_terms (hp : P.Small H) (load : ∀ i, P.web.cost (inc i) ≤ w)
    (nc : Noncrossing (P.web.Fat k)) :
    ∃ (I : Type) (_ : Fintype I) (t : I → Term w),
      Fintype.card I ≤ 2^k ∧ (∀ i, (t i).Small (2*H)) ∧ (∀ i, (t i).e = 0) ∧
      ∀ x y z l, P.eval ![a x,b y,c z,d l] = ∑ i, (t i).contract x y z l := by
  obtain ⟨n,hn,t,ht,he⟩ := contract P ![a,b,c,d] hp load nc
  refine ⟨Fin n, inferInstance, t, by simpa only [Fintype.card_fin] using hn,
    fun i => term_small (ht i),fun i => (ht i).1,?_⟩
  intro x y z l
  rw [← terminal_four a b c d x y z l]
  exact he ![x,y,z,l]

#print axioms four_faces
#print axioms term_small
#print axioms four_terms
end PrimeOrb.PolygonTerms29
