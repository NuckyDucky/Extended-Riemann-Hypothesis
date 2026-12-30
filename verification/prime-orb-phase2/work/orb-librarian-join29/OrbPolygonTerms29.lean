import OrbFaces29
import OrbSixTurn29

/-! A single family of integer terms evaluates a four-site polygon at all
local terminal inputs. Loops are tested inside the weight. -/
noncomputable section
namespace PrimeOrb.PolygonTerms29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Web29
open scoped Classical
variable {w C k : ℕ} (P : Polygon 4 w 4) (enc : Fin 4 → Label w → Msg w)

abbrev smallWidth := min (P.web.d e02) (P.web.d e13)

/-- Only nonloop loads need to fit the desired width. -/
theorem of_sides (hp : P.Small C)
    (a : P.web.d e01 + P.web.d e03 + P.web.d e02 ≤ w)
    (b : P.web.d e12 + P.web.d e23 + P.web.d e02 ≤ w)
    (c : P.web.d e01 + P.web.d e12 + P.web.d e13 ≤ w)
    (d : P.web.d e23 + P.web.d e03 + P.web.d e13 ≤ w)
    (hk : smallWidth P < k) :
    ∃ h : ℕ, h ≤ 1 ∧ smallWidth P + h ≤ k ∧
      Fintype.card (Label (smallWidth P) × Label h) ≤ 2^k ∧
      ∃ T : Label (smallWidth P) × Label h → Term w,
        (∀ o, Six29.Height (T o) (2^(2*C*w))) ∧
        ∀ x : Fin 4 → Label w, P.eval (fun i => enc i (x i)) =
          ∑ o, (T o).contract (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨F,hf,eval⟩ := Faces29.faces P enc hp
  obtain ⟨h,hh,hw,hc,T,ht,he⟩ := Six29.six_min F a b c d hk
    (pow_nonneg (by decide : (0 : ℤ) ≤ 2) (2*C*w)) hf
  exact ⟨h,hh,hw,hc,T,ht,fun x => (eval x).trans (he (x 0) (x 1) (x 2) (x 3))⟩

/-- The cap here is w. The generic Small cap alone is 32*w. -/
theorem contract (hp : P.Small C) (load : ∀ i, P.web.cost (inc i) ≤ w)
    (nc : Noncrossing (P.web.Fat k)) :
    ∃ n ≤ 2^k, ∃ T : Fin n → Term w,
      (∀ j, Six29.Height (T j) (2^(2*C*w))) ∧
      ∀ x : Fin 4 → Label w, P.eval (fun i => enc i (x i)) =
        ∑ j, (T j).contract (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨a,b,c,d,hk⟩ := Trace29.routing_inputs P load nc
  obtain ⟨h,_,_,hc,T,ht,he⟩ := of_sides P enc hp a b c d hk
  let e := (Fintype.equivFin (Label (smallWidth P) × Label h)).symm
  refine ⟨_,hc,fun j => T (e j),fun j => ht _,?_⟩
  intro x
  exact (he x).trans (e.sum_comp (fun o => (T o).contract (x 0) (x 1) (x 2) (x 3))).symm

#print axioms of_sides
#print axioms contract

end PrimeOrb.PolygonTerms29
end
