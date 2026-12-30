import OrbFourTerms29

namespace PrimeOrb.Consumer29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing

variable {w k H : ℕ} (P : Polygon 4 w 4) (a b c d : Label w → Msg w)
    (hp : P.Small H)
include hp

theorem faces :
    ∃ F : Faces29.Tables P, F.Bounded (2^(2*H*w)) ∧
      ∀ x y z l, P.eval ![a x, b y, c z, d l] = ∑ i, ∑ j, F.slice i j x y z l :=
  PolygonTerms29.four_faces P a b c d hp

theorem consume (load : ∀ i, P.web.cost (inc i) ≤ w)
    (nc : Noncrossing (P.web.Fat k)) :
    ∃ (I : Type) (_ : Fintype I) (t : I → Term w),
      Fintype.card I ≤ 2^k ∧ (∀ i, (t i).Small (2*H)) ∧ (∀ i, (t i).e = 0) ∧
        ∀ x y z l, P.eval ![a x, b y, c z, d l] = ∑ i, (t i).contract x y z l :=
  PolygonTerms29.four_terms P a b c d hp load nc

#print axioms faces
#print axioms consume
end PrimeOrb.Consumer29
