import OrbFourTerms29
import OrbParity29

/-! Route a fixed four-site polygon directly from the six widths.
The two pairs are listed in the order of the square cost profile.
The hypotheses say nothing about loop widths or how the profile arose. -/
namespace PrimeOrb.Profile29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Web29

variable {w H u v r : ℕ} (P : Polygon 4 w 4) (a b c d : Label w → Msg w)

def Shape (u v r : ℕ) : Prop :=
  P.web.d e01 = u ∧ P.web.d e23 = u ∧ P.web.d e12 = v ∧
  P.web.d e03 = v ∧ P.web.d e02 = r ∧ P.web.d e13 = r

theorem faces (hp : P.Small H) (sh : Shape P u v r) :
    ∃ F : Six29.Faces w u v u v r r, F.Bounded (2^(2*H*w)) ∧
      ∀ x y z l, P.eval ![a x,b y,c z,d l] = ∑ i, ∑ j, F.slice i j x y z l := by
  obtain ⟨h01,h23,h12,h03,h02,h13⟩ := sh
  have f := PolygonTerms29.four_faces P a b c d hp
  unfold Faces29.Tables at f
  rw [h01,h23,h12,h03,h02,h13] at f
  exact f

def ListAt (H n : ℕ) : Prop :=
  ∃ t : Fin n → Term w, (∀ i, (t i).Small (2*H)) ∧ (∀ i, (t i).e = 0) ∧
    ∀ x y z l, P.eval ![a x,b y,c z,d l] = ∑ i, (t i).contract x y z l

theorem route {h : ℕ} (hp : P.Small H) (sh : Shape P u v r)
    (fit : Routing29.Routes u v u v r w h) :
    ListAt P a b c d H (2^(r+h)) := by
  obtain ⟨F,hf,ev⟩ := faces P a b c d hp sh
  obtain ⟨T,ht,eq⟩ := Parity29.realize F fit (pow_nonneg (by decide : (0:ℤ) ≤ 2) _) hf
  exact ⟨T,fun i => PolygonTerms29.term_small (ht i),fun i => (ht i).1,
    fun x y z l => (ev x y z l).trans (eq x y z l)⟩

theorem parity (hp : P.Small H) (sh : Shape P u v r) (load : u+v+r ≤ w) :
    ListAt P a b c d H (2^(r+r%2)) := by
  apply route P a b c d hp sh
  exact ⟨r/2,r/2,by omega,by omega⟩

theorem spare_or_even (hp : P.Small H) (sh : Shape P u v r) (load : u+v+r ≤ w)
    (save : r%2 = 0 ∨ u+v+r < w) :
    ListAt P a b c d H (2^r) :=
  route P a b c d hp sh ((Parity29.zero_iff load).mpr save)

#print axioms faces
#print axioms route
#print axioms parity
#print axioms spare_or_even
end PrimeOrb.Profile29
