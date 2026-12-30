import PrimeOrbFlowSquare29

/-!
# The crossed input is itself a polygon

Use one state of weight one and read the first half of each message.
Thus no cost is hidden in the local state or the choice of encoding.
-/
noncomputable section
namespace PrimeOrb.Square
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing
open FieldTarget
open scoped Classical

variable {w : ℕ}

def send (a : Label w) : Msg w := (a,a)

def board (x : CylinderTest.Quad w) : Bdy w 4 :=
  ![send x.1.1,send x.1.2,send x.2.1,send x.2.2]

def Input (P : Polygon 4 w 4) : Prop :=
  P.Small 0 ∧ P.web.cost = Flow.start w ∧
  ∀ x : CylinderTest.Quad w, P.eval (board x) = CylinderTest.target x

abbrev hidden := Space.atom Unit 0

abbrev room (w : ℕ) := Joint w 4 hidden

def read (i : Fin 4) (z : (room w).el) : Label w := (z.1 i).1

theorem site (i : Fin 4) : Local i.val (read (w := w) i) := by
  intro S x y
  change (if S i.val then x.1 i else y.1 i).1 = _
  split <;> rfl

theorem load_at (w i : ℕ) : Flow.start w (inc i) = if i < 4 then w else 0 := by
  by_cases h : i < 4
  · interval_cases i <;> simp [Flow.start, Quad.cross, Quad.e13, Quad.e24, Flow.square,inc]
  · have h₀ : i ≠ 0 := by omega
    have h₁ : i ≠ 1 := by omega
    have h₂ : i ≠ 2 := by omega
    have h₃ : i ≠ 3 := by omega
    simp [Flow.start, Quad.cross, Quad.e13, Quad.e24, Flow.square,inc,h,h₀,h₁,h₂,h₃]

theorem build (w : ℕ) : ∃ P : Polygon 4 w 4, Input P := by
  obtain ⟨Z,hZ,cZ⟩ := Web.zero (X := room w) (N := 4)
  obtain ⟨U,hU,cU⟩ := Z.add (e := Flow.square.e13)
    ⟨w,read 0,read 2,site 0,site 2⟩
  obtain ⟨V,hV,cV⟩ := U.add (e := Flow.square.e24)
    ⟨w,read 1,read 3,site 1,site 3⟩
  let P : Polygon 4 w 4 := ⟨hidden,V,fun _ => 1,fun _ _ _ => rfl⟩
  have h : V.cost = Flow.start w := by
    funext f
    rw [cV,cU,cZ,zero_add,Flow.start,Quad.cross,mul_add]
  refine ⟨P,⟨?_,?_,?_⟩,h,?_⟩
  · change Fintype.card Unit ≤ _
    simp
  · intro z
    change |(1:ℤ)| ≤ _
    simp
  · intro i
    change V.cost (inc i) ≤ _
    rw [h, load_at]
    split <;> omega
  · intro x
    change (∑ u : Unit, if V.Ok (board x,u) then (1:ℤ) else 0) = _
    rw [Fintype.sum_unique]
    let z : (room w).el := (board x,())
    have hz : V.Ok z ↔ x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 := by
      rw [hV z,hU z,and_iff_right (hZ z)]
      rfl
    exact if_congr hz rfl rfl

theorem Input.load {P : Polygon 4 w 4} (h : Input P) (i : ℕ) :
    P.web.cost (inc i) ≤ w := by
  rw [h.2.1, load_at]
  split <;> omega

end PrimeOrb.Square
end

#print axioms PrimeOrb.Square.build
#print axioms PrimeOrb.Square.Input.load
