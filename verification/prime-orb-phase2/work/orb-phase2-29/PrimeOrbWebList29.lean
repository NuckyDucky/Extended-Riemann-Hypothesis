import OrbFourTerms29
import PrimeOrbSquare29
import PrimeOrbFlat29

/-!
# Reading the surviving square at the residual threshold

With initially equal diagonals, the recorded moves supply a threshold
independent of the parent width for any fixed scale divisor.
-/
noncomputable section
namespace PrimeOrb.Square
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Crossing
open FieldTarget
open scoped Classical
set_option maxHeartbeats 1800000

variable {k n d H w J : ℕ} {P : Polygon 4 w 4}

theorem threshold {X : Space} {V : Web 4 X} (lt : V.d Flow.square.e13 < k) :
    Noncrossing (V.Fat k) := by
  rintro a b c e ha hb hc ⟨r,ra,rc,large⟩ ⟨s,_,se,_⟩
  have ub := s.lt
  have t : r = Flow.square.e13 := by
    apply Edge.ext
    · change r.src = 0
      omega
    · change r.tgt = 2
      omega
  rw [t] at large
  exact lt.not_ge large

theorem residual (p : Input P) (h : Flat P k n d H) :
    Loose P (w%k+1) n d H := by
  obtain ⟨I,fin,Q,c,count,good,app⟩ := h
  refine ⟨I,fin,Q,fun i => 2^(c i),count,?_,app⟩
  intro i
  obtain ⟨small,nc,moves,_⟩ := good i
  refine ⟨small,threshold ?_,moves.load⟩
  rw [p.2.1] at moves
  obtain ⟨u,v,_,he⟩ := Flow.residue moves nc
  rw [(Flow.values he).2.2.2.2.1]
  exact Nat.lt_succ_self _

theorem residual_fixed (p : Input P) (hj : 0 < J) (hw : J*J ≤ w)
    (h : Flat P (w/J) n d H) : Loose P (w%J+1) n d H := by
  simpa only [Flow.remainder hj hw] using residual p h

/-- The coefficient of each leaf is repeated for its whole routed family. -/
theorem columns (p : Input P) (h : Loose P k n d H) :
    ∃ (I : Type) (_ : Fintype I) (t : I → Term w) (b : I → ℝ),
      Fintype.card I ≤ 2^(d+k) ∧ (∀ i, (t i).Small (2*H)) ∧
      ∀ x, Almost n (CylinderTest.target x)
        (∑ i, b i * (CylinderTest.read (t i) x : ℝ)) := by
  obtain ⟨I,fin,Q,c,count,good,app⟩ := h
  have sub (i : I) := PolygonTerms29.four_terms (Q i) send send send send
    (good i).1 (fun v => ((good i).2.2 v).trans (p.load v)) (good i).2.1
  choose R f T bound small _ eq using sub
  refine ⟨Sigma R,inferInstance,fun z => T z.1 z.2,fun z => c z.1,?_,
    fun z => small _ _,?_⟩
  · rw [Fintype.card_sigma,pow_add]
    refine (Finset.sum_le_sum (fun i _ => bound i)).trans ?_
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ]
    exact Nat.mul_le_mul_right _ count
  · intro x
    have h₁ := app (board x)
    have hx (i : I) : (Q i).eval (board x) = ∑ j, CylinderTest.read (T i j) x :=
      eq i x.1.1 x.1.2 x.2.1 x.2.2
    rw [Fintype.sum_sigma]
    simpa only [p.2.2,hx,Int.cast_sum,Finset.mul_sum] using h₁

end PrimeOrb.Square
end

#print axioms PrimeOrb.Square.threshold
#print axioms PrimeOrb.Square.residual_fixed
#print axioms PrimeOrb.Square.columns
