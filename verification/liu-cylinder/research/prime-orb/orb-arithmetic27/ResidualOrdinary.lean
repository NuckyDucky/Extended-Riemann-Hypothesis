import ResidualModes
import SingleOptimal

/-! ## The same 277 answer as required output or external information

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open OrbArithmetic.Cylinders OrbArithmetic.Single
open OrbArithmetic.Signed (Packing)
open OrbArithmetic.Spectrum (room)
variable {bits d M : ℕ}
variable (P : Type) [Field P] [IsAlgClosed P] [CharP P 277]

theorem peak (e : Packing d bits) (t : Picks d bits n) :
    largestCell (idle (Words bits n)) (Single.first P e t) () = 2^(missed d bits*n) := by
  let f := Single.first P e t
  let u := idle (Words bits n)
  apply le_antisymm
  · obtain ⟨b,h⟩ := top_cell u f ()
    rw [h,← count_keep P e t]
    refine Nat.card_le_card_of_injective
      (fun x : cell u f () b => (⟨keep P e t x,x,rfl⟩ : Set.range (keep P e t))) ?_
    intro x y he
    exact Subtype.ext (combine P e t t (x.property.2.trans y.property.2.symm)
      (congrArg Subtype.val he))
  · let a : Answers d bits n := fun _ _ _ => false
    rw [← Single.size]
    refine le_trans ?_ (cell_le u f () (f (fill e a)))
    refine Nat.card_le_card_of_injective
      (fun c => (⟨fill e c,rfl,same_first P e t t c a⟩ : cell u f () (f (fill e a)))) ?_
    exact fun x y h => fill_injective e (congrArg Subtype.val h)

theorem supplied (e : Packing d bits) (t : Picks d bits n) (M : ℕ) :
    width (idle (Words bits n)) (Single.first P e t) M = units M (2^(missed d bits*n)) := by
  rw [external,peak]

theorem retained (e : Packing d bits) (t : Picks d bits n) (hm : 0 < M) :
    let R := room d bits ^ n
    let W := width (Set.rangeFactorization (Single.first P e t)) (idle (Words bits n)) M
    R ≤ W ∧ (2^bits)^n ≤ W*M ∧ W*M ≤ (2^bits)^n + R*M := by
  let g := Single.first P e t
  let h := Set.rangeFactorization g
  have onto : Function.Surjective h := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have eq : Nat.card (Words bits n) = (2^bits)^n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have eh : Nat.card (Set.range g) = _ := Single.count_first P e t
  have w := mandatory hm h onto
  have j := joint hm h
  rw [eq,eh] at j
  rw [eh] at w
  exact ⟨w,j⟩

#print axioms peak
#print axioms supplied
#print axioms retained
end OrbArithmetic.Residual
