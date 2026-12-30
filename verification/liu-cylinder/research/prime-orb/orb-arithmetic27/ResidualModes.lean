import ResidualCells

/-! ## The retained and externally supplied versions of one observation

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

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}

def idle (S : Type) : S → Unit := fun _ => ()

variable [Fintype S] [Nonempty S] [Fintype I]

omit [Fintype I] in
lemma held_height (u : S → I) (i : I) :
    largestCell u (idle S) i = Nat.card {s : S // u s = i} := by
  obtain ⟨t,ht⟩ := top_cell u (idle S) i
  have eq : cell u (idle S) i t = {s | u s = i} := by
    ext s
    simp [cell,idle]
  rw [ht,eq]
  rfl

lemma volume (u : S → I) :
    (∑ i, largestCell u (idle S) i) = Nat.card S := by
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  rw [Fintype.card_sigma] at e
  simp_rw [held_height,Nat.card_eq_fintype_card]
  exact e

lemma mandatory (hm : 0 < M) (u : S → I) (hu : Function.Surjective u) :
    Nat.card I ≤ width u (idle S) M := by
  calc
    _ = ∑ _ : I, 1 := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [slotsFor,held_height]
      obtain ⟨s,hs⟩ := hu i
      have : Nonempty {s : S // u s = i} := ⟨s,hs⟩
      have c : 0 < Nat.card {s : S // u s = i} := Nat.card_pos
      apply Nat.pos_of_ne_zero
      intro h
      have a := units_cover (k:=Nat.card {s : S // u s = i}) hm
      rw [h,zero_mul] at a
      omega

theorem joint (hm : 0 < M) (u : S → I) :
    Nat.card S ≤ width u (idle S) M * M ∧
    width u (idle S) M * M ≤ Nat.card S + Nat.card I * M := by
  rw [← volume u,width,Finset.sum_mul]
  constructor
  · exact Finset.sum_le_sum fun i _ => units_cover hm
  · calc
      _ ≤ ∑ i, (largestCell u (idle S) i + M) := Finset.sum_le_sum fun i _ =>
          (units_upper M _).trans (Nat.sub_le _ _)
      _ = _ := by simp [Finset.sum_add_distrib,Nat.card_eq_fintype_card]

omit [Nonempty S] in
theorem external (f : S → T) (M : ℕ) :
    width (idle S) f M = units M (largestCell (idle S) f ()) := by
  simp [width,slotsFor]

#print axioms held_height
#print axioms volume
#print axioms mandatory
#print axioms joint
#print axioms external
end OrbArithmetic.Residual
