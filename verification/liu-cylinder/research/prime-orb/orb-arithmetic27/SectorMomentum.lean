import SectorLow

/-! ## Reflect a virtual spectrum including its points at infinity

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

lemma included (P : Momentum) : (fun u => P.coord (reflY u)) ∈ closure (Set.range evalMomentum) := by
  have c : Continuous (fun Q : Momentum => fun u => Q.coord (reflY u)) :=
    continuous_pi (fun u => Momentum.continuous_coord _)
  refine Momentum.denseRange_of.induction_on P (isClosed_closure.preimage c) ?_
  intro x
  refine subset_closure ⟨reflY x,?_⟩
  funext u
  rw [Momentum.of_coord,adjoint]
  rfl

def reflect (P : Momentum) : Momentum := ⟨_,included P⟩

@[fun_prop] lemma continuous_reflect : Continuous reflect :=
  (continuous_pi (fun u => Momentum.continuous_coord (reflY u))).subtype_mk included

@[simp] lemma reflect_coord (P : Momentum) (u : Plane) : (reflect P).coord u = P.coord (reflY u) := rfl
@[simp] lemma twice (P : Momentum) : reflect (reflect P) = P := by ext u; simp
@[simp] lemma reflect_zero : reflect 0 = 0 := by ext u; simp
@[simp] lemma reflect_of (x : Plane) : reflect (.of x) = .of (reflY x) := by
  ext u; simp [adjoint]
@[simp] lemma reflect_s (P : Momentum) : (reflect P).s = P.s := by
  unfold Momentum.s
  rw [reflect_coord,reflY_eq (by simp)]

lemma sum {X Y Z : Momentum} (h : X.SumsTo Y Z) :
    (reflect X).SumsTo (reflect Y) (reflect Z) := by
  refine h.induction ?_ ?_
  · exact Momentum.isClosed_sumsTo.preimage (by fun_prop :
      Continuous fun q : Momentum × Momentum × Momentum =>
        (reflect q.1, reflect q.2.1, reflect q.2.2))
  · intro x y
    simp only [reflect_of,map_add]
    exact Momentum.sumsTo_of _ _

variable {k : Type} [Field k] {m : ℕ}

def twist (A : SpectralAlgebra k m) : SpectralAlgebra k m where
  carrier := A
  spec i x := reflect ⁻¹' A.spec i x
  isClosed_spec i x := (A.isClosed_spec i x).preimage continuous_reflect
  spec_bot x := by simp [A.spec_bot]
  spec_mono h := fun e => A.spec_mono h e
  spec_subset_last i := fun e => A.spec_subset_last i e
  spec_last_eq_empty := by
    intro x
    rw [← A.spec_last_eq_empty]
    rw [Set.preimage_eq_empty_iff,Set.range_eq_univ.mpr (Function.Involutive.surjective twice)]
    simp
  spec_one_subset := by
    intro P h
    have eq : reflect P = 0 := A.spec_one_subset h
    simpa using congrArg reflect eq
  spec_add i x y := Set.preimage_mono (A.spec_add i x y)
  spec_smul_subset i c x := Set.preimage_mono (A.spec_smul_subset i c x)
  product := by
    intro i x y P h
    obtain ⟨X,Y,a,b,add,hx,hy,ha,hb,pay⟩ := A.product (P:=reflect P) h
    refine ⟨reflect X,reflect Y,a,b,by simpa using sum add,?_,?_,ha,hb,?_⟩
    · simpa using hx
    · simpa using hy
    · intro h
      apply pay
      exact h.imp (fun hn he => hn (by rw [he,reflect_zero]))
        (fun hn he => hn (by rw [he,reflect_zero]))
  split := by
    intro u b
    obtain ⟨L,R,eq,hL,hR⟩ := A.split (reflY u) b
    refine ⟨L,R,eq,?_,?_⟩
    · intro i x P h
      obtain ⟨mem,le⟩ := hL i x (show reflect P ∈ A.spec i (L x) from h)
      exact ⟨mem,by simpa using le⟩
    · intro i x P h
      obtain ⟨mem,le⟩ := hR i x (show reflect P ∈ A.spec i (R x) from h)
      exact ⟨mem,by simpa using le⟩

#print axioms reflect_s
#print axioms sum
#print axioms twist
end OrbArithmetic.Sectors
