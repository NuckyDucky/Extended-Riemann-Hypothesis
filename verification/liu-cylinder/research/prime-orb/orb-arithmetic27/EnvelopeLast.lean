import SpanAllowed

/-! ## Changing the test cutoff when full values are available

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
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

variable {k : Type} [Field k] {m l : ℕ}

/-- Collapse all positive levels of a new test to its last level. -/
def last (A : SpectralAlgebra k l) (hm : 0 < m) : SpectralAlgebra k m where
  carrier := A
  spec i x := A.spec (if i = 0 then 0 else l) x
  isClosed_spec _ _ := A.isClosed_spec _ _
  spec_bot x := by simpa using A.spec_bot x
  spec_mono := by
    intro i j hij x
    exact A.spec_mono (by split_ifs <;> omega)
  spec_subset_last := by
    intro i x
    rw [ite_eq_right hm.ne']
    exact A.spec_subset_last _
  spec_last_eq_empty := by rw [ite_eq_right hm.ne']; exact A.spec_last_eq_empty
  spec_one_subset := by rw [ite_eq_right hm.ne']; exact A.spec_one_subset
  spec_add _ x y := A.spec_add _ x y
  spec_smul_subset _ _ _ := A.spec_smul_subset _ _ _
  product := by
    intro i x y P h
    by_cases hi : i = 0
    · simp [hi,A.spec_bot] at h
    rw [ite_eq_right hi] at h
    obtain ⟨X,Y,a,b,add,hx,hy,_⟩ := A.product h
    refine ⟨X,Y,0,0,add,?_,?_,Nat.pos_of_ne_zero hi,Nat.pos_of_ne_zero hi,fun _ => Nat.pos_of_ne_zero hi⟩
    · exact A.spec_subset_last _ hx
    · exact A.spec_subset_last _ hy
  split := by
    intro u b
    obtain ⟨L,R,eq,hL,hR⟩ := A.split u b
    exact ⟨L,R,eq,fun _ _ => hL _ _,fun _ _ => hR _ _⟩

lemma last_pass (A : SpectralAlgebra k l) (hm : 0 < m) {j : ℕ} (hj : 0 < j)
    (x : A) (P : Momentum) : (last A hm).Pass j x P ↔ A.Pass l x P := by
  change P ∉ A.spec (if j = 0 then 0 else l) x ↔ _
  rw [ite_eq_right hj.ne']
  exact Iff.rfl

#print axioms last
#print axioms last_pass
end OrbArithmetic.Envelope
