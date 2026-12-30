import SectorMomentum

/-! ## Transport the full arithmetic admissibility test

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

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {k : Type} [Field k] {A : SpectralAlgebra k s.m}

def test (t : TagTest Q s A E) : TagTest Q s (twist A) E where
  red := t.red
  φ := t.φ
  q_ne := t.q_ne
  l := t.l
  mem := t.mem

lemma test_good {t : TagTest Q s A E} (ht : t.Good (V.map reflY) (flipLow ∘ a)) :
    (test t).Good V a := by
  constructor
  · intro u x hx P hP
    exact ht.available (center_holds hx) (P:=reflect P) (by rw [reflect_coord,reflY_reflY]; exact hP)
  · intro l P f hp hm hc
    apply ht.low l (P:=reflect P) (f:=f) (by rwa [reflect_s]) hm
    change ((3/4:ℝ):EReal) < (reflect P).coord ((a l).v • axis)
    rw [reflect_coord,map_smul,axis_fixed]
    exact hc

lemma mirror_tag [Fintype ι] (adm : Admissible Q s C V a y) :
    Admissible Q s C (V.map reflY) (flipLow ∘ a) y := by
  refine ⟨low_ok adm.low,adm.height,?_⟩
  intro k _ A t ht j P hs
  have h := adm.tag (test t) (test_good ht) j (reflect P) (by rwa [reflect_s])
  change A.Pass s.m (t.eval (y j)) (reflect (reflect P)) at h
  rwa [twice] at h

#print axioms test_good
#print axioms mirror_tag
end OrbArithmetic.Sectors
