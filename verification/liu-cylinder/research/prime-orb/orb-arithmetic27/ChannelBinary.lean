import ChannelRange

/-! ## Binary readings at any shorter precision

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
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

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Cylinders
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple decode)
variable {bits : ℕ}

open OrbArithmetic.Sectors (tops)
variable {k : ℕ}

def binary (Q : DigitPrime K) (k bits : ℕ) (z : Fin n → ZMod (Q.q^k)) : Words bits n :=
  fun i => ((z i).val : ℕ)

lemma onto_binary (cap : 2^bits ≤ Q.q^k) : Function.Surjective (binary (n:=n) Q k bits) := by
  intro v
  refine ⟨fun i => ((v i).val : ℕ),funext fun i => ?_⟩
  unfold binary
  rw [ZMod.val_natCast_of_lt ((v i).val_lt.trans_le cap),ZMod.natCast_zmod_val]

lemma binary_tuple (y : Fin n → E → 𝓞 K) :
    binary Q k bits ∘ tops Q m k y = tuple (fixed bits 0 le_rfl) k Q m y := by
  funext e i
  change ((high Q m k (y i e)).val : ZMod (2^bits)) = _
  rw [Sectors.high_val]
  rfl

variable [Finite E] [Fintype ι]

theorem Universal.read (h : Universal Q s G J C slots l V a y) (hk : k ≤ slots)
    (cap : 2^bits ≤ Q.q^k) :
    Function.Surjective (tuple (fixed bits 0 le_rfl) k Q s.m y) ∧
    ∀ (X : Type) (f : Words bits n → X),
      price f n - l ≤ seen Q s.m k bits G J V a y f := by
  let cut := fun (z : Fin n → ZMod (Q.q^slots)) (i : Fin n) => Q.trunc hk (z i)
  have onto : Function.Surjective cut := (Q.trunc_surjective hk).comp_left
  let b := binary Q k bits ∘ cut
  have surj : Function.Surjective b := (onto_binary cap).comp onto
  have eq : b ∘ tops Q s.m slots y = tuple (fixed bits 0 le_rfl) k Q s.m y := by
    have hh : cut ∘ tops Q s.m slots y = tops Q s.m k y :=
      funext fun e => funext fun i => Half.high_trunc hk _
    rw [← binary_tuple,show b ∘ tops Q s.m slots y = binary Q k bits ∘ (cut ∘ tops Q s.m slots y) from rfl,hh]
  refine ⟨eq ▸ surj.comp h.onto,fun X f => ?_⟩
  have lo := h.all X (f ∘ b)
  rw [price_comp f surj,Function.comp_assoc,eq] at lo
  exact lo

theorem Universal.range [Nonempty E]
    {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}
    (h : Universal Q s (H.restrict i) J C slots l V a y) (red : IsReduction (H.global i) Q.res J)
    (hk : k ≤ slots) (cap : 2^bits ≤ Q.q^k) (f : Words bits n → X) :
    seen Q s.m k bits (H.restrict i) J V a y f ∈ Set.Icc (price f n - l) (price f n) :=
  ⟨(h.read hk cap).2 X f,seen_le red h.adm.low y f⟩

#print axioms onto_binary
#print axioms binary_tuple
#print axioms Universal.read
#print axioms Universal.range
end OrbArithmetic.Channel
