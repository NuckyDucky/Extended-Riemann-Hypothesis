import ResidualRich
import ResidualTrade
import ChannelBinary

/-! ## The distribution survives every binary cut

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

variable {S : Type} [Fintype S] {ρ B L : ℝ} [Fintype E] [Fintype ι]
  {U : View Plane E} {z : E → S}
open OrbArithmetic.Sectors (tops)
open OrbArithmetic.Thin (fixed)
open OrbArithmetic.Cylinders (Words)
open OrbArithmetic.Radix (tuple)
variable {k slots bits : ℕ}

theorem Rich.observations (h : Rich G J V a n ρ L z) (hp : 0 ≤ ρ)
    (ext : Extension G J V a n B U) [Fintype T] {f : S → T} (onto : Function.Surjective f) :
    Fractional (block (key U) (f ∘ z)) (ρ * factor n (L+B)) :=
  (h.cover U B ext).2.push (mul_nonneg hp (factor_pos ..).le) onto

/-- The same completion law holds for every feasible choice of bit length,
every cut of the high vector and every deterministic extension. -/
theorem binary_cover (h : Rich G J V a n ρ L (tops Q s.m slots y)) (hp : 0 ≤ ρ)
    (ext : Extension G J V a n B U) (hk : k ≤ slots) (cap : 2^bits ≤ Q.q^k) :
    Fractional (block (key U) (tuple (fixed bits 0 le_rfl) k Q s.m y))
      (ρ * factor n (L+B)) := by
  let cut := fun (z : Fin n → ZMod (Q.q^slots)) (i : Fin n) => Q.trunc hk (z i)
  have onto : Function.Surjective cut := (Q.trunc_surjective hk).comp_left
  have surj := (onto_binary (bits:=bits) cap).comp onto
  have hh : cut ∘ tops Q s.m slots y = tops Q s.m k y :=
    funext fun e => funext fun i => Half.high_trunc hk _
  have l := h.observations hp ext surj
  rwa [Function.comp_assoc,hh,binary_tuple] at l

theorem Rich.fibre [Nonempty E] (h : Rich G J V a n ρ L z) (hp : 0 ≤ ρ)
    (ext : Extension G J V a n B U) (A : Set S) (c : E → X)
    (ok : ∀ u v, z u ∈ A → z v ∈ A → key U u = key U v → c u = c v → z u = z v) :
    (Nat.card A:ℝ) ≤ ρ * factor n (L+B) * Nat.card (Set.range c) :=
  (h.cover U B ext).2.transcript (mul_nonneg hp (factor_pos ..).le) A c ok

#print axioms Rich.observations
#print axioms binary_cover
#print axioms Rich.fibre
end OrbArithmetic.Residual
