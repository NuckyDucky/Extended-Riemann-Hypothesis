import ResidualRead
import SingleOptimal

/-! ## The hardest ordinary report in an arithmetic state space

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
open OrbArithmetic.Radix (tuple)
open OrbArithmetic.Thin (fixed)
open OrbArithmetic.Sectors (tops)
variable {d k bits slots : ℕ} {D ρ B L : ℝ} [Fintype E] [Nonempty E]
variable (P : Type) [Field P] [IsAlgClosed P] [CharP P 277]

theorem bottleneck (e : Packing d bits) (t : Picks d bits n)
    {g : E → Y} {z : E → Words bits n}
    (h : Fractional (block g z) D) (hd : 0 ≤ D) (c : E → X)
    (ok : ∀ u v, Single.first P e t (z u) = Single.first P e t (z v) →
      g u = g v → c u = c v → z u = z v) :
    (2:ℝ)^(missed d bits*n) ≤ D * Nat.card (Set.range c) := by
  have lo := h.transcript hd (Set.range (fill (n:=n) e)) c
  rw [hard_size,Nat.cast_pow,Nat.cast_ofNat] at lo
  refine lo (fun u v hu hv => ok u v ?_)
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  rw [← ha,← hb]
  exact same_first P e t t a b

variable [Fintype ι] {U : View Plane E}

theorem single (h : Rich G J V a n ρ L (tops Q s.m slots y)) (hp : 0 ≤ ρ)
    (ext : Extension G J V a n B U) (hk : k ≤ slots) (cap : 2^bits ≤ Q.q^k)
    (e : Packing d bits) (t : Picks d bits n) (c : E → X)
    (ok : let z := tuple (fixed bits 0 le_rfl) k Q s.m y
          ∀ u v, Single.first P e t (z u) = Single.first P e t (z v) →
            key U u = key U v → c u = c v → z u = z v) :
    (2:ℝ)^(missed d bits*n) ≤ ρ * factor n (L+B) * Nat.card (Set.range c) :=
  bottleneck P e t (binary_cover h hp ext hk cap) (mul_nonneg hp (factor_pos ..).le) c ok

#print axioms bottleneck
#print axioms single
end OrbArithmetic.Residual
