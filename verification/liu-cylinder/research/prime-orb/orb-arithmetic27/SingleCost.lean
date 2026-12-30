import HorizonLabel
import SingleBook
import ChannelFraction

/-! ## The simultaneous costs with only characteristic 277

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Single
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
open OrbArithmetic.Channel
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple)
variable {bits d k : ℕ}
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}

variable (P : Type) [Field P] [IsAlgClosed P] [CharP P 277]
variable [Finite E] [Nonempty E] [Fintype ι] [NeZero n]

theorem costs (red : IsReduction (H.global i) Q.res J)
    (h : Universal Q s (H.restrict i) J C slots l V a y)
    (hk : k ≤ slots) (cap : 2^bits ≤ Q.q^k) (e : Packing d bits) (t : Picks d bits n) :
    let p := seen Q s.m k bits (H.restrict i) J V a y (Single.first P e t)
    let q := seen Q s.m k bits (H.restrict i) J V a y (Single.both P e t)
    p ∈ Set.Icc (firstCost d bits - l) (firstCost d bits) ∧
    q ∈ Set.Icc (bothCost bits - l) (bothCost bits) ∧
    |(q-p) - (↑(bits/3^(d+1)) : ℝ) * miss d| ≤ l := by
  have a₁ := h.range red hk cap (Single.first P e t)
  have a₂ := h.range red hk cap (Single.both P e t)
  rw [Single.first_price] at a₁
  rw [Single.both_price] at a₂
  refine ⟨a₁,a₂,?_⟩
  rw [← extra_formula,extraCost,firstCost,bothCost,abs_le]
  constructor <;> linarith only [a₁.1,a₁.2,a₂.1,a₂.2]

#print axioms costs
end OrbArithmetic.Single
