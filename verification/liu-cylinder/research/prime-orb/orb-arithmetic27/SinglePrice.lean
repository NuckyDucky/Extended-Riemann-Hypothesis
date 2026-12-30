import SingleCost
import SingleOptimal

/-! ## Price of the exact supplement on a common arithmetic instance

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

theorem cost_keep (red : IsReduction (H.global i) Q.res J)
    (h : Universal Q s (H.restrict i) J C slots l V a y)
    (hk : k ≤ slots) (cap : 2^bits ≤ Q.q^k) (e : Packing d bits) (t : Picks d bits n) :
    seen Q s.m k bits (H.restrict i) J V a y (keep P e t) ∈
      Set.Icc ((missed d bits:ℝ) * log 2 / 100 - l) (missed d bits * log 2 / 100) := by
  have a₁ := h.range red hk cap (keep P e t)
  rwa [keep_price] at a₁

omit [NeZero n] in
theorem best (red : IsReduction (H.global i) Q.res J)
    (h : Universal Q s (H.restrict i) J C slots l V a y)
    (hk : k ≤ slots) (cap : 2^bits ≤ Q.q^k) (e : Packing d bits) (t u : Picks d bits n)
    (f : Words bits n → X)
    (decode : ∀ x y, Single.first P e t x = Single.first P e t y → f x = f y → x = y) :
    seen Q s.m k bits (H.restrict i) J V a y (keep P e u) - l ≤
      seen Q s.m k bits (H.restrict i) J V a y f := by
  apply le_trans _ (h.range red hk cap f).1
  refine sub_le_sub ?_ le_rfl
  apply le_trans (h.range red hk cap (keep P e u)).2
  have he := minimum P e t u f decode
  have hp : 0 < (Nat.card (Set.range (keep P e u)):ℝ) := by
    rw [count_keep]
    positivity
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.log_le_log hp (Nat.cast_le.mpr he)) (by positivity))
    (by norm_num)

#print axioms cost_keep
#print axioms best
end OrbArithmetic.Single
