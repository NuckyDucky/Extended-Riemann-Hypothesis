import ResidualCoins
import ResidualRate

/-! ## Seventeen ternary answers per block with arbitrary random seeds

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
variable {d bits r : ℕ} {D ρ B L : ℝ} [Fintype E] {g : E → Y}
  {R : Type} [Fintype R] {p : R → ℝ} {α M : ℝ}

def hard (e : Packing d bits) (n : ℕ) := Set.range (fill (n:=n) e)

theorem hard_card (e : Packing d bits) :
    (Nat.card (hard e n):ℝ) = 2^(missed d bits*n) := by
  rw [hard,hard_size,Nat.cast_pow,Nat.cast_ofNat]

variable (P : Type) [Field P] [IsAlgClosed P] [CharP P 277]

def Decodes (g : E → Y) (z : E → Words bits n) (e : Packing d bits)
    (t : E → Picks d bits n) (c : E → X) (ok : Set E) : Prop :=
  ∀ u v, u ∈ ok → v ∈ ok →
    Single.first P e (t u) (z u) = Single.first P e (t v) (z v) →
    g u = g v → c u = c v → z u = z v

omit [Fintype E] in
theorem restrict {z : E → Words bits n} {e : Packing d bits} {t : E → Picks d bits n}
    {c : E → X} {ok : Set E} (h : Decodes P g z e t c ok) :
    Reads g z (hard e n) c ok := by
  intro u v hu hv hu' hv'
  refine h u v hu hv ?_
  obtain ⟨a,ha⟩ := hu'
  obtain ⟨b,hb⟩ := hv'
  rw [← ha,← hb]
  exact same_first P e _ _ a b

theorem plain {z : E → Words bits n} (q : Lift g z D) (hd : 0 ≤ D)
    (e : Packing d bits) (t : R → E → Picks d bits n) (hp : p ∈ laws R)
    (c : R → E → X) (ok : R → Set E) (h : ∀ i, Decodes P g z e (t i) (c i) (ok i))
    (bound : ∀ i, (Nat.card (Set.range (c i)) : ℝ) ≤ M)
    (hw : ∀ u, z u ∈ hard e n → α ≤ average p (win ∘ ok) u) :
    α * (2:ℝ)^(missed d bits*n) ≤ D * M := by
  rw [← hard_card e]
  exact randomized q hd hp c ok (fun i => restrict P (h i)) bound hw

theorem seventeen {z : E → Words (81*r) n} (q : Lift g z (ρ * factor n (L+B)))
    (hρ : 0 ≤ ρ) (e : Packing 3 (81*r)) (t : R → E → Picks 3 (81*r) n)
    (hp : p ∈ laws R) (c : R → E → X) (ok : R → Set E)
    (h : ∀ i, Decodes P g z e (t i) (c i) (ok i))
    (bound : ∀ i, Nat.card (Set.range (c i)) ≤ 3^(17*r*n))
    (hw : ∀ u, z u ∈ hard e n → α ≤ average p (win ∘ ok) u) :
    α ≤ ρ * exp (n * (100*(L+B) - r*delta)) := by
  apply strong
  exact plain P q (mul_nonneg hρ (factor_pos ..).le) e t hp c ok h
    (fun i => by exact_mod_cast bound i) hw

#print axioms hard_card
#print axioms restrict
#print axioms plain
#print axioms seventeen
end OrbArithmetic.Residual
