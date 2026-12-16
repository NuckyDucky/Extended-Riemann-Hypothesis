import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
The arithmetic question in Mathlib alone. The split multiplier comes from
Baiying Liu, long paper, Theorem 12.3. The prime factor, Gaussian and
mesh are our specialization. Every window contains finitely many primes.
-/
noncomputable section
namespace FieldTarget.LiuPrime
open Filter Real NumberField IsDedekindDomain Topology
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def Split (p : Nat.Primes) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm (v.asIdeal.under ℤ) = p.val →
    v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 1

def theta : ℝ := sqrt 2 / 4

def weight (p : Nat.Primes) : ℝ :=
  (1 - theta * (if Split K p then 1 else 0)) *
    (((p.val:ℝ)-1) / p.val^2 * log p.val) / (2 * (1 - theta / Module.finrank ℚ K))

def gaussian (v x : ℝ) : ℝ := exp (-x^2 / (2*v)) / sqrt (2*π*v)

def Test : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, (∀ p, p ∈ P ↔ |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000) ∧
    (∑ p ∈ P, weight K p * gaussian (δ^2/10^12*T) (log p.val - (T - (i:ℝ)/T))) ≤
      1/(2:ℝ) + C * exp ((-1/2+3*δ)*T)

def Bound : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], Test L

end FieldTarget.LiuPrime

#print axioms FieldTarget.LiuPrime.Bound
