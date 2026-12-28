import ResidualOneBit

/-! ## The price interval for a mandatory and an externally known answer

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

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}
variable [Fintype S] [Nonempty S] [Fintype I] [Fintype E] [Nonempty E] [Fintype ι]
    {z : E → S} {N : ℕ} {L x t : ℝ}
    {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}

def Possible (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane E)
    (a : ι → Low Q E) (n : ℕ) (z : E → S) (u : S → I) (f : S → T) (M : ℕ) (B : ℝ) :=
  ∃ U : View Plane E, Extension G J V a n B U ∧ Nonempty (Plan z (key U) u f M)

def Priced (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (V : View Plane E)
    (a : ι → Low Q E) (n : ℕ) (z : E → S) (u : S → I) (f : S → T) (M : ℕ) (L : ℝ) : Prop :=
  Possible G J V a n z u f M (bill n (width u f M)) ∧
  ∀ B : ℝ, Possible G J V a n z u f M B →
    bill n (width u f M) ≤ L + B + log 2 / n / 100

theorem price_law (hn : 0 < n) (hm : 0 < M) (red : IsReduction (H.global i) Q.res J)
    (low : LowOK V n a x t) (cap : Nat.card S ≤ N)
    (cov : ∀ (U : View Plane E) (B : ℝ), Extension (H.restrict i) J V a n B U →
       Fractional (block (key U) z) (slack N * factor n (L+B))) (u : S → I) (f : S → T) :
    Priced (H.restrict i) J V a n z u f M L := by
  refine ⟨purchase hn hm red low z u f,?_⟩
  rintro B ⟨U,ext,⟨p⟩⟩
  exact p.one_bit hm hn cap (cov _ _ ext)

omit [Fintype S] [Nonempty S] [Fintype I] [Nonempty E] in
theorem Possible.mono {b c : ℝ} (h : Possible G J V a n z u f M b) (hbc : b ≤ c) :
    Possible G J V a n z u f M c := by
  obtain ⟨U,ext,p⟩ := h
  exact ⟨U,⟨ext.includes,ext.cost.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hbc (by positivity)))⟩,p⟩

#print axioms price_law
#print axioms Possible.mono
end OrbArithmetic.Residual
