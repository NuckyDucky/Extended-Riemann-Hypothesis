import ChannelMargin

/-! ## Simultaneous arithmetic pricing at every eligible width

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
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple)
variable {bits d k : ℕ}
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}

/-- This upper bound is independent of the chosen sample. -/
theorem bound [Finite E] [Nonempty E] [Fintype ι] (red : IsReduction (H.global i) Q.res J)
    (adm : Admissible Q s C V a y) (k : ℕ) (f : Words bits n → X) :
    seen Q s.m k bits (H.restrict i) J V a y f ≤ price f n := seen_le red adm.low y f

def Simultaneous (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C n : ℕ) (x loss : ℝ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Admissible Q s C V a y ∧
    (∀ j t, WidthLE (y j t) (s.m * Q.c + x)) ∧
    Function.Surjective (Sectors.tops Q s.m (places Q x) y) ∧
    ∀ k bits : ℕ, k ≤ places Q x → 2^bits ≤ Q.q^k →
    Function.Surjective (tuple (fixed bits 0 le_rfl) k Q s.m y) ∧
    (∀ (X : Type) (f : Words bits n → X),
      seen Q s.m k bits G J V a y f ∈ Set.Icc (price f n - loss) (price f n)) ∧
    ∀ (d : ℕ) (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
      [CharP P 277] [CharP R 139] (e : Packing d bits) (t : Choices d bits n),
      let p := seen Q s.m k bits G J V a y (first P R e t)
      let q := seen Q s.m k bits G J V a y (totals P R e t)
      p ∈ Set.Icc (firstCost d bits - loss) (firstCost d bits) ∧
      q ∈ Set.Icc (bothCost bits - loss) (bothCost bits) ∧
      |(q-p) - (↑(bits/3^(d+1)) : ℝ) * miss d| ≤ loss

/-- The arithmetic example comes before all reports, characteristics and packings. -/
theorem simultaneous (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (red : IsReduction (H.global i) Q.res J) :
    ∃ (C₀ : ℕ) (L : ℝ), ∀ C : ℕ, C₀ ≤ C →
      ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ x : ℝ, Q.C ≤ x → x ≤ C * √(log s.m) →
        Simultaneous Q s (H.restrict i) J C n x L := by
  obtain ⟨C₀,L,h⟩ := lower Q hq sa (H.restrict i) J
  refine ⟨C₀,L,fun C hc => ?_⟩
  filter_upwards [h C hc] with s hs
  filter_upwards [hs] with n hn
  have : NeZero n := ⟨hn.1.ne'⟩
  refine ⟨hn.1,fun x hx fit => ?_⟩
  have hfit : overhead Q (places Q x) ≤ x := places_fit hx
  obtain ⟨E,_,_,ι,_,V,a,y,h⟩ := hn.2 _ (hfit.trans fit)
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,h.adm,?_,h.onto,?_⟩
  · intro j t
    refine (h.small j t).mono ?_
    rw [limit_eq]
    exact add_le_add le_rfl hfit
  · intro k b hk cap
    refine ⟨(h.read hk cap).1,fun _ f => h.range red hk cap f,?_⟩
    intro d P R _ _ _ _ _ _ e t
    exact costs P R red h hk cap e t

#print axioms bound
#print axioms simultaneous
end OrbArithmetic.Channel
