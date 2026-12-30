import ResidualSetting
import ResidualRead
import ResidualLift
import ResidualScale

/-! ## Arithmetic recovery prices for every pair of reports on one example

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

open OrbArithmetic.Sectors (tops)
open OrbArithmetic.Thin
open OrbArithmetic.Cylinders (Words)
open OrbArithmetic.Radix (tuple)
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}
  {slots bits k : ℕ} {L : ℝ}

def SimultaneousPrices (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots n : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Universal Q s G J C slots L V a y ∧
    ∀ k bits : ℕ, k ≤ slots → 2^bits ≤ Q.q^k →
    let z := tuple (fixed bits 0 le_rfl) k Q s.m y
    (∀ (I T : Type) [Fintype I] (u : Words bits n → I) (f : Words bits n → T)
      (M : ℕ), 0 < M → Priced G J V a n z u f M L) ∧
    ∀ (U : View Plane E) (B : ℝ), Extension G J V a n B U →
      Nonempty (Lift (key U) z (2 * factor n (L+B)))

lemma dominate {S Y E : Type} [Fintype E] {g : E → Y} {z : E → S}
    {ρ ρ' : ℝ} (h : Fractional (block g z) ρ) (hle : ρ ≤ ρ') :
    Fractional (block g z) ρ' := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,fun s => (h s).trans (mul_le_mul_of_nonneg_right hle
    (Finset.sum_nonneg fun e _ => hp.1 e))⟩

theorem example_prices (hn : 0 < n) (red : IsReduction (H.global i) Q.res J)
    (h : ∀ (ρ : ℝ), 1 < ρ → Example Q s (H.restrict i) J C slots n ρ L) :
    SimultaneousPrices Q s (H.restrict i) J C slots n L := by
  let N := Nat.card (Fin n → ZMod (Q.q^slots))
  have hn' : 0 < N := Nat.card_pos
  obtain ⟨E,_,_,ι,_,V,a,y,full,rich⟩ := h (slack N) (slack_pos hn')
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,full,?_⟩
  intro k bits hk cap z
  have hsize : Nat.card (Words bits n) ≤ N := by
    have onto := (onto_binary (n:=n) (bits:=bits) (Q:=Q) cap).comp
      (show Function.Surjective (fun (z : Fin n → ZMod (Q.q^slots)) (i : Fin n) =>
        Q.trunc hk (z i)) from (Q.trunc_surjective hk).comp_left)
    exact Nat.card_le_card_of_surjective _ onto
  have cov (U : View Plane E) (B : ℝ) (ext : Extension (H.restrict i) J V a n B U) :
      Fractional (block (key U) z) (slack N * factor n (L+B)) :=
    binary_cover rich (zero_le_one.trans (slack_pos hn').le) ext hk cap
  refine ⟨fun _ _ _ u f _ hm => price_law hn hm red full.adm.low hsize cov u f,?_⟩
  intro U B ext
  have d := dominate (cov U B ext)
    (mul_le_mul_of_nonneg_right (slack_two hn') (factor_pos ..).le)
  exact d.lift (mul_pos (by norm_num) (factor_pos ..)).le

theorem prices (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (red : IsReduction (H.global i) Q.res J) :
    ∃ (I : ℕ) (L : ℝ), ∀ C : ℕ, I ≤ C →
    ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop, 0 < n ∧
    ∀ slots : ℕ, overhead Q slots ≤ C * √(log s.m) →
      SimultaneousPrices Q s (H.restrict i) J C slots n L := by
  obtain ⟨I,L,h⟩ := examples Q hq sa (H.restrict i) J
  refine ⟨I,L,fun C hc => ?_⟩
  filter_upwards [h C hc] with s hs
  filter_upwards [hs] with n hn
  exact ⟨hn.1,fun k hk => example_prices hn.1 red (hn.2 k hk)⟩

theorem blocks (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (red : IsReduction (H.global i) Q.res J) :
    ∃ (I : ℕ) (L : ℝ), ∀ C : ℕ, I ≤ C → ∀ r : ℕ,
    ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop, 0 < n ∧
      2^(81*r) ≤ Q.q^(5*r) ∧ SimultaneousPrices Q s (H.restrict i) J C (5*r) n L := by
  obtain ⟨I,L,h⟩ := fixed_examples Q hq sa (H.restrict i) J
  refine ⟨I,L,fun C hc r => ?_⟩
  filter_upwards [h C hc (5*r)] with s hs
  filter_upwards [hs] with n hn
  exact ⟨hn.1,five hq r,example_prices hn.1 red hn.2⟩

#print axioms dominate
#print axioms example_prices
#print axioms prices
#print axioms blocks
end OrbArithmetic.Residual
