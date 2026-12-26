import Uniform
import AxisLayerDensity
import CylinderCeiling
import MultiGrid
import RecoveredView
/- Paired sextic analogue of the coverage step of openai/math
   Activation/Theorem.lean. See UPSTREAM-LICENSE.txt, Apache-2.0. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField

open private height_range reduction from CylinderCeiling

theorem extract_all (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q P, ∀ (g : Gal(K/ℚ)) (t : ℝ), Within Q s C g t →
    ∀ {A : Type} [Field A] [IsAlgClosed A]
    (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
    ∀ (J : ColdPrice (ZMod Q.q)), Extraction.IsReduction (H.global i) Q.res J →
      ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
        Admissible Q s C V lows y → gain (H.restrict i) J V lows y ≤ 1+t+ε := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Extraction.law
  have ext := Extraction.Law.extract K (Q.c + C) (bound (radius P)) (ε/2)
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) (bound_pos _).le (by positivity)
  filter_upwards [Scale.tendsto_m_real.eventually (AxisLayer.auxPrime K),
    Scale.tendsto_m.eventually ext] with s aux read
  intro g t joint A _ _ H i pf J red L ι _ _ _ n _ V lows y adm
  obtain ⟨p,hp,hp',split⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := split.exists_map
  obtain ⟨J',hJ'⟩ := reduction pf ρ
  obtain ⟨T,lo,hi,eq,small⟩ := joint H i pf adm {p.val}
    (by simpa using p.property.one_lt) (by simpa using hp') (by simpa using one_fits s)
  have hw := (height_range (Q := Q) s C).2
  have hz (j : Fin (n+n)) (l : L) :
      WidthLE (twin g y j l) (High.height s (Module.finrank ℚ K) C) := by
    unfold twin
    cases finSumFinEquiv.symm j with
    | inl a => exact (adm.height a l).map (MulSemiringAction.toRingHom _ _ g)
    | inr a => exact (adm.height a l).map (MulSemiringAction.toRingHom _ _ g⁻¹)
  have recov := read H i Q J red p.val ρ J' hJ' hp V lows (twin g y) T
    lo (hi p.val (by simp)) (fun j e => (hz j e).mono hw)
  rw [eq,Nat.cast_add] at recov
  rw [gain,H.restrict_center,div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  linarith only [recov,small]

theorem extract_pair {A : Type} [Field A] [IsAlgClosed A] (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (pf : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (red : Extraction.IsReduction (H.global i) Q.res J)
    (P : ScaleParams) (C : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q P, ∀ (g : Gal(K/ℚ)) (t : ℝ), Within Q s C g t →
      ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
        Admissible Q s C V lows y → gain (H.restrict i) J V lows y ≤ 1+t+ε := by
  filter_upwards [extract_all Q P C ep] with s h
  exact fun g t yes => h g t yes H i pf J red

theorem one_plus {A : Type} [Field A] [IsAlgClosed A] (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (pf : H.ProductFormulaAt i) :
    ∃ J : ColdPrice (ZMod Q.q), ∀ (P : ScaleParams) (C : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ s in Scale.large Q.q P, BandExcess s.b s.m Q.q s.H s.core 6 (derivedAverage K) →
      ∀ {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K},
        Admissible Q s C V lows y → gain (H.restrict i) J V lows y ≤ 1+ε := by
  obtain ⟨J,red⟩ := reduction pf Q.res
  refine ⟨J,fun P C ε ep => ?_⟩
  obtain ⟨g,_,_,_,use⟩ := uniform Q P C (half_pos ep)
  filter_upwards [use,extract_pair Q H i pf J red P C (half_pos ep)] with s step read
  intro ex L ι _ _ _ n _ V lows y adm
  exact (read g _ (step ex) adm).trans (by linarith)

#print axioms extract_all
#print axioms extract_pair
#print axioms one_plus
end Orbit23
