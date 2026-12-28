import ChannelGrowth

/-! ## An exact criterion for a uniformly bounded family of reports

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

/-- A family might eventually request no eligible reports. -/
def EmptyAt (Q : DigitPrime K) (C : ℕ) (s : Scale Q.q sa) (n : ℕ) (F : Family Q.q sa) : Prop :=
  ∀ (k b : ℕ), overhead Q k ≤ C * √(log s.m) → 2^b ≤ Q.q^k →
  ∀ (X : Type) (f : Words b n → X), ¬ F s n k b X f

lemma Capped.empty_or_order [NeZero n] {T : ℝ} {F : Family Q.q sa}
    (h : Capped Q G J C s n F T) :
    CenterLE G J ∨ EmptyAt Q C s n F := by
  by_cases p : CenterLE G J
  · exact Or.inl p
  right
  intro k b fit cap X f hf
  apply p
  apply force_order G J k s.m f (T:=T)
  intro E _ _ V
  exact h k b fit cap X f hf (zero_admissible Q s C n V)

def EventuallyAt {q : ℕ} (L : Filter (Scale q sa)) (N : Scale q sa → Filter ℕ)
    (P : Scale q sa → ℕ → Prop) : Prop :=
  ∀ᶠ s in L, ∀ᶠ n in N s, P s n

/-- The filter may select any late scales and any cofinal lane counts at each scale. -/
theorem criterion (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C →
      ∀ (L : Filter (Scale Q.q sa)), L ≤ Scale.large Q.q sa →
      ∀ (N : Scale Q.q sa → Filter ℕ), (∀ s, N s ≤ atTop) → ∀ F : Family Q.q sa,
      (∃ T, EventuallyAt L N (fun s n => Capped Q G J C s n F T)) ↔
      (CenterLE G J ∨ EventuallyAt L N (fun s n => EmptyAt Q C s n F)) ∧
        ∃ D, EventuallyAt L N (fun s n => Growth Q C s n F D) := by
  obtain ⟨C₀,loss,h⟩ := quantitative Q hq sa G J
  refine ⟨C₀,fun C hc L hl N hn F => ?_⟩
  have evt := (h C hc).filter_mono hl
  unfold EventuallyAt
  constructor
  · rintro ⟨T,paid⟩
    constructor
    · by_cases p : CenterLE G J
      · exact Or.inl p
      right
      filter_upwards [paid] with s hs
      filter_upwards [hs,(eventually_gt_atTop (0:ℕ)).filter_mono (hn s)] with n bound pos
      have : NeZero n := ⟨pos.ne'⟩
      exact bound.empty_or_order.resolve_left p
    · refine ⟨100*(T+loss),?_⟩
      filter_upwards [evt,paid] with s hs cost
      filter_upwards [hs.filter_mono (hn s),cost] with n h c
      exact (h F T).2 c
  · rintro ⟨ord|empty,D,hd⟩
    · refine ⟨D/100,?_⟩
      filter_upwards [evt,hd] with s hs g
      filter_upwards [hs.filter_mono (hn s),g] with n h growth
      apply (h F (D/100)).1 ord
      rwa [show (100:ℝ)*(D/100) = D by ring]
    · refine ⟨0,?_⟩
      filter_upwards [empty] with s hs
      filter_upwards [hs] with n no
      exact fun k b fit cap X f hf => False.elim (no k b fit cap X f hf)

theorem compatible (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (red : IsReduction (H.global i) Q.res J) :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ F : Family Q.q sa,
      (∃ T, ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
        Capped Q (H.restrict i) J C s n F T) ↔
      ∃ D, ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop, Growth Q C s n F D := by
  obtain ⟨C₀,h⟩ := criterion Q hq sa (H.restrict i) J
  refine ⟨C₀,fun C hc F => ?_⟩
  exact (h C hc _ le_rfl (fun _ => atTop) (fun _ => le_rfl) F).trans
    (and_iff_right (Or.inl (of_reduction red)))

#print axioms Capped.empty_or_order
#print axioms criterion
#print axioms compatible
end OrbArithmetic.Channel
