import ChannelFirst

/-! ## Bounded width from the 277 report alone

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
open OrbArithmetic.Half (tilt)
attribute [local instance] Cylinders.p277 Cylinders.p139
variable {x e T : ℝ}

/-- Every positive cap radius grows without bound. The criterion also
works after selection of any nontrivial subfilter of scales. -/
theorem first_iff (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C →
      ∀ (L : Filter (Scale Q.q sa)) [L.NeBot], L ≤ Scale.large Q.q sa →
      ∀ e : Scale Q.q sa → ℝ,
      (∃ T : ℝ, ∀ᶠ s in L, FirstBound Q s G J C (e s) T) ↔
      CenterLE G J ∧ ∃ M : ℝ, ∀ᶠ s in L, e s ≤ M := by
  obtain ⟨C₀,D,h⟩ := first_threshold Q hq sa G J
  refine ⟨C₀+1,fun C hc L _ hl e => ?_⟩
  have high : Tendsto (fun s : Scale Q.q sa => (C:ℝ) * √(log s.m)) (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)).const_mul_atTop
      (by exact_mod_cast (show 0 < C by omega))
  have p := firstRate_pos K
  constructor
  · rintro ⟨T,paid⟩
    let M := max Q.C ((T+D)/firstRate K)
    obtain ⟨s,hs⟩ := paid.exists
    refine ⟨order_of_first hs,M,?_⟩
    filter_upwards [paid,(h C (by omega)).filter_mono hl,
      (high.eventually (eventually_gt_atTop M)).filter_mono hl] with s cap th tall
    have le : effective (Q:=Q) s C (e s) ≤ M := by
      rcases le_total (effective (Q:=Q) s C (e s)) Q.C with h|h
      · exact h.trans (le_max_left ..)
      apply le_trans _ (le_max_right ..)
      rw [le_div_iff₀ p]
      linarith only [(th _ _ cap).2 h]
    exact (min_le_iff.mp le).resolve_right tall.not_ge
  · rintro ⟨ord,M,bound⟩
    refine ⟨firstRate K * max 0 M + bothCost 81,?_⟩
    filter_upwards [bound] with s le
    intro n _ E ι _ _ _ V a y adm narrow
    apply (cap_at ord (e s) adm narrow).trans
    refine (cost_upper Q _).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl ((min_le_left ..).trans le)) p.le) le_rfl

theorem compatible_first (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    {J : ColdPrice (ZMod Q.q)} (red : IsReduction (H.global i) Q.res J) :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C →
      ∀ (L : Filter (Scale Q.q sa)) [L.NeBot], L ≤ Scale.large Q.q sa →
      ∀ e : Scale Q.q sa → ℝ,
      (∃ T : ℝ, ∀ᶠ s in L, FirstBound Q s (H.restrict i) J C (e s) T) ↔
      ∃ M : ℝ, ∀ᶠ s in L, e s ≤ M := by
  obtain ⟨C₀,h⟩ := first_iff Q hq sa (H.restrict i) J
  exact ⟨C₀,fun C hc L _ hl e => (h C hc L hl e).trans (and_iff_right (of_reduction red))⟩

#print axioms first_iff
#print axioms compatible_first
end OrbArithmetic.Channel
