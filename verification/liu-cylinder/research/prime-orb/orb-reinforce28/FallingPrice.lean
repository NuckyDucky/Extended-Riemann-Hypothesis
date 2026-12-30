import OrbActive

/-! ## Reprice the same batch on narrower windows

A pointwise restriction has to be made twice, at the selected center
and on the input to the tag. The same physical batch survives every
comparison. The tag and window APIs come from OpenAI math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. The comparison
under a second lowering follows the local Level.shifted argument.
-/
noncomputable section
namespace OrbArithmetic.Level
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} {U h r x y : ℝ}

lemma restrict_gain {z : L → 𝓞 K} {w : Tent} {a b c d u : ℝ}
    (g : Gains S V z w a b c) (ha : a ≤ d) (hb : u ≤ b) :
    Gains S V z w d u c := by
  obtain ⟨ε,ep,δ,dp,proof⟩ := g
  have keep := Icc_subset_Icc ha hb
  refine ⟨ε,ep,δ,dp,?_⟩
  intro s hs
  obtain ⟨D,p,sum,good⟩ := proof s (keep hs)
  refine ⟨D,p,sum,fun v hv => ⟨(good v hv).1,?_⟩⟩
  apply Bose.VTag.mono (good v hv).2
  exact fun _ h P hP near => h P (keep hP) near

variable [Sensors.Law] [Finite L] [Nonempty L]

theorem moving (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 1 ≤ r) {peak : ℝ} (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    {d u a : T.I → ℝ} (gain : ∀ j, Gains S V (T.z j) (T.tent j) (a j) (u j) (h+r))
    (hx : 0 ≤ x) (hy : x ≤ y) (le : ∀ j, a j ≤ d j)
    (window : ∀ j, ((T.tent j).lower x).Window (d j) (u j) peak) :
    level S T V H i x - level S T V H i y ≤
      (y-x)*(U+4*Real.exp (-(r-1))*∑ j, 1/d j) := by
  have cost := lower_price (T := T.lower (fun _ => x)) (d := d) (u := u)
    heat hPF old hU hh hr hp (sub_nonneg.mpr hy) hw window
    (fun j => restrict_gain (gains_at (gain j) hx) (le j) le_rfl)
  refine le_trans (sub_le_sub_left ?_ _) cost
  apply S.bar_append_mono
  intro j
  refine .inr ⟨_,(T.lower (fun _ => y)).has j,fun t => le_max_of_le_left ?_⟩
  change (((T.tent j).lower x).lower (y-x)).W t ≤ ((T.tent j).lower y).W t
  simp only [Tent.W_lower,max_eq_left hx,max_eq_left (hx.trans hy),
    max_eq_left (sub_nonneg.mpr hy)]
  linarith

#print axioms restrict_gain
#print axioms moving
end OrbArithmetic.Level
