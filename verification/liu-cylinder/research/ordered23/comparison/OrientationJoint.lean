import MirrorChain
import AxisMirror
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Mirror
/- Transfer a lower bound from OpenAI's mirror to a different label space.
The numerical reserve follows OpenAI math Resonance/Integration/Realization,
mirror_error (Apache-2.0). See UPSTREAM-LICENSE.txt and HiddenMap.md. -/
noncomputable section
namespace Mirror23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
open Real MeasureTheory
open scoped Classical RealInnerProductSpace

variable {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q))


open Reflection.Mirror Filter
set_option maxRecDepth 8192

/-- The test labels may be chosen inside a larger experiment. The cost
of their enlarged initial view must be bounded on the *whole* experiment. -/
theorem compare {X D F : Type} [Finite X] (W : View Plane X)
    (z : X → D) (a : E → F) (f : X → E) {δ : ℝ}
    (pre : J.center V ≤ J.center W + δ)
    (base_ok : W ≤ (stage V a).comap f)
    (out_ok : ((stage V a).comap f).center.Holds tip z) :
    J.center (stage W z) - J.center W - δ ≤
      J.center (stage V a) - J.center V := by
  have upper : J.center (stage W z) ≤ J.center (stage V a) := by
    exact ((J.center_mono (sup_le_sup base_ok (le_refl (View.copy tip z)))).trans_eq
      (J.center_sup_copy out_ok)).trans (J.center_comap_le _ _)
  linarith only [pre,upper]

/-- An independent auxiliary view can be arbitrarily expensive if
the same view is retained after the reveal. -/
theorem with_aux {X D F Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (W : View Plane X) (U : View Plane Y)
    (z : X → D) (a : E → F) (f : X × Y → E) {δ : ℝ}
    (pre : J.center V ≤ J.center W + J.center U + δ)
    (base_ok : W.prod U ≤ (stage V a).comap f)
    (out_ok : ((stage V a).comap f).center.Holds tip (z ∘ Prod.fst)) :
    J.center (stage W z) - J.center W - δ ≤
      J.center (stage V a) - J.center V := by
  rw [← J.center_prod] at pre
  have g := compare J (W.prod U) _ a f pre base_ok out_ok
  have split : stage (W.prod U) (z ∘ Prod.fst) = (stage W z).prod U := by
    apply View.ext
    intro t e b
    simp only [stage,View.rel_sup,View.rel_prod,View.rel_copy,Function.comp_apply]
    tauto
  rw [split,J.center_prod,J.center_prod] at g
  linarith only [g]

abbrev Labels (q n : ℕ) := (Fin n → ZMod q) × Equiv.Perm (Fin n)
abbrev bench (p : Params q) (n : ℕ) := baseView q n p.Ssites p.Kinsites

/-- This sufficient test does not postulate MirrorBudget. -/
theorem sufficient (p : Params q) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type} [Finite E] [Nonempty E]
      {V : View Plane E} (s : Setup p V n (ZMod q))
      {Y : Type} [Finite Y] [Nonempty Y] (U : View Plane Y) (f : Labels q n × Y → E),
      J.center V ≤ J.center (bench p n) + J.center U + n / p.B^120 →
      (bench p n).prod U ≤ (stage V (output s)).comap f →
      ((stage V (output s)).comap f).center.Holds tip (permuted ∘ Prod.fst) →
      s.MirrorBudget J := by
  filter_upwards [FieldTarget.AxisMirror.mirror J.toPrice p.mirrorData] with n h
  intro E _ _ V s Y _ _ U f pre ok dec
  have lower : n * (log q * (coneIntegral - 5 / p.T)) ≤
      J.center (stage (bench p n) permuted) - J.center (bench p n) := h
  have g := with_aux J (bench p n) U permuted (output s) f pre ok dec
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast (Fact.out : q.Prime).pos : (0 : ℝ) < q)
  have r : (Real.log q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  apply le_trans _ g
  calc
    _ ≤ n * (Real.log q * coneIntegral - (Real.log q * 5 + 1) / p.T) := by gcongr
    _ = n * (log q * (coneIntegral - 5 / p.T)) - n / p.B^120 := by unfold Params.T; ring
    _ ≤ _ := sub_le_sub lower le_rfl
#print axioms with_aux
#print axioms compare
#print axioms sufficient
end Mirror23
