import EnvelopeAngle
import EnvelopeSplit

/-! ## Weighted hidden values and the exact test threshold

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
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

variable {α ℓ x : ℝ}

def hidden (t : Low Q E) := log (fullCount t) - log (Nat.card (Set.range t.res))
def weighted (t : Low Q E) := hidden t / (1+t.h) * t.budget

variable [Finite E] [Nonempty E]

lemma hidden_nonneg (t : Low Q E) : 0 ≤ hidden t := by
  let g : Set.range t.x → Set.range t.res :=
    fun u => ⟨Q.res u.1, by obtain ⟨v,e,rfl⟩ := u;exact ⟨e,rfl⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨_,e,rfl⟩
    exact ⟨⟨_,e,rfl⟩,rfl⟩
  have hp : 0 < Nat.card (Set.range t.res) := Nat.card_pos
  exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.card_le_card_of_surjective g hg)))

lemma weighted_le (t : Low Q E) :
    weighted t ≤ Module.finrank ℚ K * log 3 * t.budget := by
  refine mul_le_mul_of_nonneg_right ?_ t.budget_nonneg
  apply (div_le_iff₀ (by linarith only [t.h_nonneg] : 0 < 1+t.h)).mpr
  have hp : 1 ≤ Nat.card (Set.range t.res) := Nat.card_pos
  exact (sub_le_self _ (log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ Nat.card (Set.range t.res)))).trans
    (full_bound t)

lemma partial_le (t : Low Q E) (ha : 0 ≤ α) (hl : 0 < ℓ) :
    partialFee α ℓ t ≤ α*ℓ/2 * weighted t := by
  have hp : 0 < 1+t.h := by linarith only [t.h_nonneg]
  have ht := mul_le_mul_of_nonneg_right (unit_bound t ha hl)
    (div_nonneg (hidden_nonneg t) hp.le)
  change widthAt α ℓ t * hidden t ≤ _
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
  · unfold weighted
    ring

open OrbArithmetic.Channel (saving)
variable {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A}
  {i : K →+* A} {J : ColdPrice (ZMod Q.q)} [IsGalois ℚ K]
  [NeZero n]
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable [Fintype ι]

theorem hidden_bound (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (hl : ℓ ∈ s.core.carrier)
    (f : E → X) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f + saving a / n ≤
      3*ℓ/8 * (∑ j, weighted (a j)) / n := by
  have lim : Tendsto (fun α : ℝ => α*ℓ/2 * (∑ j, weighted (a j)) / n)
      (𝓝[>] (3/4:ℝ)) (𝓝 (3*ℓ/8 * (∑ j, weighted (a j)) / n)) := by
    rw [show 3*ℓ/8 = (3/4)*ℓ/2 by ring]
    have ht : Tendsto (fun α : ℝ => α) (𝓝[>] (3/4:ℝ)) (𝓝 (3/4:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((((ht.mul_const ℓ).div_const 2).mul_const _).div_const _)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with α ha
  replace ha : 3/4 < α := ha
  refine (split pf red adm hl ha f hf).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => partial_le _ (by linarith) (s.core.pos_of_mem hl)

#print axioms hidden_nonneg
#print axioms weighted_le
#print axioms partial_le
#print axioms hidden_bound
end OrbArithmetic.Envelope
