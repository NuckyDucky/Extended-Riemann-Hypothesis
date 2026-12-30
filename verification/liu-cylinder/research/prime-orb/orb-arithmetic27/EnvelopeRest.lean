import EnvelopeValues

/-! ## An extra copy only pays for the remaining distance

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

open OrbArithmetic.Channel (widthGain saving actual)
variable {α ℓ : ℝ}

lemma site_le (t : Low Q E) (ha : 0 ≤ α) (hl : 0 < ℓ) :
    Cell.seg (site α ℓ t) ≤ Cell.seg t.dest := by
  have hd : 0 ≤ depth α ℓ t :=
    le_min t.v_pos.le (div_nonneg (mul_nonneg ha hl.le) t.s_pos.le)
  let r := depth α ℓ t / t.v
  have h₁ : 0 ≤ r := div_nonneg hd t.v_pos.le
  have h₂ : r ≤ 1 := (div_le_one t.v_pos).mpr (min_le_left ..)
  rw [Cell.seg_le,← SetLike.mem_coe,Cell.coe_seg]
  refine ⟨1-r,r,sub_nonneg.mpr h₂,h₁,sub_add_cancel ..,?_⟩
  rw [smul_zero,zero_add,Low.dest,smul_smul,show r*t.v = depth α ℓ t from div_mul_cancel₀ _ t.v_pos.ne']
  rfl

def rest (α ℓ : ℝ) (t : Low Q E) :=
  (widthGain t - widthAt α ℓ t) * log (Nat.card (Set.range t.res))

lemma rest_bound [Nonempty E] (t : Low Q E) (ha : 0 ≤ α) (hl : 0 < ℓ) :
    rest α ℓ t ≤ (widthGain t - widthAt α ℓ t) * log Q.q := by
  apply mul_le_mul_of_nonneg_left
  · have ht := Nat.card_le_card_of_injective (Subtype.val : Set.range t.res → ZMod Q.q) Subtype.val_injective
    rw [Nat.card_zmod] at ht
    have hu : 0 < Nat.card (Set.range t.res) := Nat.card_pos
    exact log_le_log (by positivity) (by exact_mod_cast ht)
  exact sub_nonneg.mpr (sub_le_sub
    (Cell.width_mono (sup_le_sup le_rfl (site_le t ha hl))) le_rfl)

variable [Fintype ι] [Finite E] [Nonempty E] {J : ColdPrice (ZMod Q.q)}

lemma remainder (ha : 0 ≤ α) (hl : 0 < ℓ)
    (hold : ∀ j, V.center.HoldsOn (a j).cell (a j).x)
    (made : ∀ j, V.center.Has (site α ℓ (a j)) (a j).x) :
    J.center (V.withLows a) ≤ J.center V + ∑ j, rest α ℓ (a j) := by
  let R (j : ι) := (a j).cell ⊔ Cell.seg (site α ℓ (a j))
  have held (j) : V.center.HoldsOn (R j) (a j).res := by
    apply View.holdsOn_sup_iff.mpr
    exact ⟨(hold j).map Q.res,View.holdsOn_seg_iff.mpr ((made j).holds.map Q.res)⟩
  let c : ∀ j, E → Set.range (a j).res := fun j => Set.rangeFactorization (a j).res
  have eq : ∀ j, View.copies {(a j).dest} (c j) = View.copy (a j).dest (a j).res := by
    intro j
    rw [View.copies_singleton]
    ext t x y
    rw [View.rel_copy,View.rel_copy]
    exact imp_congr_right fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have h := J.center_reveal_many V c R (fun j => {(a j).dest})
    (fun j => (held j).of_fiber fun _ _ e => Subtype.ext e)
  simp only [eq,Cell.hull_singleton] at h
  refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
  have e : R j ⊔ Cell.seg (a j).dest = (a j).cell ⊔ Cell.seg (a j).dest := by
    unfold R
    rw [sup_assoc,sup_eq_right.mpr (site_le _ ha hl)]
  rw [e,rest,widthGain,widthAt, sub_sub_sub_cancel_right]

#print axioms site_le
#print axioms rest_bound
#print axioms remainder
end OrbArithmetic.Envelope
