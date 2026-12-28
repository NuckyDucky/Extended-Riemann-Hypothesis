import ResidualKey

/-! ## The price of the answers left inside one observation class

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

variable [Finite E] [Nonempty E] {M : ℕ}

lemma no_extra (J : ColdPrice (ZMod Q.q)) (f : E → X)
    (hf : V.center.Holds finalSite f) :
    J.center (V ⊔ View.copy finalSite f) ≤ J.center V := by
  let r := Set.rangeFactorization f
  have hr : V.center.Holds finalSite r :=
    hf.of_fiber fun _ _ h => Subtype.ext h
  have h := J.center_reveal_width V r (Cell.seg finalSite) {finalSite}
    (View.holdsOn_seg_iff.mpr hr)
  rw [View.copies_singleton,Cell.hull_singleton,sup_idem,sub_self,zero_mul,add_zero] at h
  exact (J.center_mono (sup_le_sup_left (show View.copy finalSite f ≤ View.copy finalSite r from
    fun _ _ _ x hx => congrArg Subtype.val (x hx)) V)).trans h

omit [Finite E] [Nonempty E] in
lemma augment (V : View Plane E) (c : E → X) :
    (V ⊔ View.copy finalSite c).center.Holds finalSite c :=
  View.Has.holds fun _ _ h => h.1.2 rfl

theorem copy (J : ColdPrice (ZMod Q.q)) (f : E → X) (g : E → Y)
    (hg : V.center.Holds finalSite g) (bound : ∀ b, Nat.card (fibre g f b) ≤ M) :
    J.center (V ⊔ View.copy finalSite f) ≤ J.center V + log M / 100 := by
  obtain ⟨c,ok⟩ := encode g f bound
  let W := V ⊔ View.copy finalSite c
  have hf : W.center.Holds finalSite f :=
    (hg.mono (View.center_mono le_sup_left)).combine (augment V c) ok
  have : Nonempty (Fin M) := ⟨c (Classical.ofNonempty)⟩
  have h := copy_bound (J:=J) (V:=V) (id : Fin M → Fin M) c
  rw [Set.range_id,Nat.card_univ,Nat.card_fin,Function.id_comp] at h
  exact (J.center_mono (show V ⊔ View.copy finalSite f ≤ W ⊔ View.copy finalSite f from
    sup_le_sup le_sup_left le_rfl)).trans ((no_extra J f hf).trans h)

variable [Fintype ι] {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {B D : ℝ}

theorem gain (red : IsReduction (H.global i) Q.res J) (low : LowOK V n a B D)
    (f : E → X) (bound : ∀ b, Nat.card (fibre (key (V.withLows a)) f b) ≤ M) :
    jointGain (H.restrict i) J V a n f ≤ log M / n / 100 := by
  have c := copy J f _ (held _) bound
  have b := base red low
  unfold jointGain
  rw [div_right_comm (log _) (n:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination c + b

theorem after (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (f : E → X) (p : E → T)
    (bound : ∀ b, Nat.card (fibre (key (V.withLows a ⊔ View.copy finalSite p)) f b) ≤ M) :
    jointGain G J V a n f - jointGain G J V a n p ≤ log M / n / 100 := by
  have c := copy J f _ (held _) bound
  have b := J.center_mono (show V.withLows a ⊔ View.copy finalSite f ≤
    (V.withLows a ⊔ View.copy finalSite p) ⊔ View.copy finalSite f from
    sup_le_sup le_sup_left le_rfl)
  unfold jointGain
  rw [div_right_comm (log _) (n:ℝ),← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination c + b

#print axioms no_extra
#print axioms copy
#print axioms gain
#print axioms after
end OrbArithmetic.Residual
