import OrbPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-!
## The receiver for any per-lane partition of the actual signals
The low residue comparison follows OpenAI math, Activation/Extraction/Final.lean,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Only the reduction at the digit prime occurs.
-/
namespace OrbArithmetic
open Filter Real Topology NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
set_option linter.concreteInstances false
variable {K L A β : Type} [Field K] [NumberField K] [Field A]
  {n : ℕ} {h τ a b : ℝ} [Finite L] [Nonempty L]

omit [Field A] in
/-- Only the equivalence relation on the output matters. The recoding works
even for a type of answers that is infinite. -/
lemma recode (x : L → A) (y : L → β) (hy : ∀ l l', x l = x l' → y l = y l') :
    ∃ f : A → ℕ, View.copy finalSite y = View.copy finalSite (f ∘ x) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Set.range y)
  let enc (l : L) := e ⟨y l, l, rfl⟩
  have eq (l l' : L) : enc l = enc l' ↔ y l = y l' := by
    simp only [enc,he.eq_iff]
    exact Subtype.ext_iff
  let f := enc ∘ Function.invFun x
  have hx (l : L) : f (x l) = enc l :=
    (eq _ _).mpr (hy _ l Function.apply_invFun_apply)
  refine ⟨f,?_⟩
  ext s l l'
  simp only [View.rel_copy,Function.comp_apply,hx,eq]

variable [Mask.Law] [Sensors.Law]

lemma lows_le
    {Q : DigitPrime K} {P : Pricing (𝓞 K) A} {J : ColdPrice (ZMod Q.q)}
    (h : IsReduction P Q.res J) (V : View Plane L)
    {ι : Type} [Fintype ι] (lows : ι → Low Q L) (S : Sensors (𝓞 K) L)
    (hc : ∀ i, S.Covers (lows i).x Q.q (lows i).v) :
    J.center (V.withLows lows) ≤ S.bar V P := by
  let P' := J.pricing.comp Q.res
  calc
    _ ≤ S.bar (V.withLows lows) P' := by
      refine ge_of_tendsto (Sensors.Law.tendsto ..) ?_
      exact barFilter_pos.mono fun _ ht => P'.center_le_maskPrice ht _ S.neg _
    _ ≤ S.bar V P' + ∑ _i : ι, 0 := by
      apply View.price_join_le_add (fun W => S.bar W P')
      intro W _ i
      have hr : Reach Q.q (lows i).v S.masks S.z (lows i).x := by
        filter_upwards [hc i] with s hs
        obtain ⟨n, t, ⟨k, hk, rfl⟩, ht⟩ := hs
        refine ⟨n, k, hk, fun p hp => ?_⟩
        simpa [Sensors.masks, hp] using ht
      obtain ⟨c, hc⟩ := Reach.copy hr (lows i).v_pos Q.res J S.neg W
      refine bar_error (c := c) (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..) ?_
      intro t ht
      rw [add_zero]
      exact hc t ht
    _ ≤ S.bar V P := by
      rw [Finset.sum_const_zero, add_zero]
      exact le_of_tendsto_of_tendsto (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..)
        (barFilter_pos.mono fun _ ht => h.maskPrice ht V S.neg _)

/-- Compare the price of the requested answer and the actual digit lows.
Each jet uses the full input box as an upper bound on its number of nodes. -/
theorem answer_price {Q : DigitPrime K} {H : ColdPrice A} {i : K →+* A}
    {J : ColdPrice (ZMod Q.q)} (hred : IsReduction (H.global i) Q.res J)
    (V : View Plane L) {ι : Type} [Fintype ι] (lows : ι → Low Q L)
    (z : Fin n → L → 𝓞 K) (out : Fin n → L → β)
    (hf : ∀ j l l', z j l = z j l' → out j l = out j l')
    (hz : ∀ j l, WidthLE (z j l) h)
    (T : Sensors (𝓞 K) L) (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ j, T.Covers (lows j).x Q.q (lows j).v)
    (hs : ∀ j, T.Has (z j) (broad ha hb))
    (hsize : (Nat.card (WidthBox K h):ℝ)*a ≤ exp (-τ)*b) :
    J.center (V.withLows lows ⊔ View.copy finalSite (fun l j => out j l)) ≤
      T.bar V (H.global i) + n*(1/50*exp (-τ)) := by
  classical
  let u (j : Fin n) := View.copy finalSite (out j)
  have hj : View.copy finalSite (fun l j => out j l) = View.join u := by
    ext
    simp [u,funext_iff]
    exact forall_comm
  rw [View.withLows_sup,hj]
  refine (lows_le hred _ lows T hl).trans ?_
  rw [show (n:ℝ) * (1/50*exp (-τ)) = ∑ _ : Fin n, (1/50*exp (-τ)) by simp]
  apply View.price_join_le_add (fun W => T.bar W (H.global i))
  intro W _ j
  have inj : Function.Injective (H.global i).map :=
    i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨f,e⟩ := recode ((H.global i).map ∘ z j) (out j) (fun l l' e => hf j l l' (inj e))
  change T.bar (W ⊔ View.copy finalSite (out j)) _ ≤ _
  rw [e]
  let _ := Fintype.ofFinite (WidthBox K h)
  let D : Finset A := Finset.univ.image (fun x : WidthBox K h => (H.global i).map x.val)
  have hd : (D.card:ℝ) ≤ Nat.card (WidthBox K h) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_univ (α := WidthBox K h)))
  exact copy_one T _ trivAV_le_one W (z j) ha hb (hs j) D (fun l =>
    Finset.mem_image.mpr ⟨⟨z j l,hz j l⟩, Finset.mem_univ _, rfl⟩) f
    (exp_pos _).le ((mul_le_mul_of_nonneg_right hd ha.le).trans hsize)

#print axioms recode
#print axioms lows_le
#print axioms answer_price
end OrbArithmetic
