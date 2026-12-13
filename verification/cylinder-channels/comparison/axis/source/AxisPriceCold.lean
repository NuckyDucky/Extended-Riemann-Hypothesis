/-
Uses OpenAI math (Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1). The two cases in
soft_profile follow the direct sum computation in Price/HeightProfile.lean.
The extension step uses the lower price laws in Schanuel/TensorPrice/Basic.lean.
-/
import AxisPriceRadius
import AxisPriceRelay
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Native plane prices

Only the price over K has to be homogeneous. An arbitrary extension to
complex tensors suffices for tightness, the direct sum law, and integer
relay bounds. There is no minimization on complex extensions here.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Flat Schanuel.TensorPrice Schanuel.Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis hiding Price

noncomputable section

variable {K X I : Type} [Field K] [Finite X] [Fintype I]
  {p : Price K Plane} {e : K →+* ℂ} {v : Profile}

/-- Agreement only on the given field. -/
def Agrees (p : Price K Plane) (e : K →+* ℂ) (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
    v.ρ L (e ∘ T) = p.ρ (Raw.of L T).obj

theorem tight_extension [Laws] (metric : p.d = dist) (e : K →+* ℂ) :
    ∃ v : Profile, v.Tight ∧ Agrees p e v := by
  obtain ⟨q, ext⟩ := Laws.lift e p
  obtain ⟨v, hv⟩ := Laws.profile q
  have h : Agrees p e v := by
    intro X _ _ L T
    rw [hv]
    change q.ρ (Obj.base e (Raw.of L T).obj) = _
    by_cases hz : (Raw.of L T).obj = 0
    · rw [hz, map_zero, q.ρ_zero, p.ρ_zero]
    have hn := (Obj.base_eq_zero e _).not.mpr hz
    rw [q.ρ_of hn, p.ρ_of hz, ext]
  refine ⟨v, ?_, h⟩
  intro a b
  have wire_eq : e ∘ wire (Fin 2) K = wire (Fin 2) ℂ := by
    ext
    simp [wire]
  have t := h (Layout.wire a b (Fin 2)) (wire _ K)
  rw [wire_eq, v.wire_eq, show bits (Fin 2) = 1 by norm_num [bits], mul_one,
    p.ρ_of (Raw.edge_ne K a b (Fin 2))] at t
  apply (Real.rpow_right_inj (by norm_num : (0:ℝ) < 2) (by norm_num)).mp
  rw [t, ← metric]
  rfl

private lemma exp_scale {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

private lemma soft_profile [Nonempty X] (v : Profile)
    {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    logBot (v.ρ L (∑ i, T i)) = soft (v.overhead s) (fun i => logBot (v.ρ L (T i))) := by
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scale (inv_pos.mpr hw), expBot_logBot (v.nonneg ..)] using
      v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [v.zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => logBot (v.ρ L (T i))) (Finset.mem_univ i))
    apply logBot_mono (v.nonneg ..)
    simpa [← hw] using hi
  · refine Finset.sup_le fun i _ => logBot_mono (v.nonneg ..) ?_
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

private lemma scalar (p : Price K Plane) (L : Layout Plane X) (c : K) (T : X → K) :
    p.ρ (Raw.of L (c • T)).obj ≤ p.ρ (Raw.of L T).obj := by
  apply p.ρ_res
  apply Obj.res_obj.mpr
  rw [show c • T = (fun i => T i * c) from funext fun _ => mul_comm ..]
  exact Layout.res_mul _ (L.pure_const _)

private lemma price_log (p : Price K Plane) (L : Layout Plane X) {T : X → K}
    (ht : T ≠ 0) :
    logBot (p.ρ (Raw.of L T).obj) = ↑(p (Raw.of L T).obj * Real.log 2) := by
  rw [p.ρ_of (Raw.obj_ne.mpr ht), Real.rpow_def_of_pos (by norm_num), logBot_exp, mul_comm]

private def nativePrice (hom : Homog p) (tight : v.Tight) (eq : Agrees p e v) :
    ColdPrice K where
  val L T := logBot (p.ρ (Raw.of L T).obj)
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | ht
    · have zz : (Raw.of L (0 : X → K)).obj = 0 := Raw.obj_zero.mpr rfl
      simp [zz]
    rw [price_log p L ht]
    exact iff_of_false WithBot.coe_ne_bot ht
  val_tmul := by
    intro X Y _ _ L M T U
    change logBot (p.ρ ((Raw.of L T).obj * (Raw.of M U).obj)) = _
    rw [p.ρ_mul, logBot_mul]
  val_smul := by
    intro X _ L c T
    rcases eq_or_ne c 0 with rfl | hc
    · have zz : (Raw.of L (0 : X → K)).obj = 0 := Raw.obj_zero.mpr rfl
      simp [zz]
    rw [trivAV_eq_one hc, logBot_one, zero_add]
    apply congrArg logBot
    refine (scalar p L c T).antisymm ?_
    simpa [inv_smul_smul₀ hc] using scalar p L c⁻¹ (c • T)
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    exact logBot_mono (p.nonneg_ρ _) (p.ρ_res (Obj.res_obj.mpr
      ((L.res_iff M ..).mpr ⟨f, hf, h⟩)))
  width_nonneg s _ := by rw [← tight.overhead]; exact v.overhead_nn _
  width_singleton x := by rw [← tight.overhead, v.overhead_subsingleton (by simp)]
  direct := by
    intro X I _ _ s L T hs hL hT
    rcases isEmpty_or_nonempty X with hX | hX
    · have zz (t : X → K) : (Raw.of L t).obj = 0 := Raw.obj_zero.mpr (Subsingleton.elim ..)
      simp [zz]
    have sum : e ∘ (∑ i, T i) = ∑ i, e ∘ T i := funext (by simp)
    simp only [← tight.overhead, ← eq L, sum]
    apply soft_profile v hs hL
    intro a ha i j x y g hx hy
    exact hT a ha i j x y g (by simpa using hx) (by simpa using hy)
  hom := by
    intro X _ L T a ha
    rcases eq_or_ne T 0 with rfl | ht
    · have zz (M : Layout Plane X) : (Raw.of M (0 : X → K)).obj = 0 := Raw.obj_zero.mpr rfl
      simp [zz]
    rw [price_log _ _ ht, price_log _ _ ht, scaleBot_coe]
    rw [WithBot.coe_eq_coe]
    change p.pull (a • ·) (Raw.of L T).obj * Real.log 2 = _
    rw [hom a ha.le, mul_assoc]

/-- A homogeneous metric price suffices, without conic estimates on
arbitrary complex coefficient arrays. -/
theorem convert [Laws] (metric : p.d = dist) (hom : Homog p) (e : K →+* ℂ) :
    ∃ C : ColdPrice K, Matches p C ∧ IntegerTP C := by
  obtain ⟨v, tight, eq⟩ := tight_extension metric e
  let C := nativePrice hom tight eq
  refine ⟨C, ?_, ?_⟩
  · intro X _ L T ht
    apply WithBot.coe_eq_coe.mp
    rw [← C.val_eq_real _ ht]
    exact price_log _ _ ht
  · intro X _ L z r tp
    rcases isEmpty_or_nonempty X with hX | hX
    · rw [show (fun x => (z x : K)) = 0 from Subsingleton.elim .., C.val_zero]
      exact bot_le
    change logBot (p.ρ (Raw.of L (fun x => (z x : K))).obj) ≤ _
    rw [← expBot_le_expBot, expBot_logBot (p.nonneg_ρ _), ← eq, expBot_coe,
      mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      show e ∘ (fun x => (z x : K)) = (fun x => (z x : ℂ)) from funext fun _ => map_intCast _ _]
    exact tight.good.tp tp

end
end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.Agrees
#print axioms FieldTarget.AxisPrice.tight_extension
#print axioms FieldTarget.AxisPrice.convert
