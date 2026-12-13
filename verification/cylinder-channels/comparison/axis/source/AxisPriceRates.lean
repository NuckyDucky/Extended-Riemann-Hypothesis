/-
The arithmetic rescaling input is rescale in Price/Height/Arithmetic.lean
of OpenAI math (Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1).
A single application of the recursive cut followed by Radius suffices here.
-/
import AxisPriceCut
import AxisPriceRadius
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Arithmetic

/-!
# A finite price-gap inequality

Only the negative finite-place rates contribute to the loss. We prove
the comparison for one input tensor and one approximation, with no
hypothesis about any of their higher powers.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price (archEu archEu_neg archEu_smul archEu_nonneg)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height (rescale cost)
open NumberField Real Filter Topology

variable {K X : Type} [Field K] [NumberField K] [Finite X]
  {C : ColdPrice K} {S : Finset Plane} {L : Layout Plane X} {T Z : X → K}
  {r : Place K → ℝ} {μ ν h g θ : ℝ}

omit [NumberField K] in
private lemma expensive (hs : S.Nonempty) (hl : L.supp ⊆ S)
    (hp : C.val L T = ↑h) (hz : C.val L Z < ↑(h - fee S)) :
    ↑(h - fee S) ≤ C.val L (T-Z) := by
  suffices ↑(h - fee S) ≤ max (C.val L (T-Z)) (C.val L Z) from
    (le_max_iff.mp this).resolve_right hz.not_ge
  apply WithBot.le_of_add_le_add_right (z := ↑(fee S)) (by simp)
  rw [← WithBot.coe_add, sub_add_cancel, ← hp]
  have e := C.val_add_le hs hl (T-Z) Z
  rwa [sub_add_cancel] at e

private lemma large {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b < n * a :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop b

theorem cutoff_mean (bound : Radius C) (hs : S.Nonempty) (hl : L.supp ⊆ S)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hp : C.val L T = ↑h)
    (hg : 0 ≤ g) (hz : C.val L Z ≤ ↑(h-g))
    (hf : ∀ (v : FinPlace K) x, v.abv ((T-Z) x) ≤ exp (r (.fin v)))
    (ha : ∀ w, archEu w T ≤ exp (r (.inf w)))
    (hr : HasMean r μ) (hloss : HasMean (loss r) ν)
    (room : 2 * fee S < θ * g) : 0 ≤ μ + θ * ν := by
  by_contra! neg
  obtain ⟨D, hd⟩ := (Set.finite_range fun w =>
    max (archEu w (T-Z)) (archEu w Z) - r (.inf w)).bddAbove
  have hw (w) : max (archEu w (T-Z)) (archEu w Z) ≤ exp (r (.inf w) + D) :=
    le_trans (by linarith only [hd (Set.mem_range_self w)]) (add_one_le_exp _)
  let δ := (θ*g - 2 * fee S) / 2
  have pos : 0 < δ := half_pos (sub_pos.mpr room)
  obtain ⟨A, hA, good⟩ := bound S (D + log 2) δ pos
  obtain ⟨n, rad, pay, lift⟩ := (good.and ((large pos (fee S)).and
    (large (neg_pos.mpr neg) (cost K + A)))).exists
  obtain ⟨Y, _, R, V, U, data⟩ := stages hs hl hi hp hg hz hf ha hw n
  let k : ℝ := n * θ
  have cheap : C.val R (U k) ≤ ↑(n * h - fee S - n * δ) := by
    refine (data.cheap k).trans (WithBot.coe_le_coe.mpr ?_)
    unfold k δ
    unfold δ at pay
    linarith only [pay]
  have cut := expensive hs data.sites data.price (cheap.trans_lt
    (WithBot.coe_lt_coe.mpr (sub_lt_self _ ((fee_nonneg C hs).trans_lt pay))))
  have nz : V - U k ≠ 0 := fun e => by simp [e] at cut
  have hr' := ((hr.add (hloss.const_mul θ)).const_mul n).add (hasMean_arch A)
  obtain ⟨c, hc, integral, small⟩ := rescale nz hr' (by linarith only [lift]) (by
    intro v x
    simpa [Gauge.arch, k, mul_add, mul_assoc] using data.finite k v x)
  have inf (w : InfinitePlace K) : w c ≤ exp (-(n * r (.inf w) + A)) := by
    simpa [Gauge.arch, loss] using small w
  have real : n * h - fee S ≤ C.real R (c • (V - U k)) := by
    apply WithBot.coe_le_coe.mp
    refine le_trans ?_ (C.val_le_real _ _)
    rwa [smul_price C R hc]
  have price := rad R _ ((-c) • U k) data.sites (smul_ne_zero hc nz) integral
  have error (w) : archEu w (c • (V - U k) - (-c) • U k) ≤ exp (-A) := by
    rw [neg_smul, smul_sub, sub_neg_eq_add, sub_add_cancel, archEu_smul]
    refine (mul_le_mul (inf w) (data.arch w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  apply (price error ?_).not_ge
  · exact (price_le C R (-c) (U k)).trans (cheap.trans
      (WithBot.coe_le_coe.mpr (by linarith only [real])))
  intro w
  apply min_le_of_right_le
  rw [neg_smul, archEu_neg, archEu_smul]
  refine (mul_le_mul (inf w) (data.growth k w) (archEu_nonneg ..) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [hA]

/-- Exact tradeoff between price gap and the negative finite-place rates. -/
theorem rate_gap (bound : Radius C) (hs : S.Nonempty) (hl : L.supp ⊆ S)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hp : C.val L T = ↑h)
    (hg : 0 < g) (hz : C.val L Z ≤ ↑(h-g))
    (hf : ∀ (v : FinPlace K) x, v.abv ((T-Z) x) ≤ exp (r (.fin v)))
    (ha : ∀ w, archEu w T ≤ exp (r (.inf w)))
    (hr : HasMean r μ) (hloss : HasMean (loss r) ν) :
    0 ≤ g * μ + 2 * fee S * ν := by
  have hcont : Continuous (fun t => g * μ + (2 * fee S + t) * ν) := by fun_prop
  have lim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have gt : 2 * fee S < ((2 * fee S + t) / g) * g := by
    rw [div_mul_cancel₀ _ hg.ne']
    exact lt_add_of_pos_right _ ht
  have b := cutoff_mean bound hs hl hi hp hg.le hz hf ha hr hloss gt
  have m := mul_nonneg hg.le b
  rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hg.ne'] at m

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.cutoff_mean
#print axioms FieldTarget.AxisPrice.rate_gap
