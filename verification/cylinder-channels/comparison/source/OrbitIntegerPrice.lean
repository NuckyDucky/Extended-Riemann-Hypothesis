/-
The thermal relay and upgrade proofs adapt OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0,
OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Relay.lean
and Price/Envelope/Close.lean. The geometric relays are those of
OAI/NumberTheory/Transcendence/Tensor/Flat/Upgrade.lean.
-/
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade

/-!
# Product formula from an integer tensor bound

The relay proof uses price domination only on kernels with rational
integer coefficients. Even this check can be made on the restriction
of the cold price to ℚ. The archimedean hypothesis stays over the
number field and concerns the very same price.

The independent input still needed is LocalInput. For comparison,
Price/HeightProfile.lean, Price.Height.exists_of_heightObstruction,
gives ArchOnly and tpUpper from the tensor height obstruction. The
bridge of_upper below shows how those hypotheses imply our test.
-/
namespace FieldTarget.OrbitIntegerPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

/-- The TP bound is tested only on integer coefficient arrays. -/
def IntegerTP {F : Type} [Field F] (H : ColdPrice F) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (z : X → ℤ) (r : ℝ),
    TP L (fun x => (z x : ℂ)) r →
      H.val L (fun x => (z x : F)) ≤ ↑(r * Real.log 2)

theorem restrict_iff {F A : Type} [Field F] [Field A] (H : ColdPrice A)
    (i : F →+* A) : IntegerTP (H.restrict i) ↔ IntegerTP H := by
  have he {X : Type} [Finite X] (L : Layout Plane X) (z : X → ℤ) :
      (H.restrict i).val L (fun x => (z x : F)) = H.val L (fun x => (z x : A)) := by
    rw [ColdPrice.restrict_val,
      show i ∘ (fun x => (z x : F)) = (fun x => (z x : A)) from
        funext fun _ => map_intCast _ _]
  constructor
  · intro h X _ L z r hz
    rw [← he L z]
    exact h L z r hz
  · intro h X _ L z r hz
    rw [he L z]
    exact h L z r hz

theorem of_upper {F : Subfield ℂ} {H : ColdPrice F} (h : H.tpUpper) : IntegerTP H := by
  intro X _ L z r hz
  apply h
  rw [show F.subtype ∘ (fun x => (z x : F)) = (fun x => (z x : ℂ)) from
    funext fun _ => map_intCast _ _]
  exact hz

/-- A local price for every finite field extension in ℂ containing i.
Only the restriction to ℚ must meet the integer test. -/
def LocalInput : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, Price.Height.ArchOnly H ∧ IntegerTP (H.restrict (algebraMap ℚ F))

section Relay
open OAI.NumberTheory.Transcendence.Tensor.Flat
open OAI.NumberTheory.Transcendence.Tensor.Flat.Cap

variable {K : Subfield ℂ} {H : ColdPrice K} {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}

private lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- A complex tensor is defined over K with given price (in bits). -/
private def Priced (p : FlexPrice Plane v) (A : Reso) (x : ℝ) : Prop :=
  ∃ T : A.X → K, (∀ i, K.subtype (T i) = A.T i) ∧ p.val A.L T = ↑(x * Real.log 2)

variable {A B : Reso} {x y : ℝ}

private lemma Priced.mul (h : Priced p A x) (g : Priced p B y) :
    Priced p (A.mul B) (x + y) := by
  obtain ⟨T, ht, hx⟩ := h
  obtain ⟨U, hu, hy⟩ := g
  unfold Reso.mul
  refine ⟨tmul T U, fun i => ?_, ?_⟩
  · simp only [tmul_apply, map_mul, ht, hu]
  · dsimp only
    rw [p.val_tmul, hx, hy, add_mul, WithBot.coe_add]

private lemma Priced.pow (h : Priced p A x) (n : ℕ) : Priced p (A.pow n) (x * n) := by
  obtain ⟨T, ht, hx⟩ := h
  refine ⟨tpow T n, fun i => ?_, ?_⟩
  · change (Fin n → A.X) at i
    change K.subtype (tpow T n i) = tpow A.T n i
    simp only [tpow_apply, map_prod, ht]
  · change p.val (A.L.pow n) _ = _
    rw [p.val_tpow, hx, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_comm x (n : ℝ), mul_assoc]

private lemma relay_le (htp : IntegerTP H) (hp : BelowCost H p)
    (ha : Priced p A x) (hb : Priced p B y)
    {r b : ℝ} (h : A.Gives B r b) : y ≤ x + r := by
  obtain ⟨T, ht, hx⟩ := ha
  obtain ⟨U, hu, hy⟩ := hb
  obtain ⟨R⟩ := h
  choose f hf using fun i => (show ∃ n : ℤ, (n : ℂ) = R.k i from R.int i)
  let k := fun i => (f i : K)
  have hk (i) : K.subtype (k i) = R.k i := (map_intCast _ _).trans (hf i)
  have hk_le : p.val (A.L.prod B.L) k ≤ ↑(r * Real.log 2) := by
    have hi (i) : v (k i) ≤ 1 := p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)
    refine (upper hp _ hi).trans (htp (A.L.prod B.L) f r ?_)
    rw [show (fun i => (f i : ℂ)) = R.k from funext hf]
    exact R.budget
  rw [← mul_le_mul_iff_left₀ log_two, add_mul, ← WithBot.coe_le_coe,
    WithBot.coe_add, ← hx, ← hy]
  refine le_trans ?_ (add_le_add le_rfl hk_le)
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract A.L (fun z => (z.2, z.2, z.1)) (fun _ => 1)
    (fun _ _ _ e => ⟨e.2, e.2, e.1⟩) (Layout.pure_const ..) (by simp) (fun y => ?_)
  apply K.subtype.injective
  simp only [mul_one, tmul_apply, map_sum, map_mul, ht, hk, hu, R.send]

variable (I : Type) [Fintype I] [Nonempty I] {s t : Finset Plane}

private def price (p : FlexPrice Plane v) (s : Finset Plane) : ℝ :=
  p.real (sh s I) (shared s I K) / Real.log 2

private lemma price_val (p : FlexPrice Plane v) (s : Finset Plane) :
    p.val (sh s I) (shared s I K) = ↑(price I p s * Real.log 2) := by
  rw [price, div_mul_cancel₀ _ log_two.ne']
  apply p.val_eq_real _ (Function.ne_iff.mpr ⟨(fun _ => Classical.arbitrary I), ?_⟩)
  simp [shared]

private lemma label_priced (p : FlexPrice Plane v) (s : Finset Plane) :
    Priced p (label s I) (price I p s) :=
  ⟨_, fun i => by simp [label, shared, apply_ite K.subtype], price_val I p s⟩

omit [Nonempty I] in
private lemma bits_mul : bits I * Real.log 2 = Real.log (Fintype.card I) := by
  rw [bits_eq, Real.logb, div_mul_cancel₀ _ log_two.ne']

private lemma edge_priced (hw : WireTight H p) (a b : Plane) :
    Priced p (edge a b I) (dist a b * bits I) := by
  refine ⟨wire I K, fun i => ?_, ?_⟩
  · simp [edge, wire, apply_ite K.subtype]
  · unfold edge
    dsimp only
    rw [hw, val_wire, mul_assoc, bits_mul, Nat.card_eq_fintype_card]

private def slack (p : FlexPrice Plane v) (s : Finset Plane) :=
  width s * bits I - price I p s

variable (htp : IntegerTP H) (hp : BelowCost H p) (hw : WireTight H p)
include htp hp hw

-- Along a step, the cap relay cost (up to ε per copy) is
-- the nominal increase in label price plus the wire price.
-- Since the output wire price is attained, the actual
-- increase in label price can then be bounded by the nominal one.
private lemma slack_chain {k : ℕ} (h : Chain s t k) :
    slack I p s ≤ slack I p t := by
  induction h with
  | refl => exact le_rfl
  | @cons s t _ a b _ _ step _ ih =>
    apply le_trans _ ih
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨n, hn, relay⟩ := ((Filter.eventually_gt_atTop 0).and (step.relay I he)).exists
    have hb := relay_le htp hp ((label_priced I p s).pow n)
      (((label_priced I p t).pow n).mul ((edge_priced I hw a b).pow n)) relay
    rw [← add_mul, ← add_mul, mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at hb
    unfold slack
    linear_combination hb - bits I * step.exact_gain

/-- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) := by
  change _ ≤ p.val (sh s I) _
  rw [price_val, ← bits_mul, ← mul_assoc, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two]
  change width s * bits I ≤ price I p s
  -- Grow s to u including two sufficiently far opposite points.
  -- Dropping to a wire between those points shows slack at u is small.
  suffices slack I p s ≤ 0 from sub_nonpos.mp this
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hu⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  change width u ≤ _ at hu
  have c₁ : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c₂ : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    intro x hx
    rw [norm_neg]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    exact (hz x hx).le
  refine (slack_chain I htp hp hw c₁).trans ((slack_chain I htp hp hw c₂).trans ?_)
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Reso.Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have hl := relay_le htp hp (label_priced I p u) (edge_priced I hw (-z) z) drop
  unfold slack
  linarith only [mul_le_mul_of_nonneg_right hu hb, hl, he, hm]

end Relay

section Thermal

variable {K : Subfield ℂ}

/-- Wire-tight admissible prices have the full direct sum law. -/
private def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : IntegerTP H)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

private def samples (C : Setting K) (htp : IntegerTP C.H)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

/-- Product formula from height and integer TP upper bound. -/
theorem thermalize (H : ColdPrice K) (height : H.height) (htp : IntegerTP H) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨samples C htp p hw, hp⟩

end Thermal

/-- The finite-place height inequality comes from the archimedean
obstruction. The estimates on kernels come from the rational restriction. -/
theorem local_product (h : LocalInput) : Price.LocalProductFormula := by
  intro F _ hi
  obtain ⟨H, ha, hz⟩ := h F hi
  exact ⟨H, thermalize H (Price.Height.archOnly_height ha)
    ((restrict_iff H (algebraMap ℚ F)).mp hz)⟩

/-- At a specified embedding, obtain exactly the product formula
premise of OrbitPrices.bounded. -/
theorem at_embedding (h : LocalInput) {K A : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A) :
    ∃ H : ColdPrice A, H.ProductFormulaAt i := by
  obtain ⟨H, hH⟩ := Price.LocalProductFormula.global (A := A) (local_product h)
  exact ⟨H, hH i⟩

end
end FieldTarget.OrbitIntegerPrice

#print axioms FieldTarget.OrbitIntegerPrice.IntegerTP
#print axioms FieldTarget.OrbitIntegerPrice.restrict_iff
#print axioms FieldTarget.OrbitIntegerPrice.of_upper
#print axioms FieldTarget.OrbitIntegerPrice.LocalInput
#print axioms FieldTarget.OrbitIntegerPrice.le_shared
#print axioms FieldTarget.OrbitIntegerPrice.thermalize
#print axioms FieldTarget.OrbitIntegerPrice.local_product
#print axioms FieldTarget.OrbitIntegerPrice.at_embedding
