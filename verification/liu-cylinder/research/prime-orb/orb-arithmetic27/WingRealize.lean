import WingStart
import WingSecant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Saturation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width

/-! ## Realization on the modified input cell

Adapted from Resonance/Integration.Realization, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Use the original tuning, power cost, label set and birth estimates. The accuracy argument applies to every precision above 1/B.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
attribute [local irreducible] OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.count OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.extent


section
/-!
### Realizing a pulse on the initial tensor

Bundle exactly the result of applying the integer pulse construction.
For pricing, pass to the pulse on the leading residues. We'll always
treat prices allowing copies of the second vector label `A` at an
arbitrary finite set `D`. High digits will take `D` empty; low digits
will take a singleton on the positive horizontal axis.

Verify that, with the mirror bound and the pulse saturation theorem,
we obtain both the birth (including the toll for those copies) and the
saturation estimates, for all sufficiently large lane counts.
-/

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

open Primes Birth Filter

variable {K : Type} [Field K]

/-! ## Realization -/

section

variable [NumberField K] (Q : DigitPrime K)

/-- A realization of the paired pulse extending the initial tensor. -/
structure Realization (p : Params Q.q) (n : ℕ) where
  T : State
  f : Hom (Entry.start p n) T
  born : Born f (n / p.B ^ 120)
  setup : Setup p T.view n (𝓞 K × 𝓞 K)
  ctrl : setup.ctrl = Initial.ctrl ∘ f
  input : setup.Y = fun l ↦ Initial.input Q l ∘ f
  fork : Fork p n T.E (𝓞 K × 𝓞 K)
  final : fork.Final setup
  narrow : Narrow (fork.raw setup.ctrl p.k) (p.k * Real.log p.B ^ 4)
  narrow_fst : BranchNarrow fork.fst (p.k * Real.log p.B ^ 4)
  narrow_snd : BranchNarrow fork.snd (p.k * Real.log p.B ^ 4)

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

/-- Paired integer output. -/
def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k

lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩

/-- Leading integer output, our digit observable. -/
def o : Sig n r.T.E (𝓞 K) :=
  lead r.out

/-- View with copies of the second vector label. -/
def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Entry.extra D).comap r.f

lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Entry.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]

variable (D : Finset Plane)

lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl

/-- Setup in the residue field, leading component. -/
def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)

lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp

/-- The mirror reveal of this reduced pulse is already defined over the
initial labels; consequently its price increment can be bounded from
below using the birth comparison. -/
lemma copy_b :
    View.copy !₂[-p.eta, 1] (Function.swap (r.reduced D).b) = (Entry.reveal p).comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl

variable {sa : ScaleParams} {s : Scale Q.q sa}

end Realization

/-- Eventually every digit admits a pulse realization for tuned
parameters, even for every lane count (price estimates not yet requested). -/
theorem realize (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [exists_tuned Q sa hq b] with s hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Entry.start p n) Initial.ctrl (Initial.input Q)
      (Entry.holds_ctrl p n) (Entry.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩

end

/-!
## Price estimates after realizing a pulse

See "Price of the low residues" and "The mirror estimate after splitting".
We leverage the small total birth error twice:

* the move from H to J and copying the A-vector costs (at least)
  its toll up to the birth error;
* the mirror reveal, over J and even after those copies, has high
  cost by the mirror bound, again allowing for birth error.
-/

open Reflection.Mirror

namespace Entry

/-! ### Before extensions, the prices are simple -/

variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ)
variable (J : ColdPrice (ZMod q))

open scoped Classical

private lemma copies {F : Type} [Field F] (P : ColdPrice F)
    {X : Type} [Finite X] (s : Finset Plane) :
    P.center (View.copies s (id : X → X)) = (Cell.hull s).width * Real.log (Nat.card X) := by
  rw [Price.center_copies, Cell.width_hull]

private lemma base_eq (H : ColdPrice K) :
    H.center (baseView q n p.Ssites p.inputs₀) = J.center (baseView q n p.Ssites p.inputs₀) := by
  change H.center ((View.copies _ id).prod (View.copies _ id)) =
    J.center ((View.copies _ id).prod (View.copies _ id))
  rw [Price.center_prod, Price.center_prod, copies, copies, copies, copies]

/-- Changing price and copying `A` on an extra set `D` increases
the price by exactly the corresponding toll. -/
private lemma cost_extra (H : ColdPrice K) (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D) = H.center (start p n).view + n * toll p D := by
  have hx : Cell.hull (p.inputs₀ ∪ D) = p.inputCell ⊔ Cell.hull D := by
    simp [Params.inputCell, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [start_extra]
  unfold start
  rw [Price.center_prod, Price.center_prod, copies, copies, hn, hx, base_eq p n J H]
  unfold toll Params.inputCell
  ring

/-- Increment for revealing the permuted vector in the initial
tensor with extra copies. -/
private lemma cost_reveal (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D ⊔ reveal p) - J.center ((start p n).view ⊔ extra D) =
    J.center (baseView q n p.Ssites p.inputs₀ ⊔ View.copy !₂[-p.eta, 1] permuted) -
      J.center (baseView q n p.Ssites p.inputs₀) := by
  rw [start_extra_reveal, start_extra, Price.center_prod, Price.center_prod,
    add_sub_add_right_eq_sub]

end Entry

namespace Realization

open Entry

variable [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable (r : Realization Q p n)
variable (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
variable (D : Finset Plane)

/-! ### Transfer through all extensions -/

private lemma birth :
    H.center r.T.view + n * Entry.toll p D ≤ J.center (r.star D) + n / p.B ^ 120 := by
  obtain ⟨_, hb⟩ := r.born.nominal
  have h := (hb.interval_more (extra D) J).1
  rw [cost_extra p n J H] at h
  unfold star
  linarith only [h, (hb.interval H).2]

private lemma reveal_lb :
    J.center (baseView Q.q n p.Ssites p.inputs₀ ⊔ View.copy !₂[-p.eta, 1] permuted) -
      J.center (baseView Q.q n p.Ssites p.inputs₀) - n / p.B ^ 120 ≤
    J.center (r.star D ⊔ View.copy !₂[-p.eta, 1] (Function.swap (r.reduced D).b)) -
      J.center (r.star D) := by
  rw [← cost_reveal p n J D, r.copy_b]
  obtain ⟨b, hb⟩ := r.born.nominal
  have h₁ : b ≤ J.center (r.star D ⊔ (reveal p).comap r.f) -
      J.center ((start p n).view ⊔ extra D ⊔ reveal p) := by
    rw [star, sup_assoc, sup_assoc]
    exact (hb.interval_more (extra D ⊔ reveal p) J).1
  have h₂ : J.center (r.star D) - J.center ((start p n).view ⊔ extra D) ≤ b + n / p.B ^ 120 :=
    (hb.interval_more (extra D) J).2
  linarith only [h₁, h₂]

private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring

/-- Charge and read estimate, uniform in the finite extra set and precision. -/
theorem success (hm : Reflection.Wing.Bound) (hs : PulseSaturation)
    (hsec : 1000 * (Q.q : ℝ) ^ 2 ≤ p.B) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n, ∀ D : Finset Plane,
      H.center r.T.view + n * Entry.toll p D ≤ J.center (r.star D) + n * p.B⁻¹ ∧
      ∀ {τ : ℝ}, p.B⁻¹ ≤ τ → τ ≤ 1 → ∀ {F : Profile}, OnWindow p F →
      n * (τ * (1/2) * Real.log Q.q - p.B⁻¹) ≤
        J.readCost (r.star D) (fun e i => Q.res (r.o i e)) (F.scale τ) := by
  filter_upwards [hm J.toPrice p.wingData] with n hn r D
  constructor
  · apply (r.birth H J D).trans
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))) (Nat.cast_nonneg _))
  · intro τ ht ht' F hf
    have hb : (r.reduced D).MirrorBudget J :=
      (mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (r.reveal_lb J D))
    exact hs hsec ht ht' (r.reduced_pulse D) hb hf

end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
end

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.realize
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread.Realization.success
