import WidthAll

/-! ## The same carry supports every final report

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

attribute [local instance] readKnowledge
variable (U : Plan) (slots : ℕ)
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {C n : ℕ} {R : ℝ}


variable {E ι : Type} {y w : Fin n → E → 𝓞 K}
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
variable {D : ℕ} {r : ReadFrame}
open Activation Activation.Extraction
open private carryView from OrbThinCarry
open private admissible from WidthCarry

lemma final_price [Nonempty E] (p : Ticket U slots s H J D r s.N V a y w)
    (hm : R + fee U Q + s.N * log Q.q * r.F.mass ≤ wordQuota U r Q s D s.N)
    {X : Type} (g : (Fin n → Word U) → X) :
    n * (R + fee U Q) - debt U J r g ≤
      J.center ((display U slots s.m V a y g).read (residue Q s.N w) r.shares) -
        H.center (V.read (residue Q s.N w) r.shares) - charge a := by
    have hread := H.readCost_le V (residue Q s.N w) r.F
    rw [log_card_vec] at hread
    have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
        H.baseline G r.shares = J.baseline G r.shares := by
      intro G _ _
      rw [H.baseline_eq, J.baseline_eq]
    have hp := p.price g
    rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
    rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
    rw [ReadFrame.F] at hm
    have hcost := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
    linear_combination hcost + hread + hp

theorem realize [Nonempty E] [NeZero n] (p : Ticket U slots s H J D r s.N V a y w)
    (hr : r.Good) (hC : D+3 ≤ C)
    (hy : limit slots Q s.m ≤ s.m * Q.c + C * √(log s.m))
    (hm : R + fee U Q + s.N * log Q.q * r.F.mass ≤ wordQuota U r Q s D s.N) :
    ∃ W : View Plane (Shares (Fin 3) (residue Q s.N w)),
      Admissible Q s C W (fun i => (a i).comap Shares.base)
        (fun i => y i ∘ Shares.base) ∧
      (∀ i (z : Extended Q s w), WidthLE (y i z.base) (limit slots Q s.m)) ∧
      complete U slots Q s.m (E := Shares (Fin 3) (residue Q s.N w)) (fun i => y i ∘ Shares.base) ∧
      (∀ i u, u ∈ r.anchors → W.center.Has u (y i ∘ Shares.base)) ∧
      ∀ {X : Type} (g : (Fin n → Word U) → X),
        R - debt U J r g / n ≤
          jointGain H J W (fun i => (a i).comap Shares.base) n
            (g ∘ tuple U slots Q s.m (fun i => y i ∘ Shares.base)) := by
  have b := Radix.of_progress U slots (p.forget U slots) hr hC hy hm
  let f := r.shares
  have hx := p.has
  obtain ⟨c,hc⟩ := exists_carry U b.width
  refine ⟨carryView U V f c, admissible U slots b hc, fun i z => b.narrow i z.base, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨e,he⟩ := b.rich v
    obtain ⟨z,hz⟩ := Shares.base_surjective (ι := Fin 3) (x := residue Q s.N w) e
    exact ⟨z, fun i => by simpa [Function.comp_apply, hz] using he i⟩
  · intro i u hu
    have hclose : V.comap Shares.base ≤ (carryView U V f c).center :=
      (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
    exact fun _ _ h => hx i u hu (hclose h)
  have hH := (H.center_sup_le (V.read (residue Q s.N w) f) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  have w₀ := OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair 0 axis
  rw [dist_zero_left,norm_axis] at w₀
  have hH' : H.center (V.read (residue Q s.N w) f ⊔ View.copy axis c) ≤
      H.center (V.read (residue Q s.N w) f) + log (Nat.card (Fin n → Box U Q)) := by
    refine hH.trans_eq (congrArg (_ + ·) ?_)
    refine Eq.trans ?_ ((congrArg (· * log (Nat.card (Fin n → Box U Q))) w₀).trans (one_mul _))
    congr 2
    ext x
    simp
  rw [log_card_fin_fun] at hH'
  intro X g
  have hJ :
      J.center ((display U slots s.m V a y g).read (residue Q s.N w) f) ≤
        J.center (display U slots s.m (carryView U V f c) (fun i => (a i).comap Shares.base)
          (fun i => y i ∘ Shares.base) g) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  have hp := final_price U slots p hm g
  change n * (R + log (Nat.card (Box U Q))) - debt U J r g ≤ _ at hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [jointGain,le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne',charge_comap]
  unfold display at hJ hp
  unfold carryView at hJ ⊢
  unfold f at hJ hH' ⊢
  linear_combination hH' + hJ + hp

#print axioms final_price
#print axioms realize
end OrbArithmetic.Spectrum
