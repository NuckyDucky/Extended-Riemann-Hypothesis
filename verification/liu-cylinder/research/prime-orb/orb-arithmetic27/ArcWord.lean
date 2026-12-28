import ArcSize
import ArcLow
import ArcRaw

/-! ## One finite high-gain display, uniform even as J increases and c falls
Adapted from OrbUniformWord, OrbFixedSource and their cited upstream sources. -/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open Clock Clock.Upgrade
open private walls from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
attribute [local instance] readKnowledge

def Uniform (Q : DigitPrime K) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (I : ℕ) (M : ℝ) (hm : 0 ≤ M) : Prop :=
  ∀ b : ℕ, ∀ᶠ z in horizon Q.q, let s := z.2
    ∀ r : ReadFrame, r.Good → ∃ (n : ℕ) (_ : NeZero n),
      WordReach (fixed b M hm) Q s H J I r n s.N

theorem variable_digits [FiniteRead]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (lo : CanLow Q H J) (seeds : HighSeeds SeedBank.splitZ Q H J) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), Uniform Q H J I M hm := by
  obtain ⟨B₁, bit⟩ := OrbitPads.bits K Q
  obtain ⟨B₂, job⟩ := OrbitJob.jobs AxisReflection.splitting K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C,A,ha,hC⟩ := seeds
  obtain ⟨M,hm,hM⟩ := fixed_loss Q ha
  let I := max L (D C)
  refine ⟨I,M,hm,fun b => ?_⟩
  filter_upwards [hL,hC,clock Q hq C (max B₁ B₂),low_width Q I,fits_fixed Q b hm]
    with z lows highs sz0 hlow hi s r hr
  obtain ⟨sz,large,_,_⟩ := sz0
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  let p := fixed b M hm
  have hF := hr.aperture_profile
  have usable : ∀ d : Digit s, ∀ᶠ n in atTop, Usable Q H J I p d r.F n := by
    intro d
    by_cases hd : d.low
    · filter_upwards [lows d _ hd hF] with n hn
      obtain ⟨E,_,_,ι,_,V,l,o,z,h⟩ := hn
      refine ⟨ordinary d,_,?_,E,inferInstance,inferInstance,ι,inferInstance,V,l,o,z,
        ordinary_digit hd (h.mono (le_max_left L (D C)))⟩
      unfold widthAt
      apply OrbitFits.advance d.lt
      change _ ≤ (s.N:ℝ) * Q.c + M
      linarith only [hlow d hd,hm]
    obtain ⟨pr,hpr⟩ := highs d hd
    filter_upwards [hpr _ hF] with n seed
    obtain ⟨E, _, _, V, o, seed⟩ := seed
    obtain ⟨bank, valid⟩ := seed.bank
    -- Choose clock parameters, instantiate the bit theorem.
    let w := sz.params valid.M_lower valid.M_upper
    have small : w.B ^ 500 ≤ s.b := by
      rw [show w.B = sz.B from rfl]
      exact sz.B_small
    obtain ⟨bits⟩ := bit w lb₁ rfl C s.b small s.b_le_m valid.M_upper
      E V n bank.X valid.card_X bank.x bank.Ux
      (fun a j e => (valid.width_x a j e).mono sz.width_le)
      valid.holds_x (walls valid)
    let batch : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
    obtain ⟨E',_,_,ι,_,V',l,o',z,h⟩ := upgrade batch (job w lb₂) d hd pr
      (width_nonneg Q (gap d+A)) hF seed.height seed.birth seed.standalone
    refine ⟨pr,_,?_,E',inferInstance,inferInstance,ι,inferInstance,V',l,o',z,
      h.mono (le_max_right L (D C))⟩
    unfold widthAt
    apply OrbitFits.advance d.lt
    change _ ≤ (s.N:ℝ) * Q.c + M
    have e := hM (gap d) (gap_one d)
    unfold gap at e ⊢
    unfold corrected
    linarith only [e]
  obtain ⟨n,hn,hdigits⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr usable)).exists
  let : NeZero n := ⟨hn.ne'⟩
  have full : ∀ j, s.m ≤ j → j ≤ s.N → WordReach p Q s H J I r n j := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => start_fixed p hi hr
    | succ j hlo ih =>
      intro hj
      obtain ⟨pr,w,fit,_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact WordReach.flex p (ih (Nat.le_of_lt hj)) fit hr digit
  exact ⟨n,inferInstance,full _ s.m_le_N le_rfl⟩

theorem uniform_word (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), Uniform Q H J I M hm := by
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct AxisReflection.splitting
  have hs : PulseSaturation := pulseSaturation probePropagation depthTransfer Probes.rulebook
  have lo := lows AxisMirror.mirror hc lowPropagation hs Q hq H J
  have hi := localize (raw hc AxisMirror.mirror hs Q hq H J) AxisReflection.splitting
  exact variable_digits Q hq H J lo hi

open FieldTarget.WordTrial (rate rate_lower)
lemma eventual_cover (Q : DigitPrime K) (I b : ℕ) {M : ℝ} (hm : 0 ≤ M) :
    ∀ᶠ z in horizon Q.q, let s := z.2
    outWidth (fixed b M hm) Q s.m ≤ s.m * Q.c + (↑(I+3:ℕ):ℝ) * √(log s.m) := by
  filter_upwards [(tendsto_sqrt_atTop.comp
    (tendsto_log_atTop.comp tm)).eventually
    (eventually_ge_atTop (overhead Q b))] with z hs s
  rw [out_fixed]
  exact add_le_add le_rfl (hs.trans (le_mul_of_one_le_left (sqrt_nonneg _)
    (by exact_mod_cast (show 1 ≤ I+3 by omega))))

theorem fixed_expensive (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ I : ℕ, ∀ B : ℝ, ∃ (M : ℝ) (hm : 0 ≤ M) (b : ℕ), 0 < b ∧
      ∀ᶠ z in horizon Q.q, let s := z.2
      let p := fixed (81*b) M hm
      ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
        (n : ℕ) (_ : NeZero n) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
        Admissible Q s (I+3) V a y ∧
        (∀ j l, WidthLE (y j l) (s.m * Q.c + overhead Q (81*b))) ∧
        allWords p Q s.m y ∧
        ∀ e : Signed.Packing 3 p.bits,
          B ≤ jointGain H J V a n (Signed.report e ∘ words p Q s.m y) := by
  obtain ⟨I,M,hm,h⟩ := uniform_word Q hq H J
  refine ⟨I,fun B => ?_⟩
  obtain ⟨b,hb,big⟩ := reserve_fixed Q I hm B
  refine ⟨M,hm,b,hb,?_⟩
  filter_upwards [h (81*b),eventual_cover Q I (81*b) hm] with z hs hy s
  let p := fixed (81*b) M hm
  obtain ⟨r,hr,hquota⟩ := placement p Q I s
  obtain ⟨n,_,E,_,_,ι,_,V,a,y,w,prog⟩ := hs r hr
  have block := of_progress p prog hr (C := I+3) le_rfl hy hquota
  obtain ⟨W,adm,narrow,rich,hx,hg⟩ := Block.realize p block (r := r) prog.has
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,W,_,_,adm,?_,rich,?_⟩
  · rw [← out_fixed Q (81*b) hm]
    exact narrow
  · exact fun e => (big r hr).trans (signed p hx hg e)

#print axioms variable_digits
#print axioms uniform_word
#print axioms fixed_expensive
end OrbArithmetic.Varying
