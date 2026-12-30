import GreenInsideEither
import GreenInsideRead
import GreenInsideAudit
import GreenInsideInner

/-! A sufficient scalar arithmetic statement for the sextic transfer.
At a shift the winner is allowed to depend on the shift. -/
noncomputable section
namespace GreenInsideRoute
open FieldTarget NumberField GreenInsideLayer GreenInsideRead PrimeHorn PrimeHorn.AllRanks
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Filter Real
open scoped Classical
local notation "K" => Discriminant23GaloisField

def Windows (P : PlaceChoices) (q b J : ℕ) (c lo hi L ℓ : ℝ) : Prop :=
  let m := b^J
  let T := log (Xval b m)
  ∀ t : ℝ, lo*T ≤ t → t+L ≤ hi*T →
    ∃ x, t ≤ x ∧ x+ℓ ≤ t+L ∧ ∀ u ∈ Set.Icc x (x+ℓ),
      3*(log q/6 + 6*((b:ℝ)/m)) ≤ score P (log q) (c*T) T ((log b/8)/2) u

theorem frequent (P : PlaceChoices) {q J : ℕ} (hq : 1 < q) (hJ : 100000 ≤ J)
    {c lo hi L ℓ : ℝ} (hc : 0 < c) (hl : 0 < lo) (hw : lo < hi)
    (hhi : hi*(2*J+100 : ℝ) ≤ 1/8) (hL : 0 < L) (he : 0 < ℓ)
    (win : ∃ᶠ t : ℕ in atTop, Windows P q (q^t) J c lo hi L ℓ) :
    ∃ sa : ScaleParams, ∃ᶠ t in atTop, GreenOffsetSmooth.witness K q sa t := by
  have : Nonempty (Layer inc) := Fintype.card_pos_iff.mp (by rw [count]; decide)
  obtain ⟨k,hk,good⟩ := GreenInsideEither.receive (fun g : Layer inc => g.val)
    (1 : Gal(K/ℚ)) hc hl hw hL he hq 6
  refine ⟨⟨J,hJ,k,hk⟩,?_⟩
  have hb := tendsto_pow_atTop_atTop_of_one_lt hq
  have hp : 0 < J := by omega
  have hm : Tendsto (fun t : ℕ => log (((q^t)^J : ℕ) : ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop hp.ne'))).comp hb
  refine (win.and_eventually (((OrbitSpread.scale_limit J).comp hb).eventually good |>.and
    ((hm.eventually (eventually_ge_atTop (1/k))).and (hb.eventually (eventually_ge_atTop 24))))).mono ?_
  rintro t ⟨wins,pass,hm',ht⟩
  let b := q^t
  let m := b^J
  let T := log (Xval b m)
  have bp : (23:ℝ) < b := by exact_mod_cast (show 23 < b by omega)
  have bp' : 0 < (b:ℝ) := by linarith
  have mp : 0 < (m:ℝ) := by unfold m; positivity
  have hb0 : 0 < log b := log_pos (by linarith)
  have hscale : T = (2*(J:ℝ)+100)*log b := by
    rw [show T = log (Xval b (b^J)) from rfl,Xval,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have hbuf : 100*log b ≤ T := by rw [hscale]; nlinarith
  have hbound : hi*T ≤ log b/8 := by
    rw [hscale,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hhi hb0.le]
  have mt : log m ≤ T := by
    rw [hscale,show m = b^J from rfl,Nat.cast_pow,log_pow]
    nlinarith
  have small : exp (-T) ≤ (b:ℝ)/m := by
    rw [← Real.le_log_iff_exp_le (div_pos bp' mp),log_div bp'.ne' mp.ne']
    linarith
  have late : log 23 < log b := log_lt_log (by norm_num) bp
  obtain ⟨g,H,hH,hsm⟩ := pass b m (log b/8) mt hm' hbound (by positivity)
    (by change 2*(log b/8) ≤ T; linarith) (by linarith) small rfl (by omega) (by
      intro t₀ ht₀ ht₁
      obtain ⟨x,hx,he',h⟩ := wins t₀ ht₀ ht₁
      refine ⟨x,hx,he',fun u hu => ?_⟩
      have hu' : u ≤ hi*T := (hu.2.trans he').trans ht₁
      have hz : log 23 < T-u-(log b/8)/2 := by linarith
      have hv : 3*(log q/6 + 6*((b:ℝ)/m)) ≤ score P (log q) (c*T) T ((log b/8)/2) u := h u hu
      rw [exact_score _ _ _ _ _ _ hz] at hv
      push_cast
      exact le_of_mul_le_mul_left hv (by norm_num : (0:ℝ)<3))
  exact ⟨g,H,hH,by rw [discriminant23_galois_field_finrank]; exact hsm⟩

def Supported (P : PlaceChoices) (q J t : ℕ) (κ : ℝ) : Prop :=
  let b := q^t
  ∀ s ∈ Set.Icc (0:ℝ) (log b),
    let u := log (Xval b (b^J)) - s
    GreenInsideTransfer.Test P κ (GreenInsideInner.width J) u ∧
    ∀ p ∈ GreenPrimeGram.indices (GreenWaveCell.s u ((1+GreenInsideInner.width J)*u)),
      |log p - log (Xval b (b^J)) + s| ≤ (log b/8)/2

def Supply (P : PlaceChoices) (q : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → (∀ J, ∀ᶠ t in atTop, Supported P q J t κ) →
    ∃ (J : ℕ) (c lo hi L ℓ : ℝ), 100000 ≤ J ∧ 0 < c ∧ 0 < lo ∧ lo < hi ∧
      hi*(2*J+100 : ℝ) ≤ 1/8 ∧ 0 < L ∧ 0 < ℓ ∧
      ∃ᶠ t : ℕ in atTop, Windows P q (q^t) J c lo hi L ℓ

theorem link (P : PlaceChoices) (Q : DigitPrime K) (h : Supply P Q.q) :
    GreenInsideTransfer.Link P Q := by
  rw [GreenInsideAudit.link_iff]
  intro bad
  obtain ⟨κ,hk,hk',hh⟩ := GreenInsideInner.forced P bad
  obtain ⟨J,c,lo,hi,L,ℓ,hJ,hc,hl,hw,hhi,hL,he,hwin⟩ :=
    h κ hk hk' (fun J => (hh J).mono fun _ ht => ht Q.q Q.prime_q.two_le)
  exact frequent P Q.prime_q.one_lt hJ hc hl hw hhi hL he hwin

#print axioms frequent
#print axioms link
end GreenInsideRoute
