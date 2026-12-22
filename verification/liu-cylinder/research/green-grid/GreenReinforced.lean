import GreenInsideRoute
import GreenWordOrder
import GreenRunPeaks
import GreenWavePrice
import GreenAdaptiveTest
import GreenPhaseTransfer
import GreenReverseJoin

noncomputable section
namespace GreenReinforced
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWindowTensor GreenInkTensor
open SuperZetaResearch.LiuComparison GreenShift GreenShiftArea GreenShiftChoice
open GreenWaveCell GreenRankCarry GreenSignTurns GreenPrimeTest GreenWordOrder
open GreenWavePrice GreenFourierPrice GreenRunPeaks GreenInsideRoute
open MeasureTheory Filter Real NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.PrimePairs.RelativeSelector

structure Evidence (P : PlaceChoices) (u v B : ℝ) : Prop where
  large : B < area P u v
  tensor : 4*B*(B+|net u v|) < lorentz (outer (q u v) (q u v))
  gramLarge : 4*B*(B+|net u v|) + GreenWaveEnergy.energy (s u v)
    (h u v) (fun i => |X i|) < gram u v
  fresh : ∀ t > 0, (1-rho t)*B < I exactTraceReading u v t ∧
    (1-rho t)*B < I (fun x => -exactTraceReading x) u v t
  menus : ∀ S : Finset ℝ, (∀ t ∈ S, 0 < t) → R S < 1 → (1-R S)*B < Cmin S u v
  live : 2*(B-GreenLivePrice.allowance u v) < GreenCarryCriterion.turns P u v
  pair : ∀ {a b : ℕ} {σ : ℝ}, a ∈ s u v → b ∈ s u v → a < b →
    (∀ k ∈ Finset.Ico a b, orient k = σ) → orient (a-1) = -σ → orient b = -σ →
    C u v (a+1) * jump (paint P) a + C u v (b+1) * jump (paint P) b =
      2*((∑ k ∈ Finset.Ico a b, c u v k) - c u v a - c u v b)
  phase : ∀ t ≥ 0, B*rho t - GreenPhaseTransfer.E u v t < area P (u+t) (v+t)
  peaks : ∀ {ι : Type} (S : Finset ι) (i j : ι → ℕ) (w : ι → ℝ) {a b : ι → ℕ → ℝ},
    Cover S i j w u v a b → B < 4*(u+3) + (∑ e ∈ S, w e * |move (i e) (j e)|)/2
  wave : ∀ f : ℝ → ℝ, IntegrableOn f (Set.Icc u v) →
    IntegrableOn (fun x => (signal x - centered u v f x)^2) (Set.Icc u v) →
    J u v (centered u v f) ≤ B → 4*(B-J u v (centered u v f))^2 <
      (v-u)*∫ x in Set.Icc u v, (signal x - centered u v f x)^2
  join : ∀ y L M F : ℝ, u ≤ y → y ≤ v → area P u y ≤ L → area P y v ≤ M →
    0 ≤ F → L+M+F ≤ B → net u y * net y v < 0 ∧ F < |net u y| ∧ F < |net y v| ∧
      kk (outer (q u y) (q y v)) < -3*F^2
  adaptive : ∀ A U : ℕ → ℝ, (∑ i ∈ s u v, h u v i * (X i - A i)) = 0 →
    (∀ i ∈ s u v, 0 ≤ U i ∧ U i ≤ 1) →
    |(∑ i ∈ s u v, h u v i * X i * U i) - (∑ i ∈ s u v, h u v i * A i * U i)| ≤
      1/2 * ∑ i ∈ s u v, h u v i * |X i - A i|

theorem collect (P : PlaceChoices) {κ δ u : ℝ} (hu : 0 < u) (hd : 0 < δ)
    (ht : GreenInsideTransfer.Test P κ δ u) :
    Evidence P u ((1+δ)*u) (2*exp (κ*u)) := by
  let v := (1+δ)*u
  have hv : u < v := by unfold v; nlinarith
  have big : 2*exp (κ*u) < area P u v := by
    apply lt_of_lt_of_le _ (GreenInsideMean.band P hu.le hv.le).2
    rw [GreenInsideChoice.difference]
    exact mul_lt_mul_of_pos_left ht.1 (by norm_num)
  refine ⟨big,(GreenReverseBudget.tensor_test P hu.le hv.le (by positivity)).mp big,
    (GreenReverseBudget.gram_test P hu.le hv.le (by positivity)).mp big,
    fun _ hp => GreenReverseBudget.both_fresh P hu.le hv.le hp big,
    GreenReverseBudget.all_menus P hu.le hv.le big,
    GreenLivePrice.expensive P hu.le hv.le big,?_,?_,?_,?_,?_,?_⟩
  · intro a b σ
    exact GreenWordOrder.live_pair P u v
  · intro t ht'
    have hp := mul_lt_mul_of_pos_right big (rho_pos t)
    have hl := (abs_le.mp (GreenPhaseTransfer.transfer P hu.le hv.le ht')).1
    change 2*exp (κ*u)*rho t - GreenPhaseTransfer.E u v t < area P (u+t) (v+t)
    linarith only [hp,hl]
  · intro ι S i j w a b cover
    exact big.trans_le (GreenRunPeaks.bound S i j w P hu.le hv.le cover)
  · exact fun f hf hs => GreenWavePrice.reverse P hu.le hv f hf hs big
  · intro y L M F hy hz hl hr hf hsum
    exact GreenReverseJoin.localize P hu.le hy hz hl hr hf (hsum.trans_lt big)
  · exact fun A U => GreenAdaptiveTest.bound _ _ _ _ _ (fun i _ => h_nonneg u v i)

def Strong (P : PlaceChoices) (q J t : ℕ) (κ : ℝ) : Prop :=
  Supported P q J t κ ∧
  ∀ x ∈ Set.Icc (0:ℝ) (log (q^t : ℕ)),
    let b := q^t
    let u := log (Xval b (b^J)) - x
    Evidence P u ((1+GreenInsideInner.width J)*u) (2*exp (κ*u))

theorem strengthen (P : PlaceChoices) {q J t : ℕ} {κ : ℝ}
    (hb : 2 ≤ q^t) (hs : Supported P q J t κ) : Strong P q J t κ := by
  refine ⟨hs,?_⟩
  intro x hx b u
  refine collect P (u := u) (δ := GreenInsideInner.width J) ?_ ?_ (hs x hx).1
  · have hp : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
    have hb0 : (0:ℝ) < b := by linarith
    have hlog := log_pos hp
    have hx' : x ≤ log b := hx.2
    unfold u
    rw [Xval,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    linarith [show 0 ≤ (J:ℝ)*log b by positivity]
  · unfold GreenInsideInner.width
    positivity

def Supply (P : PlaceChoices) (q : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → (∀ J, ∀ᶠ t in atTop, Strong P q J t κ) →
    ∃ (J : ℕ) (c lo hi L ℓ : ℝ), 100000 ≤ J ∧ 0 < c ∧ 0 < lo ∧ lo < hi ∧
      hi*(2*J+100 : ℝ) ≤ 1/8 ∧ 0 < L ∧ 0 < ℓ ∧
      ∃ᶠ t : ℕ in atTop, Windows P q (q^t) J c lo hi L ℓ

theorem supply_iff (P : PlaceChoices) {q : ℕ} (hq : 1 < q) :
    Supply P q ↔ GreenInsideRoute.Supply P q := by
  constructor
  · intro H κ hk hk' h
    apply H κ hk hk'
    intro J
    filter_upwards [h J,(tendsto_pow_atTop_atTop_of_one_lt hq).eventually
      (eventually_ge_atTop 2)] with t ht hb
    exact strengthen P hb ht
  · intro H κ hk hk' h
    exact H κ hk hk' (fun J => (h J).mono fun _ ht => ht.1)

theorem link (P : PlaceChoices) (Q : DigitPrime Discriminant23GaloisField)
    (H : Supply P Q.q) : GreenInsideTransfer.Link P Q :=
  GreenInsideRoute.link P Q ((supply_iff P Q.prime_q.one_lt).mp H)

#print axioms collect
#print axioms strengthen
#print axioms supply_iff
#print axioms link
end GreenReinforced
