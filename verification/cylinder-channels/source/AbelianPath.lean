import AbelianIncrement
import TraceProjection

namespace CylinderBand.Twelve

open PrimeHorn Real Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open AlpogeSuperZeta FieldTarget.PrimePairs
open scoped Classical
noncomputable section

def rawChannelMark (P : PlaceChoices) (k : Idx) (p : ℕ) : ℝ :=
  M (ix (paintAt P p)) k * log p

theorem raw_channel_state (P : PlaceChoices) (N : ℕ) (z : Label → ℝ) (s : Bool)
    (x : ℝ) (k : Idx) :
    channel (Order.state P N z s x) k =
      (∑ p ∈ Order.cut (sample N) s x, ChannelAbel.weight p * rawChannelMark P k p) -
      (if k = (0,0) then x else 0) - channel z k := by
  let S := Order.cut (sample N) s x
  let q (i : Label) := ∑ p ∈ S, classWeight P i.1 i.2 p
  have hpick (i : Label) (hi : i ∈ labels) (p : ℕ) :
      classWeight P i.1 i.2 p = primeFactor p * pick i (paintAt P p) := by
    rw [← weight_match P hi]
    unfold lane pick
    split_ifs <;> ring
  have hq : channel q k =
      channel (fun i => ∑ p ∈ S, primeFactor p * pick i (paintAt P p)) k := by
    unfold channel
    refine sum_congr rfl fun i hi => ?_
    rw [show q i = ∑ p ∈ S, primeFactor p * pick i (paintAt P p) from
      sum_congr rfl fun p _ => hpick i hi p]
  have hsum (u : ℕ → Label → ℝ) :
      channel (fun i => ∑ p ∈ S, u p i) k = ∑ p ∈ S, channel (u p) k := by
    unfold channel
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  change channel (fun i => q i - x/24 - z i) k = _
  rw [channel_sub, centered, hq, hsum]
  congr 2
  refine sum_congr rfl fun p hp => ?_
  have hmem := paint_mem P (sample_unit N p (Finset.mem_filter.mp hp).1)
  have hs : channel (fun i => primeFactor p * pick i (paintAt P p)) k =
      primeFactor p * channel (fun i => pick i (paintAt P p)) k := by
    unfold channel
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs, channel_pick _ hmem]
  unfold primeFactor ChannelAbel.weight rawChannelMark
  ring

theorem raw_channel_increment (P : PlaceChoices) (N : ℕ) (s : Bool) (x b : ℝ) (k : Idx) :
    channel (Order.state P N (Order.state P N 0 true b) s x) k =
      -(ChannelAbel.increment (sample N)
        (fun p => ChannelAbel.weight p * rawChannelMark P k p) s x b -
          (if k = (0,0) then (1:ℝ) else 0)*(b-x)) := by
  rw [raw_channel_state, raw_channel_state]
  have hzero : channel (0 : Label → ℝ) k = 0 := by simp [channel]
  rw [hzero, sub_zero]
  unfold ChannelAbel.increment
  split_ifs <;> ring

/-- Pointwise estimate for a raw channel with its offset fixed by the right cut. -/
def RawChannelBound (P : PlaceChoices) (k : Idx) (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ {T b x : ℝ}, 1 ≤ x → x ≤ b → b ≤ 2*T → ∀ s : Bool,
    |channel (Order.state P (cutoff T) (Order.state P (cutoff T) 0 true b) s x) k| ≤
      C*exp ((1/2+ε)*b-x)

theorem raw_abelian_channel_bound (hDir : DirichletLZerosOnLine) (P : PlaceChoices) (k : Idx)
    (hrow : ∃ χ : DirichletCharacter ℂ 276, (χ = 1 ↔ k = (0,0)) ∧
      ∀ (P : PlaceChoices) (N p : ℕ), p ∈ sample N →
        ((signAxis k.1 * M (ix (paintAt P p)) k : ℝ) : ℂ) = χ (p : ZMod 276))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1/2) :
    RawChannelBound P k ε := by
  obtain ⟨χ, hχ, hrow⟩ := hrow
  have he : |signAxis k.1| = 1 := by unfold signAxis; split <;> norm_num
  have he₁ : χ = 1 → signAxis k.1 = 1 := by
    intro h
    rw [hχ.mp h]
    have h03 : (0 : Fin 4) ≠ 3 := by
      intro h
      have he := congrArg Fin.val h
      change (0:ℕ) = 3 at he
      omega
    exact ite_eq_right h03
  have hv (N p : ℕ) (hp : p ∈ sample N) :
      ((signAxis k.1 * rawChannelMark P k p : ℝ) : ℂ) = χ (p : ZMod 276) * (log p : ℂ) := by
    rw [rawChannelMark, ← mul_assoc, Complex.ofReal_mul, hrow P N p hp]
  obtain ⟨C, _, hC⟩ := dirichlet_weighted_increment hDir χ (signAxis k.1) he he₁
    (rawChannelMark P k) hv hε hε₁
  refine ⟨C, fun {T b x} hx hxb hb s => ?_⟩
  rw [raw_channel_increment, abs_neg]
  simpa only [hχ] using hC hx hxb hb s

theorem abelian_path_exponent {δ T l x : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hT : 0 ≤ T) (hr : 0 ≤ radius T δ) (hl : 16*|l|/δ ≤ T)
    (hx : T-2*radius T δ ≤ x) :
    2*(1/2+δ/100)*(T+2*radius T δ+l)-x ≤ δ/4*T := by
  let q := 1/2+δ/100
  let r := radius T δ
  have hq₀ : 0 ≤ 2*q := by dsimp only [q]; positivity
  have hq₁ : 2*q ≤ 2 := by dsimp only [q]; linarith only [hd']
  have hrl : r ≤ δ*T/2000 := by
    dsimp only [r, radius]
    nlinarith only [mul_nonneg (sq_nonneg δ) hT]
  have hll : 16*|l| ≤ δ*T := by
    have h := (div_le_iff₀ hd).mp hl
    linarith only [h, show T*δ = δ*T by ring]
  have hmul₁ := mul_le_mul_of_nonneg_left (le_abs_self l) hq₀
  have hmul₂ := mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ 2*r+|l| by positivity)
  change 2*q*(T+2*r+l)-x ≤ δ/4*T
  change T-2*r ≤ x at hx
  calc
    _ = T + (δ/50)*T + 2*q*(2*r+l) - x := by dsimp only [q]; ring
    _ ≤ T + (δ/50)*T + 2*q*(2*r+|l|) - x := by
      linarith only [hmul₁, show 2*q*(2*r+|l|) - 2*q*(2*r+l) =
        2*q*|l| - 2*q*l by ring]
    _ ≤ _ := by
      linarith only [hmul₂, hrl, hll, hx, mul_nonneg hd.le hT]

theorem sieve_channel_of_raw_bound (P : PlaceChoices) (k : Idx)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000) (l : ℝ)
    (h : RawChannelBound P k (δ/100)) :
    ∀ᶠ T : ℝ in atTop,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let z := Order.state P (cutoff T) 0 true b
      ∀ x ∈ Icc a b, ∀ s : Bool,
        exp x * (channel (sieveState P T a z s x) k)^2 ≤ exp (δ/2*T) := by
  obtain ⟨C, hc⟩ := h
  let K := max C 0
  let A := 2*K^2 + 1152
  filter_upwards [Order.geometry (l := l) hd hd', eventual_unit, eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (16*|l|/δ), eventually_ge_atTop (4*A/δ)] with T hgeom htail hT₂ hl hTa
  obtain ⟨hT, hr, ha, hb⟩ := hgeom
  dsimp only
  intro x hx s
  let a := T-2*radius T δ
  let b := T+2*radius T δ+l
  let z := Order.state P (cutoff T) 0 true b
  let u := channel (Order.state P (cutoff T) z s x) k
  let v := channel (errorVec P T a x s) k
  let q := 1/2 + δ/100
  have ht : 0 ≤ T := by linarith only [hT]
  have hx₀ : 1 ≤ x := by linarith only [ha, hx.1, hT₂]
  have hxb : x ≤ b := hx.2
  have hbT : b ≤ 2*T := by linarith only [hb, ht]
  have hu : |u| ≤ K*exp (q*b-x) :=
    (hc hx₀ hxb hbT s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_nonneg _))
  let E := exp (δ/4*T)
  have hE : 1 ≤ E := one_le_exp (mul_nonneg (by positivity) ht)
  have hA : A ≤ E := by
    change A ≤ exp (δ/4*T)
    have htA := (div_le_iff₀ hd).mp hTa
    linarith only [htA, add_one_le_exp (δ/4*T), show T*δ = δ*T by ring]
  have hpow : exp x * u^2 ≤ K^2 * E := by
    have hsq : u^2 ≤ (K*exp (q*b-x))^2 :=
      calc
        _ = |u|^2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have ht := mul_le_mul_of_nonneg_left hsq (exp_nonneg x)
    have heq : exp x * (K*exp (q*b-x))^2 = K^2 * exp (2*q*b-x) := by
      rw [mul_pow, pow_two (exp _), ← exp_add, mul_left_comm (exp x), ← exp_add]
      congr 2
      ring
    rw [heq] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (abelian_path_exponent hd hd' (by linarith only [hT]) hr hl hx.1))
      (sq_nonneg _))
  have hv₁ : v^2 ≤ 24 * norm2 (errorVec P T a x s) := by
    rw [← parseval]
    exact single_le_sum (fun j _ => sq_nonneg (channel (errorVec P T a x s) j)) (mem_univ k)
  have hv₂ := mul_le_mul_of_nonneg_left hv₁ (exp_nonneg x)
  have hv₃ := vector_sq P ht ha (hxb.trans hb) s
  have hv : exp x * v^2 ≤ 576 := by
    change exp x * v^2 ≤ _ at hv₂
    change exp x * norm2 (errorVec P T a x s) ≤ _ at hv₃
    rw [mul_left_comm (exp x)] at hv₂
    linarith only [hv₂, hv₃, htail]
  have hstate : channel (sieveState P T a z s x) k = u+v := by
    unfold sieveState u v channel
    simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  have hs : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith only [sq_nonneg (u-v)]
  have hs' := mul_le_mul_of_nonneg_left hs (exp_nonneg x)
  change exp x * (channel (sieveState P T a z s x) k)^2 ≤ _
  rw [hstate]
  calc
    _ ≤ 2*(K^2*E+576) := by linarith only [hs', hpow, hv]
    _ ≤ A*E := by dsimp only [A]; linarith only [hE]
    _ ≤ E*E := mul_le_mul_of_nonneg_right hA (zero_le_one.trans hE)
    _ = _ := by dsimp only [E]; rw [← exp_add]; congr 1; ring

theorem abelian_sieve_channel (hDir : DirichletLZerosOnLine) (P : PlaceChoices) (k : Idx)
    (hrow : ∃ χ : DirichletCharacter ℂ 276, (χ = 1 ↔ k = (0,0)) ∧
      ∀ (P : PlaceChoices) (N p : ℕ), p ∈ sample N →
        ((signAxis k.1 * M (ix (paintAt P p)) k : ℝ) : ℂ) = χ (p : ZMod 276))
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000) (l : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let z := Order.state P (cutoff T) 0 true b
      ∀ x ∈ Icc a b, ∀ s : Bool,
        exp x * (channel (sieveState P T a z s x) k)^2 ≤ exp (δ/2*T) :=
  sieve_channel_of_raw_bound P k hd hd' l
    (raw_abelian_channel_bound hDir P k hrow (by positivity) (by linarith only [hd']))

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.raw_channel_state
#print axioms CylinderBand.Twelve.raw_channel_increment
#print axioms CylinderBand.Twelve.raw_abelian_channel_bound
#print axioms CylinderBand.Twelve.abelian_path_exponent
#print axioms CylinderBand.Twelve.sieve_channel_of_raw_bound
#print axioms CylinderBand.Twelve.abelian_sieve_channel
