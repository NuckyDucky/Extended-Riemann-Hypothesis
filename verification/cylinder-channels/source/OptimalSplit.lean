import TraceProjection
import MeanChannels

namespace CylinderBand.Twelve

open PrimeHorn Real MeasureTheory Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open scoped Classical

open private weightedSquare_split boundedChannel from OptimalChannels

noncomputable section

/-- The integrated power of a single channel. -/
def channelEnergy (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) (s : Bool) (k : Idx) : ℝ :=
  ∫ x in Icc a b, exp x * (channel (sieveState P T a z s x) k)^2

theorem channelEnergy_cut_eq (P : PlaceChoices) (T a b : ℝ) (z : Label → ℝ) (s : Bool) (k : Idx) :
    channelEnergy P T a b z s k = channelEnergy P T a b z true k := by
  cases s
  · apply integral_congr_ae
    filter_upwards [(sieveState_ae_cut P T a z).restrict (s := Icc a b)] with x hx
    rw [hx]
  · rfl

theorem channel_sieve_sub (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) (s : Bool)
    (x : ℝ) (k : Idx) :
    channel (sieveState P T a z s x) k =
      channel (sieveState P T a 0 s x) k - channel z k := by
  rw [show sieveState P T a z s x = fun i => sieveState P T a 0 s x i-z i from
    funext (sieveState_sub_offset P T a z s x), channel_sub]

/-- The same vector offset minimizes every integrated channel independently. -/
theorem channelEnergy_split (P : PlaceChoices) (T : ℝ) {a b : ℝ} (hab : a < b)
    (z : Label → ℝ) (s : Bool) (k : Idx) :
    channelEnergy P T a b z s k = channelEnergy P T a b (optimalOffset P T a b) true k +
      expMass a b * (channel z k - channel (optimalOffset P T a b) k)^2 := by
  rw [channelEnergy_cut_eq P T a b z s k]
  unfold channelEnergy
  simp_rw [channel_sieve_sub P T a z true, channel_sieve_sub P T a (optimalOffset P T a b) true]
  rw [channel_optimalOffset]
  exact weightedSquare_split hab (boundedChannel P T a b 0 true k) (channel z k)

theorem optimalChannelEnergy_le (P : PlaceChoices) (T : ℝ) {a b : ℝ} (hab : a < b)
    (z : Label → ℝ) (s : Bool) (k : Idx) :
    channelEnergy P T a b (optimalOffset P T a b) true k ≤ channelEnergy P T a b z s k := by
  rw [channelEnergy_split P T hab z s k]
  exact le_add_of_nonneg_right (mul_nonneg (expMass_pos hab).le (sq_nonneg _))

theorem optimalChannelEnergy_le_integral (P : PlaceChoices) (T : ℝ) {a b : ℝ} (hab : a < b)
    (z : Label → ℝ) (s : Bool) (k : Idx) (f : ℝ → ℝ) (hf : IntegrableOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, exp x * (channel (sieveState P T a z s x) k)^2 ≤ f x) :
    channelEnergy P T a b (optimalOffset P T a b) true k ≤ ∫ x in Icc a b, f x :=
  (optimalChannelEnergy_le P T hab z s k).trans
    (setIntegral_mono_on (channelPower_integrableOn P T a b z s k) hf measurableSet_Icc h)

theorem optimalChannelEnergy_le_const (P : PlaceChoices) (T : ℝ) {a b : ℝ} (hab : a < b)
    (z : Label → ℝ) (s : Bool) (k : Idx) (C : ℝ)
    (h : ∀ x ∈ Icc a b, exp x * (channel (sieveState P T a z s x) k)^2 ≤ C) :
    channelEnergy P T a b (optimalOffset P T a b) true k ≤ (b-a)*C := by
  have he := optimalChannelEnergy_le_integral P T hab z s k (fun _ => C)
    continuous_const.integrableOn_Icc h
  rwa [setIntegral_const, volume_real_Icc_of_le hab.le, smul_eq_mul] at he

theorem optimalEnergy_trace_add_columns (P : PlaceChoices) (T a b : ℝ) :
    optimalEnergy P T a b = (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) +
      (∑ j : Fin 4, channelEnergy P T a b (optimalOffset P T a b) true (j,0)) +
      ∑ j : Fin 4, channelEnergy P T a b (optimalOffset P T a b) true (j,1) := by
  have htotal : optimalEnergy P T a b =
      ∑ k : Idx, channelEnergy P T a b (optimalOffset P T a b) true k := by
    unfold optimalEnergy integratedPower totalPower channelEnergy
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun k _ => channelPower_integrableOn P T a b _ true k]
  have htrace : (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) =
      ∑ j : Fin 4, channelEnergy P T a b (optimalOffset P T a b) true (j,2) := by
    unfold tracePower channelEnergy
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => channelPower_integrableOn P T a b _ true (j,2)]
  rw [htotal, htrace, Fintype.sum_prod_type_right, Fin.sum_univ_three]
  ring

/-- The two nontrace columns admit pointwise bounds at a prescribed endpoint offset. -/
def NonTracePointwise (P : PlaceChoices) (δ l : ℝ) : Prop :=
  ∀ k : Idx, k.2 ≠ 2 → ∀ᶠ T : ℝ in atTop,
    let a := T-2*radius T δ
    let b := T+2*radius T δ+l
    let z := Order.state P (cutoff T) 0 true b
    ∀ x ∈ Icc a b, ∀ s : Bool,
      exp x * (channel (sieveState P T a z s x) k)^2 ≤ exp (δ/2*T)

theorem eventually_optimal_trace_split (P : PlaceChoices) {δ l : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/1000) (hl : 0 < l)
    (h : NonTracePointwise P δ l) :
    ∀ᶠ T : ℝ in atTop,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let I := ∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x
      I ≤ optimalEnergy P T a b ∧ optimalEnergy P T a b ≤ I + exp (δ*T) := by
  have hsim : ∀ᶠ T : ℝ in atTop, ∀ k : Idx, k.2 ≠ 2 →
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let z := Order.state P (cutoff T) 0 true b
      ∀ x ∈ Icc a b, ∀ s : Bool,
        exp x * (channel (sieveState P T a z s x) k)^2 ≤ exp (δ/2*T) := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k.2 = 2
    · exact Eventually.of_forall fun _ (hk' : k.2 ≠ 2) => (hk' hk).elim
    · exact (h k hk).mono fun _ hk' _ => hk'
  filter_upwards [hsim, geometry (l := l) hδ hδ',
    FieldTarget.PrimePairs.TertiaryWindow.linear_absorption 2 δ (by norm_num) hδ] with T hT hgeo hA
  let a := T-2*radius T δ
  let b := T+2*radius T δ+l
  let I := ∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x
  let z := Order.state P (cutoff T) 0 true b
  change I ≤ optimalEnergy P T a b ∧ optimalEnergy P T a b ≤ I + exp (δ*T)
  refine ⟨tracePower_integral_le_optimalEnergy P T a b, ?_⟩
  obtain ⟨hT₁, hr, ha, hb⟩ := hgeo
  have hab : a < b := by dsimp [a,b]; linarith
  have hc (j : Fin 3) (hj : j ≠ 2) :
      (∑ i : Fin 4, channelEnergy P T a b (optimalOffset P T a b) true (i,j)) ≤
        4*((b-a)*exp (δ/2*T)) := by
    calc
      _ ≤ ∑ _i : Fin 4, (b-a)*exp (δ/2*T) := by
        apply sum_le_sum
        intro i _
        exact optimalChannelEnergy_le_const P T hab z true (i,j) _ (fun x hx => hT (i,j) hj x hx true)
      _ = _ := by simp
  change (9/10:ℝ)*T ≤ a at ha
  change b ≤ (11/10:ℝ)*T at hb
  have hshort : 8*(b-a) ≤ exp (δ/2*T) := by linarith only [ha,hb,hA,hT₁]
  have hsmall : 8*((b-a)*exp (δ/2*T)) ≤ exp (δ*T) := by
    have hm := mul_le_mul_of_nonneg_right hshort (exp_nonneg (δ/2*T))
    rw [← exp_add, show δ/2*T+δ/2*T=δ*T by ring] at hm
    linarith only [hm]
  rw [optimalEnergy_trace_add_columns P T a b]
  change I + _ + _ ≤ _
  linarith only [hc 0 (by omega), hc 1 (by omega), hsmall]

/-- Cofinal integrated trace energy at rate exp(δT) suffices for the cylinder
estimate, when the two remaining columns satisfy the indicated pointwise bounds. -/
theorem cofinal_good_of_trace_energy (P : PlaceChoices) {δ B l : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l)
    (h : NonTracePointwise P δ l)
    (htrace : ∀ t : ℝ, ∃ T ≥ t,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) ≤ exp (δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T := by
  apply cofinal_optimalEnergy P hδ hδ' hB hl
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (eventually_optimal_trace_split P hδ hδ' hl h)
  let K := (2*B)/(3/4*l^2)/δ
  intro t
  obtain ⟨T, hT, hE⟩ := htrace (max (max t t₀) K)
  have hK := (le_max_right (max t t₀) K).trans hT
  have hsplit := ht₀ T ((le_max_right t t₀).trans ((le_max_left (max t t₀) K).trans hT))
  have hbudget : 2*B ≤ (3/4*l^2)*exp (δ*T) := by
    have hk : (2*B)/(3/4*l^2) ≤ δ*T := by
      simpa only [K, mul_comm T δ] using (div_le_iff₀ hδ).mp hK
    have he : δ*T ≤ exp (δ*T) := by linarith [add_one_le_exp (δ*T)]
    exact mul_comm (exp (δ*T)) (3/4*l^2) ▸ (div_le_iff₀ (by positivity)).mp (hk.trans he)
  refine ⟨T, (le_max_left t t₀).trans ((le_max_left (max t t₀) K).trans hT), ?_⟩
  have h₁ : optimalEnergy P T (T-2*radius T δ) (T+2*radius T δ+l) ≤ 2*exp (δ*T) :=
    hsplit.2.trans (by linarith only [hE])
  calc
    _ ≤ B*(2*exp (δ*T)) := mul_le_mul_of_nonneg_left h₁ hB.le
    _ = (2*B)*exp (δ*T) := by ring
    _ ≤ ((3/4*l^2)*exp (δ*T))*exp (δ*T) := mul_le_mul_of_nonneg_right hbudget (exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

end

end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.channelEnergy_cut_eq
#print axioms CylinderBand.Twelve.channel_sieve_sub
#print axioms CylinderBand.Twelve.channelEnergy_split
#print axioms CylinderBand.Twelve.optimalChannelEnergy_le
#print axioms CylinderBand.Twelve.optimalChannelEnergy_le_integral
#print axioms CylinderBand.Twelve.optimalChannelEnergy_le_const
#print axioms CylinderBand.Twelve.optimalEnergy_trace_add_columns
#print axioms CylinderBand.Twelve.eventually_optimal_trace_split
#print axioms CylinderBand.Twelve.cofinal_good_of_trace_energy
