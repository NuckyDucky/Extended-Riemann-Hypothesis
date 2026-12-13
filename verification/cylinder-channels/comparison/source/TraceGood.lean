import TraceCut
import EightChannels

namespace CylinderBand.Twelve

open PrimeHorn Real MeasureTheory Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open scoped Classical
noncomputable section

theorem raw_trace_bound (P : PlaceChoices) (j : Fin 4)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    RawChannelBound P (j,2) ε := by
  let α := 1/2+ε
  have hα : 0 ≤ α := by dsimp [α]; positivity
  obtain ⟨K,hK,hpre⟩ := sampled_cut_bound P j hε hε'
  refine ⟨2*K+1, fun {T b x} hx hxb hbT s => ?_⟩
  rw [raw_channel_increment, abs_neg]
  have hne : (j,(2:Fin 3)) ≠ (0,0) := by
    intro he
    have := congrArg Prod.snd he
    change (2:Fin 3) = 0 at this
    omega
  rw [ite_eq_right hne]
  let v := rawChannelMark P (j,2)
  let D := 2*K*exp (α*b)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA (t : ℝ) (ht : t ∈ Icc x b) :
      |Order.ChannelAbel.increment (sample (cutoff T)) v s x t - 0*(exp t-exp x)| ≤ D := by
    have hlarge (u : ℝ) (hu : u ≤ b) : K*exp (α*u) ≤ K*exp (α*b) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hα)) hK
    rw [zero_mul, sub_zero, Order.ChannelAbel.increment]
    refine (abs_sub _ _).trans ((add_le_add
      ((hpre (hx.trans ht.1) (ht.2.trans hbT) true).trans (hlarge t ht.2))
      ((hpre hx (hxb.trans hbT) s).trans (hlarge x hxb))).trans_eq ?_)
    dsimp only [D]
    ring
  have hW := Order.ChannelAbel.weighted_transfer (sample (cutoff T)) v s hx hxb
    (by norm_num : |(0:ℝ)| ≤ 1) hD hA
  refine hW.trans ?_
  change (D+1)*exp (-x) ≤ (2*K+1)*exp (α*b-x)
  have hE : 1 ≤ exp (α*b) := one_le_exp (mul_nonneg hα (by linarith))
  rw [sub_eq_add_neg, exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  dsimp only [D]
  linarith

theorem all_twelve_raw (P : PlaceChoices) (k : Idx)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) : RawChannelBound P k ε := by
  by_cases hk : k.2 = 2
  · rw [show k = (k.1,2) from Prod.ext rfl hk]
    exact raw_trace_bound P _ hε hε'
  exact all_abelian_raw P k hk hε hε'

theorem four_trace_bound (P : PlaceChoices) {δ l : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/1000) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) ≤ exp (δ*T) := by
  have hsim : ∀ᶠ T : ℝ in atTop, ∀ j : Fin 4,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let z := Order.state P (cutoff T) 0 true b
      ∀ x ∈ Icc a b, ∀ s : Bool,
        exp x * (channel (sieveState P T a z s x) (j,2))^2 ≤ exp (δ/2*T) :=
    eventually_all.mpr fun j => sieve_channel_of_raw_bound P (j,2) hδ hδ' l
      (raw_trace_bound P j (by positivity) (by linarith))
  filter_upwards [hsim, geometry (l := l) hδ hδ',
    FieldTarget.PrimePairs.TertiaryWindow.linear_absorption 2 δ (by norm_num) hδ] with T hT hgeo hA
  let a := T-2*radius T δ
  let b := T+2*radius T δ+l
  let z := Order.state P (cutoff T) 0 true b
  obtain ⟨hT₁, hr, ha, hb⟩ := hgeo
  have hab : a < b := by dsimp [a,b]; linarith
  change (9/10:ℝ)*T ≤ a at ha
  change b ≤ (11/10:ℝ)*T at hb
  have hshort : 4*(b-a) ≤ exp (δ/2*T) := by linarith only [ha,hb,hA,hT₁]
  dsimp only
  rw [four_trace_sum P δ l T]
  calc
    _ ≤ ∑ _j : Fin 4, (b-a)*exp (δ/2*T) := by
      exact sum_le_sum fun j _ => optimalChannelEnergy_le_const P T hab z true (j,2) _
        (fun x hx => hT j x hx true)
    _ = 4*((b-a)*exp (δ/2*T)) := by simp
    _ ≤ exp (δ*T) := by
      have hm := mul_le_mul_of_nonneg_right hshort (exp_nonneg (δ/2*T))
      rw [← exp_add, show δ/2*T+δ/2*T=δ*T by ring] at hm
      linarith only [hm]

theorem cofinal_good_twelve (P : PlaceChoices) {δ B l : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T := by
  apply good_of_four P hδ hδ' hB hl
  intro t
  exact ((eventually_ge_atTop t).and (four_trace_bound P hδ hδ' hl)).exists

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.raw_trace_bound
#print axioms CylinderBand.Twelve.all_twelve_raw
#print axioms CylinderBand.Twelve.four_trace_bound
#print axioms CylinderBand.Twelve.cofinal_good_twelve
