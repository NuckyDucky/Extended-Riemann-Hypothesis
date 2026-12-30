import GreenMixDual
import GreenMixRound
import GreenMixCell

namespace GreenMix
open FieldTarget GreenWaveCell GreenFieldEnergy GreenTower Filter Finset Real
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (S : Finset (Over K)) (hne : S.Nonempty)

private theorem slack {k k' a D : ℝ} (hk : 0 < k) (hkk : k < k')
    (ha : 1 ≤ a) (hd : 0 ≤ D) (hbig : (2+D)/(k'-k) ≤ a) :
    2*exp (k*a)+D ≤ exp (k'*(a+1)) := by
  have hx : 2+D ≤ exp ((k'-k)*a) := by
    have he := (div_le_iff₀ (sub_pos.mpr hkk)).mp hbig
    linarith [Real.add_one_le_exp ((k'-k)*a)]
  have he : 1 ≤ exp (k*a) := one_le_exp (mul_nonneg hk.le (by linarith))
  calc
    _ ≤ (2+D)*exp (k*a) := by nlinarith
    _ ≤ exp ((k'-k)*a) * exp (k*a) := mul_le_mul_of_nonneg_right hx (exp_pos _).le
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith

include hne in
theorem subset {k R : ℝ} (hk : 0 < k) (_hr : 1 < R)
    (H : ∃ k' R' : ℝ, k < k' ∧ 1 < R' ∧ R' < R ∧ ∀ᶠ a : ℝ in atTop,
      ∀ l : Over K → ℝ, (∀ E ∈ S, 0 ≤ l E) → (∑ E ∈ S, l E) = 1 →
        Real.exp (k'*a) < pos (fun i => ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M i)
          a (R'*a)) :
    ∀ᶠ a : ℝ in atTop, ∃ T ⊆ s a (R*a),
      (∀ i ∈ T, a ≤ Real.log (i:ℝ) ∧ Real.log ((i+1:ℕ):ℝ) ≤ R*a) ∧
      ∀ E ∈ S, 2*Real.exp (k*a) < ∑ i ∈ T, h a (R*a) i * centeredSplitPrimeCellScore E.M i := by
  obtain ⟨k',R',hkk,hR',hRR,H⟩ := H
  choose c hc hcell using fun E : Over K => bounded_cell E.M
  let C := ∑ E ∈ S, c E
  have hC : 0 ≤ C := sum_nonneg fun E _ => hc E
  let D := (S.card:ℝ)*C
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hC
  have shift : Tendsto (fun a : ℝ => a+1) atTop atTop :=
    tendsto_atTop_mono (fun a => le_add_of_nonneg_right zero_le_one) tendsto_id
  filter_upwards [shift.eventually H,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2+D)/(k'-k)),eventually_ge_atTop ((R'+1)/(R-R'))]
    with a hwin ha hbig hbuf
  have hab : a+1 ≤ R'*(a+1) := by nlinarith
  have hcut : R'*(a+1) ≤ R*a-1 := by
    have he := (div_le_iff₀ (sub_pos.mpr hRR)).mp hbuf
    linarith
  let I := s (a+1) (R*a-1)
  let x := fun E : Over K => centeredSplitPrimeCellScore E.M
  have hf (i : ℕ) (hi : i ∈ I) := full_interior (hab.trans hcut) ha hi
  have hn := (GreenMixDual.dual I S (h (a+1) (R*a-1)) x (exp (k'*(a+1))) hne
    (fun i _ => h_nonneg _ _ i)).not.mp
  have noMix : ¬ ∃ l : Over K → ℝ, (∀ E ∈ S, 0 ≤ l E) ∧ (∑ E ∈ S, l E) = 1 ∧
      (∑ i ∈ I, h (a+1) (R*a-1) i * max (∑ E ∈ S, l E * x E i) 0) ≤ exp (k'*(a+1)) := by
    rintro ⟨l,hl,hs,hb⟩
    have hw := (hwin l hl hs).trans_le (GreenTower.extend _ hab hcut)
    apply hw.not_ge
    rw [pos,cell_price]
    refine le_trans ?_ hb
    refine sum_le_sum fun i _ => ?_
    rw [mul_max_of_nonneg _ _ (h_nonneg _ _ i),mul_zero]
  have duel := hn noMix
  push Not at duel
  obtain ⟨t,ht,hw⟩ := duel
  obtain ⟨T,hT,htest⟩ := GreenMixRound.round I S (h a (R*a)) t x hC
    (fun i hi => ⟨(ht i hi).1,(ht i hi).2.trans (hf i hi).2.2.2⟩)
    (fun E hE i hi => (hcell E a (R*a) ha i (hf i hi).1).trans
      (single_le_sum (fun j _ => hc j) hE))
  refine ⟨T,fun i hi => (hf i (hT hi)).1,fun i hi =>
    ⟨(hf i (hT hi)).2.1,(hf i (hT hi)).2.2.1⟩,?_⟩
  intro E hE
  have he := (slack hk hkk ha hD hbig).trans_lt ((hw E hE).trans_le (htest E hE))
  exact lt_of_add_lt_add_right he

#print axioms subset
end GreenMix
