import GreenMixSeparate
import Batteries.Tactic.OpenPrivate

/-! Extend the interior rounding argument to signed differences of scores. -/
noncomputable section
namespace GreenMix
open FieldTarget GreenWaveCell GreenFieldEnergy GreenTower Filter Finset Real
open scoped Classical
open private GreenMix.slack from GreenMixSubset

variable {K : Type*} [Field K] [NumberField K] (S : Finset (Over K)) (hne : S.Nonempty)

def diff (B : Over K) (c : ℝ) (E : Over K) (i : ℕ) : ℝ :=
  centeredSplitPrimeCellScore E.M i - c*centeredSplitPrimeCellScore B.M i

theorem diff_bound (B : Over K) (c : ℝ) (E : Over K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 1 ≤ a → ∀ i ∈ s a b,
      |h a b i * diff B c E i| ≤ C := by
  obtain ⟨U,hU,hu⟩ := bounded_cell E.M
  obtain ⟨V,hV,hv⟩ := bounded_cell B.M
  refine ⟨U + |c| * V,by positivity,fun a b ha i hi => ?_⟩
  rw [diff,mul_sub,mul_left_comm _ c]
  refine (abs_sub _ _).trans (add_le_add (hu a b ha i hi) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv a b ha i hi) (abs_nonneg _)

theorem change_base {B : Over K} (hb : B ∈ S) {l : Over K → ℝ}
    (hs : (∑ E ∈ S, l E) = 1) (f : Over K → ℝ) (c : ℝ) :
    (∑ E ∈ S, l E * (f E-c*f B)) =
    ∑ E ∈ S, (l E - if E = B then c else 0) * f E := by
  simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,hs,one_mul,ite_mul,zero_mul,
    sum_ite_eq',ite_eq_left hb]

#print axioms diff_bound
#print axioms change_base

include hne in
theorem subset_scores (x : Over K → ℕ → ℝ)
    (bd : ∀ E, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 1 ≤ a → ∀ i ∈ s a b,
      |h a b i * x E i| ≤ C) {k R : ℝ} (hk : 0 < k) (_hr : 1 < R)
    (H : ∃ k' R' : ℝ, k < k' ∧ 1 < R' ∧ R' < R ∧ ∀ᶠ a : ℝ in atTop,
      ∀ l : Over K → ℝ, (∀ E ∈ S, 0 ≤ l E) → (∑ E ∈ S, l E) = 1 →
        Real.exp (k'*a) < pos (fun i => ∑ E ∈ S, l E * x E i)
          a (R'*a)) :
    ∀ᶠ a : ℝ in atTop, ∃ T ⊆ s a (R*a),
      (∀ i ∈ T, a ≤ Real.log (i:ℝ) ∧ Real.log ((i+1:ℕ):ℝ) ≤ R*a) ∧
      ∀ E ∈ S, 2*Real.exp (k*a) < ∑ i ∈ T, h a (R*a) i * x E i := by
  obtain ⟨k',R',hkk,hR',hRR,H⟩ := H
  choose c hc hcell using bd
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
  have he := (GreenMix.slack hk hkk ha hD hbig).trans_lt ((hw E hE).trans_le (htest E hE))
  exact lt_of_add_lt_add_right he

#print axioms subset_scores
end GreenMix
