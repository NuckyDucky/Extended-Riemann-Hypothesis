import GreenFixedMotion
import GreenFixedCylinder
import GreenWordFailure

noncomputable section
namespace GreenFixedRun
open Real Finset GreenFixedMotion GreenFieldEnergy GreenWaveCell FieldTarget DyadicPrimeWindow
open scoped Classical
variable (L : Type) [Field L] [NumberField L]

def steps (κ u : ℝ) := ⌊exp ((1/2+κ)*u)/(100*(rate L+1))⌋₊

theorem small (κ u : ℝ) : steps L κ u ≤ ⌊exp ((1/2+κ)*u)/100⌋₊ := by
  have hr := rate_pos L
  exact Nat.floor_mono (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith))

theorem fee {κ u : ℝ} (hu : 0 ≤ u) :
    charge L (steps L κ u) (u+1) ≤ exp (κ*u)/2 := by
  have hr := rate_pos L
  have hroot := GreenWordInterior.root_lower hu
  rw [charge,div_le_iff₀ ((exp_pos _).trans_le hroot)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ exp (κ*u)/2))
  have he : exp (κ*u)/2 * exp (u/2) = exp ((1/2+κ)*u)/2 := by
    rw [div_mul_eq_mul_div,← exp_add,show κ*u+u/2 = (1/2+κ)*u by ring]
  rw [he]
  have ht : (steps L κ u : ℝ) ≤ exp ((1/2+κ)*u)/(100*(rate L+1)) :=
    Nat.floor_le (by positivity)
  have hp := (le_div_iff₀ (by positivity : 0 < 100*(rate L+1))).mp ht
  nlinarith only [hp,Nat.cast_nonneg (α := ℝ) (steps L κ u),exp_pos ((1/2+κ)*u)]

theorem residual (Q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    pos (centeredSplitPrimeCellScore L) a b ≤
      pos (fun i => centeredSplitPrimeCellScore L i - variation L Q i) a b + charge L Q a := by
  rw [pos,pos,cell_price,cell_price]
  apply le_trans _ (add_le_add le_rfl (integrated L Q ha hb))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sub]
  apply max_le
  · exact sub_le_iff_le_add.mp (le_max_left _ _)
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (h_nonneg _ _ _) (vpos _ _ _))

theorem run {κ δ u : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) (hd : 0 < δ) (hu : 0 ≤ u)
    (ht : (2+δ)/δ ≤ u)
    (hp : exp (κ*(u+1)) < pos (centeredSplitPrimeCellScore L) (u+1) ((1+δ/2)*(u+1))) :
    ∃ a : ℕ, ∀ l ≤ steps L κ u, a+l ∈ s u ((1+δ)*u) ∧
      exp ((1/2+κ)*u)/4 < centeredSplitPrimeCellScore L (a+l) := by
  have hv : u+1 ≤ (1+δ/2)*(u+1) := by nlinarith
  have hc := hp.trans_le (residual L (steps L κ u) (by linarith) hv)
  have hs := GreenWordFailure.scale κ u
  unfold GreenWordFailure.H at hs
  have he : exp (κ*u) ≤ exp (κ*(u+1)) := exp_le_exp.mpr (by linarith)
  have big : 2*exp (-(u+1)/2)*(exp ((1/2+κ)*u)/4) <
      pos (fun i => centeredSplitPrimeCellScore L i - variation L (steps L κ u) i)
        (u+1) ((1+δ/2)*(u+1)) := by
    linarith only [hs,he,hc,fee L (κ := κ) hu]
  obtain ⟨k,hm,_,hw⟩ := GreenFixedCylinder.above _ (by positivity) big
  obtain ⟨hl,hr⟩ := GreenWordInterior.inside hk' hd hu ht hm
  have hq := small L κ u
  refine ⟨k-steps L κ u,fun l hle => ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
  have hm' := (abs_le.mp (history L (Q := steps L κ u) (k := k)
    (j := k-steps L κ u+l) (by omega) (by omega))).2
  linarith only [hw,hm']

theorem shortfall {i : ℕ} {A : ℝ} (hi : A < centeredSplitPrimeCellScore L i) :
    (Module.finrank ℚ L : ℝ) *
      (∑ p ∈ ((cellIndices i).filter Nat.Prime).filter (rationalPrimeSplitsCompletely L),
        log p) < ((i-i/2 : ℕ) : ℝ) - A := by
  unfold centeredSplitPrimeCellScore at hi
  linarith

#print axioms small
#print axioms fee
#print axioms residual
#print axioms run
#print axioms shortfall
end GreenFixedRun
