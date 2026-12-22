import GreenMixForce
import GreenTowerMask

/-! One set of full cells works for every wider right endpoint, every field,
and every allowed way to move backward in the history on those cells. -/
noncomputable section
namespace GreenMix
open FieldTarget GreenTower GreenWaveCell GreenFixedCharge GreenTowerMask
open Filter Finset Real ArtinPrimitiveRootsConjecture
open private clippedLogEndpoint from DyadicCellArea

variable {K : Type*} [Field K] [NumberField K]

theorem Full.widen {a b c : ℝ} {T : Finset ℕ} (hf : Full a b T) (hbc : b ≤ c) :
    Full a c T ∧ ∀ E : Over K, total E a c T = total E a b T := by
  refine ⟨⟨hf.1.trans (Ico_subset_Ico le_rfl (Nat.ceil_mono (exp_le_exp.mpr hbc))),
    fun i hi => ⟨(hf.2 i hi).1,(hf.2 i hi).2.trans hbc⟩⟩,fun E => ?_⟩
  refine sum_congr rfl fun i hi => ?_
  have hlo : log (i:ℝ) ≤ b := by
    cases i with
    | zero => simpa using (hf.2 0 hi).2
    | succ i => exact (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.le_succ _)).trans (hf.2 _ hi).2
  have hhi := (hf.2 i hi).2
  simp only [h,clippedLogEndpoint,min_eq_right hlo,min_eq_right (hlo.trans hbc),
    min_eq_right hhi,min_eq_right (hhi.trans hbc)]

def Valid (E : Over K) (κ δ u : ℝ) (T : Finset ℕ) (G : ℕ → ℕ → ℕ) : Prop :=
  ∀ k < top δ u, permitted E.M κ u T (G k)

theorem identity (E : Over K) {δ u : ℝ} {T : Finset ℕ}
    (hu : 2 ≤ u) (hT : Full (u+1) (stop δ u) T) :
    adaptive E.M δ u T (fun _ => id) = total E (u+1) (stop δ u) T := by
  symm
  apply GreenFixedSuffix.common_eq E.M T (weights δ u) (M := top δ u)
  intro i hi
  obtain ⟨a,b⟩ := mem_Ico.mp (hT.1 hi)
  exact ⟨(GreenFixedCommon.floor_three (u := u+1) (by linarith)).trans a,b.le⟩

theorem persistent {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {w : ℂ}
    (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0)
    (S : Finset (Over K)) (hne : S.Nonempty) {D k : ℝ}
    (hd : 0 < D) (hk : 0 < k) (hkr : k < (1+D/2)*(w.re-1/2)) :
    ∀ᶠ u : ℝ in atTop, ∃ T : Finset ℕ, ∀ δ ≥ D,
      Full (u+1) (stop δ u) T ∧ ∀ E ∈ S,
        2*exp (k*u) < total E (u+1) (stop δ u) T ∧
        ∀ κ : ℝ, κ < 1/2 → κ ≤ k → ∀ G, Valid E κ δ u T G →
          (15/8)*exp (k*u) < adaptive E.M δ u T G := by
  have hh := common_cells hZ hw h1 hz S hne (by linarith : 1 < 1+D/2) hk hkr
  have shift : Tendsto (fun u : ℝ => u+1) atTop atTop :=
    tendsto_atTop_mono (fun u => le_add_of_nonneg_right zero_le_one) tendsto_id
  filter_upwards [shift.eventually hh,eventually_ge_atTop (2:ℝ),eventually_ge_atTop ((2+D)/D)]
    with u hh hu hud
  obtain ⟨T,hT,he⟩ := hh
  refine ⟨T,fun δ hδ => ?_⟩
  have hd' := hd.trans_le hδ
  have ht' : (2+δ)/δ ≤ u := by
    rw [div_le_iff₀ hd']
    nlinarith only [(div_le_iff₀ hd).mp hud,
      mul_nonneg (sub_nonneg.mpr hδ) (show 0 ≤ u-1 by linarith)]
  obtain ⟨hf,heq⟩ := hT.widen (K := K)
    (by unfold stop; nlinarith : (1+D/2)*(u+1) ≤ stop δ u)
  refine ⟨hf,fun E hE => ?_⟩
  have hlarge : 2*exp (k*u) < total E (u+1) (stop δ u) T := by
    rw [heq E]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith :
      k*u ≤ k*(u+1))) (by norm_num)) (he E hE)
  refine ⟨hlarge,fun κ hκ hle G hG => ?_⟩
  have hcost : total E (u+1) (stop δ u) T - adaptive E.M δ u T G ≤ exp (κ*u)/8 :=
    adaptive_cost E.M hκ hd' hu ht' hf.1 hG
  have hx := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ u))
  linarith only [hlarge,hcost,hx]

#print axioms Full.widen
#print axioms identity
#print axioms persistent
end GreenMix
