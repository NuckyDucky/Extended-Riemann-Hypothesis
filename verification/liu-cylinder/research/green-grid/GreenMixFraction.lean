import GreenMixRatio

/-! A fixed positive fraction per requested width. The base is included in
the obstruction even if the arithmetic list contains only proper extensions. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower GreenWaveCell GreenFieldEnergy
open GreenFixedCharge GreenFixedCoverage GreenTowerMask Finset Real Filter
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def deficit (F : Type) [Field F] [NumberField F] (δ u : ℝ) (T : Finset ℕ) :=
  baseline (top δ u) (W δ u T) - splitMass F (top δ u) (W δ u T)

def extra (E : Over F) (δ u : ℝ) (T : Finset ℕ) :=
  splitMass E.M (top δ u) (W δ u T) - splitMass F (top δ u) (W δ u T)

def Fraction (S : Finset (Over F)) (η δ u : ℝ) : Prop :=
  ∀ T, Full (u+1) (stop δ u) T → exp (u/2) < η*deficit F δ u T →
    ∃ E ∈ S, η*deficit F δ u T - exp (u/2) ≤ extra E δ u T

def Follow (S : Finset (Over F)) (η δ u : ℝ) : Prop :=
  ∀ T, Full (u+1) (stop δ u) T → exp (u/2) < η*deficit F δ u T →
    ∃ E ∈ S, ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∃ G, Valid E κ δ u T G ∧
      adaptive E.M δ u T G - (1-η)*deficit F δ u T ≤ exp (u/2)

theorem fraction_one (S : Finset (Over F)) (δ u : ℝ) :
    Fraction S 1 δ u ↔ Improve F S δ u := by
  simp only [Fraction,Improve,deficit,extra,one_mul,sub_pos]

theorem follow_of_fraction {S : Finset (Over F)} {η δ u : ℝ} (hu : 2 ≤ u)
    (hp : Fraction S η δ u) : Follow S η δ u := by
  intro T hT ht
  obtain ⟨E,he,hg⟩ := hp T hT ht
  refine ⟨E,he,1/4,by norm_num,by norm_num,fun _ => id,fun _ _ _ _ => by simp,?_⟩
  rw [identity E hu hT,transpose E hu hT]
  unfold deficit extra at *
  linarith only [hg]

theorem fraction_failure [IsGalois ℚ F] {Z : ℂ → ℂ} (hZ : IsDedekindZeta F Z) {w : ℂ}
    (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0)
    (S : Finset (Over F)) (hs : ∀ E ∈ S, Relative E) {η D : ℝ}
    (hη : 0 < η) (hd : 0 < D) (hkr : 1/2 < (1+D/2)*(w.re-1/2)) :
    ∀ᶠ u : ℝ in atTop, ∃ T : Finset ℕ, ∀ δ ≥ D,
      Full (u+1) (stop δ u) T ∧ 2*exp (u/2) < η*deficit F δ u T ∧
      ∀ E ∈ S, extra E δ u T + 2*exp (u/2) < η*deficit F δ u T ∧
        ∀ κ : ℝ, κ < 1/2 → ∀ G, Valid E κ δ u T G →
          (15/8)*exp (u/2) < adaptive E.M δ u T G - (1-η)*deficit F δ u T := by
  let J := insert (base F) S
  have hb : base F ∈ J := mem_insert_self _ _
  have hj : ∀ E ∈ J, Relative E := by
    intro E he
    rcases mem_insert.mp he with rfl|he
    · exact relative_id F
    · exact hs E he
  have hh := ratio_cells hZ hw h1 hz J hb hj (show 1-η < 1 by linarith)
    (by linarith : 1 < 1+D/2) (by norm_num : (0:ℝ)<1/2) hkr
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
  obtain ⟨hf,heq⟩ := hT.widen (K := F)
    (by unfold stop; nlinarith : (1+D/2)*(u+1) ≤ stop δ u)
  have hbase : total (base F) (u+1) (stop δ u) T = deficit F δ u T := transpose _ hu hf
  have big (E) (hE : E ∈ J) : 2*exp (u/2) <
      total E (u+1) (stop δ u) T - (1-η)*deficit F δ u T := by
    rw [← hbase,heq E,heq (base F)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith :
      u/2 ≤ 1/2*(u+1))) (by norm_num)) (he E hE)
  refine ⟨hf,?_,fun E hE => ?_⟩
  · linarith only [big _ hb,hbase]
  have hl := big E (mem_insert_of_mem hE)
  refine ⟨?_,fun κ hκ G hG => ?_⟩
  · rw [transpose E hu hf] at hl
    unfold deficit extra at *
    linarith only [hl]
  have hcost : total E (u+1) (stop δ u) T - adaptive E.M δ u T G ≤ exp (κ*u)/8 :=
    adaptive_cost E.M hκ hd' hu ht' hf.1 hG
  have hx := exp_le_exp.mpr (show κ*u ≤ u/2 by nlinarith)
  linarith only [hl,hcost,hx]

#print axioms fraction_one
#print axioms follow_of_fraction
#print axioms fraction_failure
end GreenMix
