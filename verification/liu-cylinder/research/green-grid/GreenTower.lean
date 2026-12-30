import GreenFieldWindows
import DedekindCyclicZetaDescent
import DyadicCellArea
import Batteries.Tactic.OpenPrivate

/-! A common inherited zero forces pressure simultaneously in the exponent
and width. The starting time may depend on the chosen overfield. -/
noncomputable section
namespace GreenTower
open ArtinPrimitiveRootsConjecture FieldTarget GreenFixedVerdict
open GreenFieldWindows GreenFieldEnergy GreenWaveCell Filter
open scoped ComplexConjugate
open private clippedLogEndpoint from DyadicCellArea

variable {K : Type*} [Field K] [NumberField K]

theorem right (bad : ¬ DedekindZetaRH K) :
    ∃ Z : ℂ → ℂ, IsDedekindZeta K Z ∧ ∃ w : ℂ, 1/2 < w.re ∧ w.re < 1 ∧ Z w = 0 := by
  obtain ⟨Z,hZ,hr⟩ := exists_dedekind_continuation_with_reflection K
  have h := mt (dedekindZetaRH_iff_strip hZ).mpr bad
  unfold StripZerosOnLine at h
  push Not at h
  obtain ⟨w,h0,h1,hz,hn⟩ := h
  refine ⟨Z,hZ,?_⟩
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨1 - conj w,by simp; linarith,by simp; linarith,hr w h0 h1 hz⟩
  · exact ⟨w,h,h1,hz⟩

theorem inherited (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (i : K →ₐ[ℚ] M) {Z W : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (hW : IsDedekindZeta M W) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1)
    (hz : Z w = 0) : W w = 0 := by
  let F : IntermediateField ℚ M := i.fieldRange
  let e : K ≃ₐ[ℚ] F := AlgEquiv.ofBijective i.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective i⟩
  exact dedekindZeta_zero_of_galois_extension F M
    ((isDedekindZeta_iff_of_ringEquiv e.toRingEquiv Z).mp hZ) hW h0
    (by rintro rfl; norm_num at h1) hz

theorem extend (f : ℕ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    pos f a b ≤ pos f a c := by
  rw [pos,pos,cell_price,cell_price]
  have sub : s a b ⊆ s a c := Finset.Ico_subset_Ico le_rfl
    (Nat.ceil_mono (Real.exp_le_exp.mpr hbc))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun m => max (h a c m * f m) 0) (fun _ _ _ => le_max_right _ _))
  refine Finset.sum_le_sum fun m _ => ?_
  have hm : h a b m ≤ h a c m := by
    by_cases hl : Real.log (m : ℝ) ≤ b
    · have eq : clippedLogEndpoint a b m = clippedLogEndpoint a c m := by
        simp only [clippedLogEndpoint,min_eq_right hl,min_eq_right (hl.trans hbc)]
      have he : clippedLogEndpoint a b (m+1) ≤ clippedLogEndpoint a c (m+1) :=
        max_le_max le_rfl (min_le_min hbc le_rfl)
      unfold h
      rw [eq]
      linarith only [Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left he (by norm_num : -(1/2:ℝ) ≤ 0))]
    · have eq : clippedLogEndpoint a b m = b := by
        simp only [clippedLogEndpoint,min_eq_left (le_of_not_ge hl),max_eq_right hab]
      have he : clippedLogEndpoint a b (m+1) ≤ b := max_le hab (min_le_left _ _)
      refine le_trans ?_ (h_nonneg a c m)
      unfold h
      rw [eq]
      linarith only [Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left he (by norm_num : -(1/2:ℝ) ≤ 0))]
  have eq (v : ℝ) : max (h a v m * f m) 0 = h a v m * max (f m) 0 := by
    rw [mul_max_of_nonneg _ _ (h_nonneg a v m),mul_zero]
  rw [eq,eq]
  exact mul_le_mul_of_nonneg_right hm (le_max_right _ _)

structure Over (K : Type*) [Field K] [NumberField K] where
  M : Type
  [fieldM : Field M]
  [nfM : NumberField M]
  [galM : IsGalois ℚ M]
  emb : K →ₐ[ℚ] M

attribute [instance] Over.fieldM Over.nfM Over.galM

def Uniform (E : Over K) (k D u : ℝ) : Prop :=
  ∀ δ ≥ D, ∀ κ : ℝ, 0 < κ → κ < 1/2 → κ ≤ k → Pressure E.M κ δ u

theorem force {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {w : ℂ}
    (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0)
    {k D : ℝ} (hk : 0 < k) (hd : 0 < D) (hg : k < (1+D/2)*(w.re-1/2))
    (E : Over K) : ∀ᶠ u in atTop, Uniform E k D u := by
  obtain ⟨W,hW,_⟩ := exists_dedekind_continuation_with_reflection E.M
  have he := inherited E.M E.emb hZ hW (by linarith : 0 < w.re) h1 hz
  obtain ⟨t,ht⟩ := RouteA.forced E.M hW h1 he hk (half_pos hd) hg
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop ((2+D)/D)] with u hu hu2 huD
  intro δ hδ κ hκ hhalf hle
  have hd' := hd.trans_le hδ
  have ht' : (2+δ)/δ ≤ u := by
    rw [div_le_iff₀ hd']
    nlinarith only [(div_le_iff₀ hd).mp huD,
      mul_nonneg (sub_nonneg.mpr hδ) (show 0 ≤ u-1 by linarith)]
  apply pressure E.M hκ hhalf hd' hu2 ht'
  have hfail := ht (u+1) (by linarith)
  rw [← not_le,← GreenFieldPulse.test _ _ _ (Real.exp_pos _),not_le] at hfail
  have ha : 0 ≤ u+1 := by linarith
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ha))
    (hfail.trans_le (extend _ (by nlinarith) (by nlinarith :
      (1+D/2)*(u+1) ≤ (1+δ/2)*(u+1))))

theorem common_exponent (bad : ¬ DedekindZetaRH K) :
    ∃ k : ℝ, 0 < k ∧ k < 1/2 ∧ ∀ D > (0:ℝ), ∀ E : Over K,
      ∀ᶠ u in atTop, Uniform E k D u := by
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := right bad
  refine ⟨w.re-1/2,by linarith,by linarith,fun D hd =>
    force hZ hw h1 hz (by linarith) hd ?_⟩
  nlinarith

theorem wide_failure (bad : ¬ DedekindZetaRH K) :
    ∃ D > (0:ℝ), ∀ S : Finset (Over K), ∀ᶠ u in atTop, ∀ E ∈ S, Uniform E (1/2) D u := by
  obtain ⟨Z,hZ,w,hw,h1,hz⟩ := right bad
  have ha : 0 < w.re-1/2 := by linarith
  let D := 1/(w.re-1/2)
  have hd : 0 < D := by unfold D; positivity
  have hg : 1/2 < (1+D/2)*(w.re-1/2) := by
    have he : D*(w.re-1/2) = 1 := div_mul_cancel₀ _ ha.ne'
    nlinarith
  refine ⟨D,hd,fun S => ?_⟩
  exact (Filter.eventually_all_finset S).mpr fun E _ => force hZ hw h1 hz (by norm_num) hd hg E

/-- The list may change with the width request. Start, actual width, field,
exponent and history can all be chosen after the time threshold. -/
def Escape (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ D > (0:ℝ), ∃ S : Finset (Over K), ∀ t : ℝ, ∃ u ≥ t, ∃ E ∈ S, ∃ δ ≥ D,
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ Success E.M κ δ u

theorem descend (p : Escape K) : DedekindZetaRH K := by
  by_contra bad
  obtain ⟨D,hD,h⟩ := wide_failure bad
  obtain ⟨S,hS⟩ := p D hD
  obtain ⟨t,ht⟩ := eventually_atTop.mp (h S)
  obtain ⟨u,hu,E,hE,δ,hδ,κ,hκ,hhalf,G,hG,hp⟩ := hS t
  exact ((ht u hu E hE δ hδ κ hκ hhalf hhalf.le).shortage G hG).not_ge hp

theorem escape_iff (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    Escape F ↔ DedekindZetaRH F := by
  classical
  refine ⟨descend,fun h D hD => ?_⟩
  let E : Over F := { M := F, emb := AlgHom.id ℚ F }
  obtain ⟨a,ha⟩ := eventually_atTop.mp (GreenFieldWindows.eventual F h
    (by norm_num : (0:ℝ) < 1/4) hD)
  exact ⟨{E},fun t => ⟨max t a,le_max_left _ _,E,Finset.mem_singleton_self E,
    D,le_rfl,1/4,by norm_num,by norm_num,ha _ (le_max_right _ _)⟩⟩

theorem all_fields
    (p : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ ζ : F, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] F) → Escape F)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun F _ _ _ hz i => descend (p F hz i)) K

#print axioms right
#print axioms inherited
#print axioms extend
#print axioms force
#print axioms common_exponent
#print axioms wide_failure
#print axioms descend
#print axioms escape_iff
#print axioms all_fields
end GreenTower
