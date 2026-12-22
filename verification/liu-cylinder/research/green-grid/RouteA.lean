import GreenFieldPulse
import Batteries.Tactic.OpenPrivate
import DedekindCenteredPrimeArea
import DyadicWindowArea
import DyadicCellArea

/-! Audit of the fixed-width quantifier. The terminal subwindow detects a
right-hand zero at the exponent rescaled by the full endpoint ratio. -/
noncomputable section
namespace RouteA
open FieldTarget ArtinPrimitiveRootsConjecture DyadicPrimeWindow
open GreenFieldPulse GreenFieldEnergy MeasureTheory
open private FieldTarget.exists_entire_riemannZeta_sub_pole
  FieldTarget.centeredPrime_poleData from DedekindCenteredPrimeArea
open private DyadicPrimeWindow.windowPositiveArea_integrable from DyadicWindowArea
open private clippedLogEndpoint from DyadicCellArea

variable (L : Type) [Field L] [NumberField L]

theorem excess (U V B : ℝ) :
    let f := centeredSplitPrimeCellScore L
    pairs L U V - limit L U V B =
      4 * (pos f U V - B) * (B + (pos f U V - net f U V)) := by
  dsimp only
  rw [exact_energy, limit]
  have h := GreenFieldEnergy.product (centeredSplitPrimeCellScore L) U V
  unfold gap at h
  linarith only [h]

theorem terminal {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ}
    (hp : Deduction.PoleData g Φ Z) {z : ℂ} (hz : z ∈ Z)
    {κ δ : ℝ} (hk : 0 < κ) (hd : 0 < δ) (hz1 : z.re < 1)
    (hkz : κ < (1+δ)*z.re) :
    ∃ t : ℝ, ∀ u ≥ t, Real.exp (κ*u) < windowPositiveArea g 0 δ u := by
  have hz0 : 0 < z.re := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le hn]
  obtain ⟨r,hr,hrd⟩ := exists_between
    (max_lt (show (1:ℝ) < 1+δ by linarith) ((div_lt_iff₀ hz0).mpr hkz))
  obtain ⟨hr1,hkr⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := by linarith
  have hθ : κ/r < z.re := (div_lt_iff₀ hr0).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hz0).mp hkr)
  let d := (1+δ)/r - 1
  have hd0 : 0 < d := sub_pos.mpr ((lt_div_iff₀ hr0).mpr (by simpa using hrd))
  obtain ⟨t,ht⟩ := pole_forces_eventual_positive_area hp (div_pos hk hr0)
    (hθ.trans hz1) hd0 hz hθ
  refine ⟨max t 0, fun u hu => ?_⟩
  have hu0 := (le_max_right _ _).trans hu
  have hur : u ≤ r*u := by nlinarith
  have h := ht (r*u) (((le_max_left _ _).trans hu).trans hur)
  rw [show κ/r*(r*u) = κ*u by field_simp] at h
  refine h.trans_le ?_
  unfold windowPositiveArea
  refine setIntegral_mono_set (DyadicPrimeWindow.windowPositiveArea_integrable hp 0 δ u hu0)
    (Filter.Eventually.of_forall fun _ => mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) ?_
  rw [show (1+d)*(r*u) = (1+δ)*u by dsimp [d]; field_simp; ring]
  exact Filter.Eventually.of_forall fun _ hx => ⟨hur.trans hx.1,hx.2⟩

/-- Any one right-hand strip zero forces strict failure on all sufficiently
late windows at every exponent strictly below the endpoint threshold. -/
theorem forced [IsGalois ℚ L] {Z : ℂ → ℂ} (hZ : IsDedekindZeta L Z)
    {w : ℂ} (hw : w.re < 1) (hwz : Z w = 0)
    {κ δ : ℝ} (hk : 0 < κ) (hd : 0 < δ) (hkw : κ < (1+δ)*(w.re-1/2)) :
    ∃ t : ℝ, ∀ u ≥ t, limit L u ((1+δ)*u) (Real.exp (κ*u)) < pairs L u ((1+δ)*u) := by
  obtain ⟨R,hRd,hR⟩ := exists_entire_dedekind_regularization hZ
  obtain ⟨A,hAd,hAe⟩ := FieldTarget.exists_entire_riemannZeta_sub_pole
  have hp := FieldTarget.centeredPrime_poleData L hZ hRd hR hAd hAe
  let z : ℂ := w - ((1/2 : ℝ) : ℂ)
  have he : z.re = w.re - 1/2 := by simp [z]
  have hz : z ∈ shiftedZeros R (1/2) := by
    refine ⟨?_, ?_⟩
    · rw [he]
      by_contra! hn
      nlinarith only [hk,hkw,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+δ by linarith) hn]
    · have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
      rw [show z + ((1/2 : ℝ) : ℂ) = w by simp [z],hR w hw1,hwz,mul_zero]
  obtain ⟨t,ht⟩ := terminal hp hz hk hd (by rw [he]; linarith) (by rwa [he])
  let M := 2 * (NumberField.discr L).natAbs
  refine ⟨max t (M:ℝ), fun u hu => ?_⟩
  have hm := (le_max_right _ _).trans hu
  have hu0 : 0 ≤ u := (Nat.cast_nonneg _).trans hm
  have hfloor : M ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (hm.trans (by linarith [Real.add_one_le_exp u]))
  have h := ht u ((le_max_left _ _).trans hu)
  rw [← positiveAreaCellSum_eq_windowPositiveArea _ (by norm_num : (0:ℝ)<1/2) hu0 hd.le] at h
  apply lt_of_not_ge
  intro hle
  have hf := (GreenFieldPulse.test L u ((1+δ)*u) (Real.exp_pos _)).mpr hle
  apply (not_le_of_gt h)
  refine le_trans (le_of_eq ?_) hf
  unfold pos positiveAreaCellSum
  refine Finset.sum_congr rfl fun m hmem => ?_
  dsimp only
  rw [centeredDedekindPrimeCellSum_eq_splitPrimeCellScore L (hfloor.trans (Finset.mem_Ico.mp hmem).1)]

/-- The exponent divided by the endpoint ratio is what the successful windows control. -/
def passes (κ δ : ℝ) : Prop := ∀ t : ℝ, ∃ u ≥ t, 0 ≤ u ∧
    pairs L u ((1+δ)*u) ≤ limit L u ((1+δ)*u) (Real.exp (κ*u))

theorem zero_bound [IsGalois ℚ L] {Z : ℂ → ℂ} (hZ : IsDedekindZeta L Z)
    {w : ℂ} (hw : w.re < 1) (hwz : Z w = 0)
    {κ δ : ℝ} (hk : 0 < κ) (hd : 0 < δ) (h : passes L κ δ) :
    w.re ≤ 1/2 + κ/(1+δ) := by
  by_contra! hbad
  have hx := (div_lt_iff₀ (show 0 < 1+δ by linarith)).mp
    (show κ/(1+δ) < w.re-1/2 by linarith)
  obtain ⟨t,ht⟩ := forced L hZ hw hwz hk hd (by rwa [mul_comm])
  obtain ⟨u,hu,_,hs⟩ := h t
  exact (ht u hu).not_ge hs

def endpointBudget : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ κ/(1+δ) < ε ∧ passes L κ δ

open GreenWaveCell

/-- Trimming the left end can only decrease positive mass, including partial cells. -/
theorem trim (f : ℕ → ℝ) {u v V : ℝ} (huv : u ≤ v) :
    pos f v V ≤ pos f u V := by
  rw [pos, pos, cell_price, cell_price]
  have sub : s v V ⊆ s u V := Finset.Ico_subset_Ico
    (Nat.floor_mono (Real.exp_le_exp.mpr huv)) le_rfl
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun m => max (h u V m * f m) 0) (fun _ _ _ => le_max_right _ _))
  refine Finset.sum_le_sum fun m _ => ?_
  have hmono : h v V m ≤ h u V m := by
    by_cases he : min V (Real.log ((m+1 : ℕ) : ℝ)) ≤ v
    · have eq : clippedLogEndpoint v V (m+1) = v := max_eq_left he
      have hm : v ≤ clippedLogEndpoint v V m := le_max_left _ _
      apply le_trans _ (h_nonneg u V m)
      unfold h
      rw [eq]
      have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by norm_num : -(1/2:ℝ) ≤ 0))
      linarith
    · have eq : clippedLogEndpoint v V (m+1) = clippedLogEndpoint u V (m+1) :=
        (max_eq_right (le_of_not_ge he)).trans (max_eq_right (huv.trans (le_of_not_ge he))).symm
      have hm : clippedLogEndpoint u V m ≤ clippedLogEndpoint v V m := max_le_max huv le_rfl
      unfold h
      rw [eq]
      have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by norm_num : -(1/2:ℝ) ≤ 0))
      linarith
  have eq (a : ℝ) : max (h a V m * f m) 0 = h a V m * max (f m) 0 := by
    rw [mul_max_of_nonneg _ _ (h_nonneg a V m), mul_zero]
  rw [eq, eq]
  exact mul_le_mul_of_nonneg_right hmono (le_max_right _ _)

theorem pass_trim {κ k δ d r : ℝ} (hr : 1 ≤ r) (he : (1+d)*r = 1+δ)
    (hk : κ ≤ k*r) (hp : passes L κ δ) : passes L k d := by
  intro t
  obtain ⟨u,ht,hu,hp'⟩ := hp t
  have hru : u ≤ r*u := by nlinarith
  refine ⟨r*u, ht.trans hru, hu.trans hru, ?_⟩
  rw [← mul_assoc, he, ← GreenFieldPulse.test _ _ _ (Real.exp_pos _)]
  refine (trim _ hru).trans (le_trans ((GreenFieldPulse.test _ _ _ (Real.exp_pos _)).mpr hp') ?_)
  rw [← mul_assoc k]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hu)

theorem endpoint_iff : endpointBudget L ↔ GreenFieldPulse.budget L := by
  constructor
  · intro h k hk _
    obtain ⟨κ,δ,_,hd,he,hp⟩ := h (k/2) (by positivity)
    have hle := (div_lt_iff₀ (show 0 < 1+δ by linarith)).mp he
    rcases le_total δ 1 with hδ|hδ
    · exact ⟨δ,hd,pass_trim L (r := 1) le_rfl (by ring) (by nlinarith) hp⟩
    · exact ⟨1,by norm_num,pass_trim L (r := (1+δ)/2) (by linarith) (by ring) (by linarith) hp⟩
  · intro h ε hε
    let k := min (ε/2) (1/4)
    have hk : 0 < k := lt_min (by positivity) (by norm_num)
    have hk' : k < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨δ,hd,hp⟩ := h k hk hk'
    refine ⟨k,δ,hk,hd,?_,hp⟩
    rw [div_lt_iff₀ (show 0 < 1+δ by linarith)]
    exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith)

theorem field [IsGalois ℚ L] (h : endpointBudget L) : DedekindZetaRH L := by
  obtain ⟨Z,hZ,hRef⟩ := exists_dedekind_continuation_with_reflection L
  apply (dedekindZetaRH_iff_strip hZ).mpr
  have right (w : ℂ) (hw : w.re < 1) (hz : Z w = 0) : w.re ≤ 1/2 := by
    by_contra! hgt
    obtain ⟨κ,δ,hk,hd,he,hp⟩ := h (w.re-1/2) (sub_pos.mpr hgt)
    linarith only [zero_bound L hZ hw hz hk hd hp, he]
  intro w h0 h1 hz
  apply le_antisymm (right w h1 hz)
  have hh := right _ (by simp; linarith) (hRef w h0 h1 hz)
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hh
  linarith

theorem all_fields
    (h : ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      (∃ ζ : M, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] M) → endpointBudget M)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_twelfth_root_sextic_overfield_RH (fun M _ _ _ r i => field M (h M r i)) K

#print axioms excess
#print axioms terminal
#print axioms forced
#print axioms zero_bound
#print axioms trim
#print axioms pass_trim
#print axioms endpoint_iff
#print axioms field
#print axioms all_fields
end RouteA
