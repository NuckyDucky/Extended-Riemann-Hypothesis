import DirichletFieldApplications
import AllFieldGreenRanks
import CylinderTensorWeight

/-! Power-of-two windows for the actual all-rank cylinder.  The integer
width parameter is chosen before the start of the window. -/
namespace FieldTarget.CylinderWindows

open ArtinPrimitiveRootsConjecture MeasureTheory PrimeHorn Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison

noncomputable section

/-- The prime cutoffs are 2^(q*n) and 2^((q+1)*n). -/
def gridStart (q n : ℕ) : ℝ := (n : ℝ) * (q * Real.log 2)
def gridEnd (q n : ℕ) : ℝ := (n : ℝ) * (((q : ℝ) + 1) * Real.log 2)

private theorem grid_width {q : ℕ} (hq : 0 < q) (n : ℕ) :
    gridEnd q n = (1 + (q : ℝ)⁻¹) * gridStart q n := by
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold gridStart gridEnd
  field_simp

def DyadicBudget (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ q : ℕ, 0 < q ∧ ∀ n₀ : ℕ, ∃ n ≥ n₀,
    A (gridStart q n) (gridEnd q n) ≤ Real.exp (κ * gridStart q n)

def WindowBudget (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    0 ≤ U ∧ A U ((1+δ)*U) ≤ Real.exp (κ*U)

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem windowBudget_of_dyadicBudget {A : ℝ → ℝ → ℝ} (h : DyadicBudget A) :
    WindowBudget A := by
  intro κ hk hk'
  obtain ⟨q,hq,good⟩ := h κ hk hk'
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs := mul_pos hQ log_two_pos
  refine ⟨(q : ℝ)⁻¹,inv_pos.mpr hQ,?_⟩
  intro t
  obtain ⟨n,hn,ha⟩ := good ⌈t / (q * Real.log 2)⌉₊
  have ht := (Nat.le_ceil (t / (q * Real.log 2))).trans (Nat.cast_le.mpr hn)
  exact ⟨gridStart q n,(div_le_iff₀ hs).mp ht,
    mul_nonneg (Nat.cast_nonneg _) hs.le, (grid_width hq n) ▸ ha⟩

/-- A late continuous window contains a grid window with the same budget exponent.
The grid width depends only on the original width, never on the individual start. -/
theorem dyadicBudget_of_windowBudget {A : ℝ → ℝ → ℝ}
    (subwindow : ∀ {a c d b : ℝ}, 0 ≤ a → a ≤ c → c ≤ d → d ≤ b → A c d ≤ A a b)
    (h : WindowBudget A) : DyadicBudget A := by
  intro κ hk hk'
  obtain ⟨δ,hδ,good⟩ := h κ hk hk'
  obtain ⟨q,hq⟩ := exists_nat_gt (2 / δ)
  have hQ : 0 < (q : ℝ) := (by positivity : 0 < 2 / δ).trans hq
  have hqn : 0 < q := by exact_mod_cast hQ
  have hnarrow : (q : ℝ)⁻¹ ≤ δ/2 := by
    rw [inv_eq_one_div, div_le_iff₀ hQ]
    linarith [(div_lt_iff₀ hδ).mp hq]
  let step : ℝ := q * Real.log 2
  have hs : 0 < step := mul_pos hQ log_two_pos
  refine ⟨q,hqn,?_⟩
  intro n₀
  obtain ⟨U,hU,hU0,ha⟩ := good (max ((n₀ : ℝ) * step) ((2+δ)*step/δ))
  have hspace := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hU)
  let n := ⌈U / step⌉₊
  have hnlo : U ≤ (n : ℝ) * step := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hnhi : (n : ℝ) * step ≤ U + step := by
    have hceil := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg hU0 hs.le)).le hs.le
    rwa [add_mul,div_mul_cancel₀ _ hs.ne',one_mul] at hceil
  have hlarge : n₀ ≤ n := Nat.cast_le.mp ((mul_le_mul_iff_left₀ hs).mp
    (((le_max_left _ _).trans hU).trans hnlo))
  have hc : U ≤ gridStart q n := hnlo
  have hc0 := hU0.trans hc
  have hcd : gridStart q n ≤ gridEnd q n := by
    rw [grid_width hqn n]
    nlinarith [mul_nonneg (inv_pos.mpr hQ).le hc0]
  have hdb : gridEnd q n ≤ (1+δ)*U := by
    rw [grid_width hqn n]
    calc
      _ ≤ (1+δ/2) * gridStart q n := mul_le_mul_of_nonneg_right (by linarith) hc0
      _ ≤ (1+δ/2) * (U+step) := mul_le_mul_of_nonneg_left hnhi (by positivity)
      _ ≤ _ := by linarith only [hspace]
  exact ⟨n,hlarge,(subwindow hU0 hc hcd hdb).trans
    (ha.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hk.le)))⟩

private theorem sextic_area_subwindow (P : PlaceChoices) {a c d b : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    AllRanks.area P c d ≤ AllRanks.area P a b := by
  rw [AllRanks.area_eq_full_window P (ha.trans hac) hcd,
    AllRanks.area_eq_full_window P ha (hac.trans (hcd.trans hdb))]
  have side (s : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
      (habs : ∀ u, |g u| = |exactTraceReading u|) :
      signedDiskVolume s g c d ≤ signedDiskVolume s g a b := by
    rw [signed_disk_volume_eq hg, signed_disk_volume_eq hg,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (sextic_side_integrable hg habs ha)
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc hac hdb))
  exact min_le_min (side 1 sextic_reading_measurable fun _ ↦ rfl)
    (side (-1) sextic_reading_measurable.neg fun _ ↦ abs_neg _)

theorem sextic_dyadic_iff (P : PlaceChoices) :
    DyadicBudget (AllRanks.area P) ↔ AllRanks.CofinalGreenRankArea P := by
  constructor
  · intro h κ hk hk'
    obtain ⟨δ,hδ,good⟩ := windowBudget_of_dyadicBudget h κ hk hk'
    exact ⟨δ,hδ,fun t ↦ by obtain ⟨U,ht,_,hA⟩ := good t; exact ⟨U,ht,hA⟩⟩
  · intro h
    apply dyadicBudget_of_windowBudget (sextic_area_subwindow P)
    intro κ hk hk'
    obtain ⟨δ,hδ,good⟩ := h κ hk hk'
    exact ⟨δ,hδ,fun t ↦ by
      obtain ⟨U,ht,hA⟩ := good (max t 0)
      exact ⟨U,(le_max_left _ _).trans ht,(le_max_right _ _).trans ht,hA⟩⟩

theorem sexticRH_of_dyadic_cylinder (P : PlaceChoices) (h : DyadicBudget (AllRanks.area P)) :
    DedekindZetaRH Discriminant23GaloisField :=
  sexticRH_of_all_green_areas P ((sextic_dyadic_iff P).mp h)

theorem allRH_of_field_dyadic_cylinders
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ z : L, IsPrimitiveRoot z 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      DyadicBudget (fieldGreenRankArea L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_twelfth_root_sextic_overfield_green_rank_area
    (fun L _ _ _ hz hw ↦ windowBudget_of_dyadicBudget (h L hz hw)) K

#print axioms windowBudget_of_dyadicBudget
#print axioms dyadicBudget_of_windowBudget
#print axioms sextic_dyadic_iff
#print axioms sexticRH_of_dyadic_cylinder
#print axioms allRH_of_field_dyadic_cylinders

end
end FieldTarget.CylinderWindows
