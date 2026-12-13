import SignedPrimePairBlockERH

/-! A one-sided exponential moment test on the actual log cells.
The bound concerns a window average. No individual cell bound is assumed. -/
namespace FieldTarget.PrimePairs.TertiaryWindow
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset Filter
open scoped Classical Asymptotics
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

def tilt (s U V : ℝ) (m : ℕ) : ℝ :=
  s * Real.exp (-clippedLogEndpoint U V m/2)

def moment (U V : ℝ) (z : ℕ → ℝ) : ℝ :=
  ∑ m ∈ cells U V, width U V m * max 1 (z m)

theorem exp_pos_cap (x : ℝ) : Real.exp (max x 0) = max 1 (Real.exp x) := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, Real.exp_zero, max_eq_left (Real.exp_le_one_iff.mpr h)]
  · rw [max_eq_left h, max_eq_right (Real.one_le_exp h)]

theorem tangent {x y b : ℝ} (h : Real.exp x ≤ y) :
    x ≤ b-1 + Real.exp (-b) * y := by
  have he : Real.exp (x-b) ≤ Real.exp (-b) * y := by
    rw [sub_eq_add_neg,Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  linarith only [Real.add_one_le_exp (x-b),he]

theorem weighted_mean (x z : ℕ → ℝ) {U V b : ℝ}
    (hu : 0 ≤ U) (hv : U ≤ V)
    (hx : ∀ m ∈ cells U V, Real.exp (x m) ≤ max 1 (z m))
    (hz : moment U V z ≤ (V-U)*Real.exp b) :
    (∑ m ∈ cells U V, width U V m * x m) ≤ (V-U)*b := by
  calc
    _ ≤ ∑ m ∈ cells U V, (width U V m * (b-1) +
        Real.exp (-b) * (width U V m * max 1 (z m))) := by
      refine sum_le_sum fun m hm => ?_
      have ht := mul_le_mul_of_nonneg_left (tangent (b := b) (hx m hm))
        (clip_bounds hu hm).2.2.2
      rwa [mul_add,mul_left_comm (width U V m) (Real.exp (-b))] at ht
    _ = (V-U)*(b-1) + Real.exp (-b) * moment U V z := by
      rw [sum_add_distrib,←sum_mul,←mul_sum,total_width hu hv,moment]
    _ ≤ (V-U)*(b-1) + Real.exp (-b) * ((V-U)*Real.exp b) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le) _
    _ = (V-U)*b := by
      rw [mul_left_comm (Real.exp (-b)) (V-U),← Real.exp_add,neg_add_cancel,Real.exp_zero]
      ring

theorem area_by_moment (f z : ℕ → ℝ) {s U V b : ℝ}
    (hs : 0 < s) (hu : 0 ≤ U) (hv : U ≤ V)
    (hz : ∀ m ∈ cells U V, Real.exp (tilt s U V m * f m) ≤ z m)
    (hmom : moment U V z ≤ (V-U) * Real.exp b) :
    s * positiveAreaCellSum f (1/2) U V ≤ (V-U)*b := by
  let x := fun m => tilt s U V m * max (f m) 0
  have hx (m : ℕ) (hm : m ∈ cells U V) : Real.exp (x m) ≤ max 1 (z m) := by
    have ht : 0 ≤ tilt s U V m := mul_nonneg hs.le (Real.exp_pos _).le
    unfold x
    rw [mul_max_of_nonneg _ _ ht, mul_zero, exp_pos_cap]
    exact max_le_max le_rfl (hz m hm)
  refine le_trans ?_ (weighted_mean x z hu hv hx hmom)
  rw [positiveAreaCellSum,mul_sum]
  refine sum_le_sum fun m hm => ?_
  let l := clippedLogEndpoint U V m
  let r := clippedLogEndpoint U V (m+1)
  have hk := cell_kernel_width (l := l) (r := r) (U := l) le_rfl
    (sub_nonneg.mp (clip_bounds hu hm).2.2.2)
  let a := max (f m) 0
  calc
    _ = (s*a) * ((Real.exp (-(1/2:ℝ)*l)-Real.exp (-(1/2:ℝ)*r))/(1/2:ℝ)) := by
      dsimp only [a,l,r]
      ring
    _ ≤ (s*a)*(Real.exp (-l/2)*(r-l)) := mul_le_mul_of_nonneg_left hk
      (mul_nonneg hs.le (le_max_right _ _))
    _ = width U V m * x m := by
      dsimp only [width, x, a, l, r, tilt]
      ring

def SmallMoments (f : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    let V := (1+δ)*U
    let s := Real.exp (-(κ/2*U))
    moment U V (fun m => Real.exp (tilt s U V m * f m)) ≤ (V-U)*Real.exp 1

theorem linear_absorption (δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ U : ℝ in atTop, (1+δ)*U-U ≤ Real.exp (κ/2*U) := by
  have lil : (fun U : ℝ => δ * U^1) =o[atTop] fun U => Real.exp (κ/2 * U) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(1 : ℕ)) (show 0 < κ/2 by positivity)).const_mul_left δ
  filter_upwards [eventually_ge_atTop (0:ℝ),lil.bound (by norm_num : (0:ℝ) < 1)] with U hu hb
  have h : δ * U^1 ≤ Real.exp (κ/2*U) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb)
  have h0 := mul_nonneg hd.le hu
  linarith only [h,h0]

theorem area_of_small (f : ℕ → ℝ) (h : SmallMoments f) : CofinalPositiveCellArea f := by
  intro κ hk hk'
  obtain ⟨δ,hd,g⟩ := h κ hk hk'
  obtain ⟨b,hb⟩ := eventually_atTop.mp (linear_absorption δ κ hd hk)
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hz⟩ := g (max t b)
  refine ⟨U,(le_max_left _ _).trans hU,hu,?_⟩
  have hv : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hd.le hu]
  let s := Real.exp (-(κ/2*U))
  have hs : 0 < s := Real.exp_pos _
  have hm := area_by_moment f (fun m => Real.exp (tilt s U ((1+δ)*U) m * f m))
    (b := 1) hs hu hv (fun _ _ => le_rfl) hz
  rw [mul_one] at hm
  apply le_of_mul_le_mul_left _ hs
  refine (hm.trans (hb U ((le_max_right _ _).trans hU))).trans ?_
  unfold s
  rw [← Real.exp_add, show -(κ/2*U)+κ*U=κ/2*U by ring]

theorem supplied_erh_of_small_moments
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      SmallMoments (score (weight (base L) L))) :
    ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  intro K _ _
  refine all_fields_of_peaks ?_ K
  intro L _ _ _ root inc
  exact (peak_iff_area (base L) L).mpr (area_of_small _ (h L root inc))

end
end FieldTarget.PrimePairs.TertiaryWindow

#print axioms FieldTarget.PrimePairs.TertiaryWindow.exp_pos_cap
#print axioms FieldTarget.PrimePairs.TertiaryWindow.tangent
#print axioms FieldTarget.PrimePairs.TertiaryWindow.weighted_mean
#print axioms FieldTarget.PrimePairs.TertiaryWindow.area_by_moment
#print axioms FieldTarget.PrimePairs.TertiaryWindow.linear_absorption
#print axioms FieldTarget.PrimePairs.TertiaryWindow.area_of_small
#print axioms FieldTarget.PrimePairs.TertiaryWindow.supplied_erh_of_small_moments
