import ChannelField
import PrefixCorrection

namespace FieldTarget.PrimePairs.ChannelDyadic

open ArtinPrimitiveRootsConjecture ChannelField Filter MinimalCompositum PrimeHorn Real
noncomputable section

/-- The cofinal budget on the weighted cylinder energy with one offset per window. -/
def CylinderBudget (v : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, ∃ z : ℝ,
    cylinderEnergy (sample ((1+δ)*U)) v (U-log 2) ((1+δ)*U) z ≤ exp (κ*U)

def CofinalWindowBudget (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, ∃ z : ℝ,
    F U ((1+δ)*U) z ≤ exp (κ*U)

theorem budget_transfer {F G : ℝ → ℝ → ℝ → ℝ} (D : ℝ)
    (hcmp : ∀ {U V : ℝ}, 0 ≤ U → U ≤ V → ∀ z,
      ∃ y, G U V y ≤ 2 * F U V z + 32*D^2*(V-(U-log 2)))
    (h : CofinalWindowBudget F) : CofinalWindowBudget G := by
  intro κ hk hk'
  obtain ⟨δ, hd, hbudget⟩ := h (κ/2) (by linarith) (by linarith)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (TertiaryWindow.linear_absorption δ κ hd hk)
  let C := 2 + 32*D^2*(1+log 2)
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨δ, hd, fun t => ?_⟩
  obtain ⟨U, hU, z, hz⟩ := hbudget (max (max t b) (C/(κ/2)))
  have hU₁ := (le_max_left _ _).trans hU
  have hUt := (le_max_left _ _).trans hU₁
  have hUb := (le_max_right _ _).trans hU₁
  have hUk : C/(κ/2) ≤ U := (le_max_right _ _).trans hU
  have hu : 0 ≤ U := (div_nonneg hC (by positivity)).trans hUk
  let V := (1+δ)*U
  have hv : U ≤ V := by dsimp only [V]; nlinarith only [mul_nonneg hd.le hu]
  obtain ⟨y, hy⟩ := hcmp hu hv z
  let E := exp (κ/2*U)
  have hE : 1 ≤ E := one_le_exp (by positivity)
  have hCE : C ≤ E := by
    change C ≤ exp (κ/2*U)
    have hcu := (div_le_iff₀ (show 0 < κ/2 by positivity)).mp hUk
    linarith only [hcu, add_one_le_exp (κ/2*U), show U*(κ/2) = κ/2*U by ring]
  have hWidth : V-(U-log 2) ≤ (1+log 2)*E := by
    have hw : V-U ≤ E := hb U hUb
    have hlE : log 2 ≤ log 2 * E := by
      simpa using mul_le_mul_of_nonneg_left hE hl
    linarith only [hw, hlE, show (1+log 2)*E = E + log 2 * E by ring]
  have hErr := mul_le_mul_of_nonneg_left hWidth (show 0 ≤ 32*D^2 by positivity)
  refine ⟨U, hUt, y, hy.trans ?_⟩
  calc
    _ ≤ C * E := by
      change F U V z ≤ E at hz
      have hce : C * E = 2*E + 32*D^2*((1+log 2)*E) := by dsimp only [C]; ring
      linarith only [hz, hErr, hce]
    _ ≤ E * E := mul_le_mul_of_nonneg_right hCE (zero_le_one.trans hE)
    _ = _ := by dsimp only [E]; rw [← exp_add]; congr 1; ring

theorem sample_prime (V : ℝ) {p : ℕ} (hp : p ∈ sample V) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem cylinder_iff_variance (v : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ p : ℕ, p.Prime → |v p| ≤ D * log (p : ℝ)) :
    CylinderBudget v ↔ VarBudget v := by
  let A := fun U V y => variance (sample V) v (U-log 2) V y
  let B := fun U V z => cylinderEnergy (sample V) v (U-log 2) V z
  have hlo {U V : ℝ} (hUV : U ≤ V) : U-log 2 ≤ V :=
    (sub_le_self _ (log_nonneg (by norm_num))).trans hUV
  change CofinalWindowBudget B ↔ CofinalWindowBudget A
  exact ⟨budget_transfer D (fun {_ V} _ hUV z =>
      variance_le_cylinder (sample V) v hD (fun _ hp => sample_prime V hp) (hlo hUV) hv z),
    budget_transfer D (fun {_ V} _ hUV y =>
      cylinder_le_variance (sample V) v hD (fun _ hp => sample_prime V hp) (hlo hUV) hv y)⟩

theorem tower_of_restricted_cylinder (P : PlaceChoices)
    (h : CylinderBudget (restrictedMark P)) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField :=
  tower_of_restricted_variance P
    ((cylinder_iff_variance _ (by norm_num : (0:ℝ) ≤ 16)
      (fun _ hp => restrictedMark_bound P hp)).mp h)

theorem supplied_erh_of_cylinder
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      CylinderBudget (weight (base L) L)) : ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_variance
  intro L _ _ _ root inc
  have hD : 0 ≤ degreeSum (base L) L := by unfold degreeSum; positivity
  exact (cylinder_iff_variance _ hD (fun _ hp => weight_bound (base L) L hp)).mp
    (h L root inc)

end
end FieldTarget.PrimePairs.ChannelDyadic

#print axioms FieldTarget.PrimePairs.ChannelDyadic.budget_transfer
#print axioms FieldTarget.PrimePairs.ChannelDyadic.sample_prime
#print axioms FieldTarget.PrimePairs.ChannelDyadic.cylinder_iff_variance
#print axioms FieldTarget.PrimePairs.ChannelDyadic.tower_of_restricted_cylinder
#print axioms FieldTarget.PrimePairs.ChannelDyadic.supplied_erh_of_cylinder
