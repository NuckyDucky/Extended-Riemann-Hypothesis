import GreenFieldEquivalence
import GreenFieldLate

/-! Whole-window consequences for an individual Galois number field.
The extra estimate in RouteA.equivalence is unnecessary for this proof. -/
noncomputable section
namespace GreenFieldWindows
open FieldTarget ArtinPrimitiveRootsConjecture Real Filter
open GreenFixedVerdict GreenFixedAverage GreenFixedCharge GreenFixedCoverage
open GreenFieldEquivalence
variable (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]

theorem late_iff : RouteA.late M ↔ DedekindZetaRH M :=
  ⟨fun h => (budget_iff M).mp (RouteA.budget_of_late M h),
    fun h => GreenFieldLate.late M (sharp M h)⟩

theorem equivalence :
    (GreenFieldPulse.budget M ↔ DedekindZetaRH M) ∧
    (GreenFieldPulse.budget M ↔ RouteA.late M) :=
  ⟨budget_iff M,(budget_iff M).trans (late_iff M).symm⟩

def Success (κ δ u : ℝ) : Prop :=
  ∃ G : ℕ → ℕ → ℕ, Allowed M κ δ u G ∧ Paid M κ δ u G

theorem eventual (h : DedekindZetaRH M) {κ δ : ℝ} (hk : 0 < κ) (hd : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, Success M κ δ u := by
  have hn : 0 < κ/2 := half_pos hk
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    ((late_iff M).mpr h (κ/2) (δ/2) hn (half_pos hd))
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (1+7/(κ/2))] with u hu h₂ h₇
  have hg : Allowed M κ δ u (fun _ => id) := fun _ _ _ _ => by simp
  refine ⟨_,hg,(price M _ hg).mp ((now M κ δ h₂).trans ?_)⟩
  have hp := ha (u+1) (by linarith)
  apply le_trans ((GreenFieldPulse.test M _ _ (exp_pos _)).mpr hp)
  have hx : 8 ≤ exp (κ/2*(u-1)) := by
    linarith only [Real.add_one_le_exp (κ/2*(u-1)),
      (div_le_iff₀ hn).mp (show 7/(κ/2) ≤ u-1 by linarith)]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),
    show κ*u = κ/2*(u+1) + κ/2*(u-1) by ring,exp_add]
  exact mul_le_mul_of_nonneg_left hx (exp_pos _).le

def Wide (κ : ℝ) : Prop :=
  ∀ D : ℝ, ∃ δ ≥ D, 0 < δ ∧ ∀ t : ℝ, ∃ u ≥ t, Success M κ δ u

theorem wide_iff {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) :
    Wide M κ ↔ DedekindZetaRH M := by
  constructor
  · intro w
    apply (GreenFieldEquivalence.endpoint_iff M).mp
    intro ε he
    obtain ⟨δ,hd,hd',h⟩ := w (2*κ/ε)
    refine ⟨κ,δ/2,hk,half_pos hd',?_,?_⟩
    · rw [div_lt_iff₀ (by positivity : 0 < 1+δ/2)]
      linarith only [(div_le_iff₀ he).mp hd,he]
    intro t
    obtain ⟨u,hu,G,hg,hp⟩ := h (max t (max 2 ((2+δ)/δ)))
    obtain ⟨ht,hu⟩ := max_le_iff.mp hu
    obtain ⟨ha,hb⟩ := max_le_iff.mp hu
    refine ⟨u+1,by linarith,by linarith,?_⟩
    rw [← GreenFieldPulse.test _ _ _ (exp_pos _)]
    exact le_of_not_gt fun hbad =>
      ((pressure M hk hk' hd' ha hb hbad).shortage G hg).not_ge hp
  · intro h D
    have hd : 0 < max D 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨a,ha⟩ := eventually_atTop.mp (eventual M h hk hd)
    exact ⟨max D 1,le_max_left _ _,hd,fun t =>
      ⟨max t a,le_max_left _ _,ha _ (le_max_right _ _)⟩⟩

#print axioms late_iff
#print axioms equivalence
#print axioms eventual
#print axioms wide_iff
end GreenFieldWindows
