import FourVisits
import MovingChoice

/-!
The actual centered dyadic cells can be combined with all four finite
tests. The geometry of the window and the finite choices of strength
are fixed only for the visits made at a given requested accuracy.
-/
noncomputable section
namespace FieldTarget.CylinderThesis
open Filter ArtinPrimitiveRootsConjecture Finset DyadicPrimeWindow

variable (K : Type) [Field K] [NumberField K]

def FiveVisits (score : ℕ → ℝ) (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) : Prop :=
  ∀ R : ℕ, ∃ (A : ℝ) (V : Finset ℝ), ∃ δ > 0, ∃ᶠ j : ℕ in atTop,
    FlexibleAt K B pick R A V j ∨ CylinderAt score R δ j

theorem five_visits_iff {score : ℕ → ℝ}
    (hscore : CofinalPositiveCellArea score → DedekindZetaRH K)
    (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ FiveVisits K score B pick := by
  constructor
  · intro h R
    obtain ⟨A,V,hj⟩ := (flexible_iff K B pick).mp h R
    exact ⟨A,V,1,by norm_num,hj.mono fun _ he => Or.inl he⟩
  · intro h
    by_contra hb
    obtain ⟨R₀,hR⟩ := flexible_failure K hb B pick
    apply hb
    apply hscore
    intro κ hk _
    obtain ⟨r,hr⟩ := exists_nat_gt (1/κ)
    let R := max R₀ r
    have hr' : (r:ℝ) ≤ R := Nat.cast_le.mpr (le_max_right _ _)
    have hk' : 1 / ((R:ℝ)+1) ≤ κ := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < R+1), mul_comm, ← div_le_iff₀ hk]
      linarith only [hr,hr']
    obtain ⟨A,V,δ,hδ,hj⟩ := h R
    refine ⟨δ,hδ,?_⟩
    intro t
    obtain ⟨m,hm⟩ := exists_nat_gt t
    obtain ⟨j,hv,hf,hjm⟩ := (hj.and_eventually
      ((hR R (le_max_left _ _) A V).and (eventually_ge_atTop m))).exists
    obtain ⟨u,hju,hw⟩ := hv.resolve_left hf
    have hu : 0 ≤ u := (Nat.cast_nonneg j).trans hju
    exact ⟨u,hm.le.trans ((Nat.cast_le.mpr hjm).trans hju),hu,
      hw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk' hu))⟩

theorem five_centered (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ FiveVisits K
      (fun m => ∑ i ∈ cellIndices m, centeredDedekindPrimeScore K i) B pick :=
  five_visits_iff K (dedekindZetaRH_of_centered_primeArea K) B pick

theorem five_split [IsGalois ℚ K] (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ FiveVisits K (centeredSplitPrimeCellScore K) B pick :=
  five_visits_iff K (split_area_field K) B pick

end FieldTarget.CylinderThesis
end

#print axioms FieldTarget.CylinderThesis.five_centered
#print axioms FieldTarget.CylinderThesis.five_split
