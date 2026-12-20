import DedekindCenteredPrimeArea
import SparseSuccess
import JoinRate

/-!
The centered prime cells in the archived criterion are an additional route
to the same field conclusion. This module uses the actual finite cells.
-/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter MeasureTheory ArtinPrimitiveRootsConjecture NumberField Finset DyadicPrimeWindow
open Oriented Extension
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- A success on the actual centered cylinder at some log start beyond n. -/
def CylinderAt (score : ℕ → ℝ) (R : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ u : ℝ, n ≤ u ∧ positiveAreaCellSum score (1/2) u ((1+δ)*u) ≤
    Real.exp ((1 / ((R : ℝ) + 1)) * u)

/-- One of these four measurements can succeed at each visit.
Keep the relative width, the geometric box and its strength fixed for
the visits made at the same requested accuracy. -/
def FourVisits (score : ℕ → ℝ) (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) : Prop :=
  ∀ R : ℕ, ∃ b ≥ R, ∃ C : ℝ, (R:ℝ)+1 ≤ C ∧ ∃ δ > 0, ∃ᶠ n : ℕ in atTop,
    (∃ H ≥ R, H ≤ n ∧ BoxAt K n H (pick n)) ∨ GramAt K B n ∨
    volume (RecoveryJet.sites K b C n) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) ∨
    CylinderAt score R δ n

theorem four_visits_iff {score : ℕ → ℝ}
    (hscore : CofinalPositiveCellArea score → DedekindZetaRH K)
    (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ FourVisits K score B pick := by
  constructor
  · intro h R
    exact ⟨R, le_rfl, R+1, le_rfl, 1, by norm_num,
      (Eventually.of_forall fun n => Or.inr (Or.inl (rows_of_field K h B n))).frequently⟩
  intro alt
  by_contra hb
  obtain ⟨D,hd⟩ := no_late_box K hb
  obtain ⟨_,_,_,b₀,A,_,ha⟩ := joint_failure K hb B (show (1:ℝ) ≤ 1 from le_rfl)
  apply hb
  apply hscore
  intro κ hk _
  obtain ⟨r,hr⟩ := exists_nat_gt (max A (1/κ))
  let R := max (max D b₀) r
  obtain ⟨b,hb',C,hC,δ,hδ,hf⟩ := alt R
  have hd' : D ≤ R := by unfold R; omega
  have h₀ : b₀ ≤ b := by unfold R at hb'; omega
  have hr' : (r:ℝ) ≤ R := Nat.cast_le.mpr (by unfold R; omega)
  have hc : A < C := by linarith only [(le_max_left _ _).trans_lt hr,hr',hC]
  have hk' : 1 / ((R:ℝ)+1) ≤ κ := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < R+1), mul_comm, ← div_le_iff₀ hk]
    linarith only [(le_max_right _ _).trans_lt hr,hr']
  refine ⟨δ,hδ,?_⟩
  intro t
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨n,hs,hn,hf',_,hg,hv⟩ :=
    (hf.and_eventually ((eventually_ge_atTop m).and (hd.and (ha b h₀ C hc)))).exists
  rcases hs with ⟨H,hu,_,hp⟩ | h | h | ⟨u,hnu,hw⟩
  · exact (hf' H (hd'.trans hu) _ hp).elim
  · exact (hg h).elim
  · exact (hv.not_ge h).elim
  · have hu : 0 ≤ u := (Nat.cast_nonneg n).trans hnu
    exact ⟨u,hm.le.trans ((Nat.cast_le.mpr hn).trans hnu),hu,
      hw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk' hu))⟩

/-- The integer baseline and the field coefficients in the same dyadic shell. -/
theorem four_centered (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ FourVisits K
      (fun m => ∑ i ∈ cellIndices m, centeredDedekindPrimeScore K i) B pick :=
  four_visits_iff K (dedekindZetaRH_of_centered_primeArea K) B pick

theorem split_area_field [IsGalois ℚ K] (h : CofinalPositiveCellArea (centeredSplitPrimeCellScore K)) :
    DedekindZetaRH K :=
  dedekindZetaRH_of_centered_primeArea K
    ((cofinalPositiveCellArea_congr
      (fun _ hm => centeredDedekindPrimeCellSum_eq_splitPrimeCellScore K hm)).mpr h)

/-- For a Galois field, integrate signed cells using only the integer count
and the log mass of completely split primes. -/
theorem four_split [IsGalois ℚ K] (B : ℕ → ℕ) (pick : ∀ n, Row n → ℕ → Bool) :
    DedekindZetaRH K ↔ FourVisits K (centeredSplitPrimeCellScore K) B pick :=
  four_visits_iff K (split_area_field K) B pick

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.four_centered
#print axioms FieldTarget.CylinderThesis.four_split
