import FixedDottieCheck
import FixedDottiePrecision

/-!
# The whole-grid Boolean check and the analytic obligations on its inputs

The same rational B serves every grid. For each box the finite records
may be chosen with one common order, cutoff and precision. The proof keeps
the bound on B and the accuracy of those records as explicit hypotheses.
-/

namespace FieldTarget.FixedDottieMesh

open Filter ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K] {N H m S n : ℕ}

/-- Information about the input measurements required in addition to checkGrid. -/
def Measured (S n : ℕ) (D : GridData N H m) : Prop :=
  ∀ a : ↥(grid N H), NearMoments K a.val m S n (D a).A

variable (B : ℚ)

theorem checked_grid_sound (hB : twoCap K ≤ B) {D : GridData N H m}
    (ha : Measured K S n D) (hp : checkGrid N H m S n B D = true) :
    Clear K N H := by
  intro a h
  exact checkAt_sound K B hB (ha ⟨a,h⟩) ((checkGrid_iff _ _ _ _ _ _ _).mp hp ⟨a,h⟩)

theorem stable_grid_data (h : ∀ a ∈ grid N H, Stable K a B m S n) :
    ∃ D : GridData N H m, Measured K S n D ∧ checkGrid N H m S n B D = true := by
  have hex (a : ↥(grid N H)) : ∃ R : DiskRecord m,
      NearMoments K a.val m S n R.A ∧ checkAt a.val B S n R.A R.b = true := by
    obtain ⟨d, b, hb⟩ := h a.val a.property
    have ha := dyadic_near K a.val m S n
    exact ⟨⟨d, b, _⟩, ha, hb _ ha⟩
  obtain ⟨D, hD⟩ := Classical.axiomOfChoice hex
  exact ⟨D, fun a => (hD a).1, (checkGrid_iff _ _ _ _ _ _ _).mpr (fun a => (hD a).2)⟩

theorem clear_iff_checked_grid (hB : twoCap K ≤ B) (N H : ℕ) :
    Clear K N H ↔ ∃ (t : ℕ) (D : GridData N H t),
      Measured K t t D ∧ checkGrid N H t t t B D = true := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := eventually_atTop.mp ((clear_iff_eventually_stable K B hB N H).mp h)
    let t := max p.1 (max p.2.1 p.2.2)
    have ht : p ≤ (t,t,t) := ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
    exact ⟨t, stable_grid_data K B (hp (t,t,t) ht)⟩
  · rintro ⟨t, D, ha, hp⟩
    exact checked_grid_sound K B hB ha hp

/-- The quantified criterion with a fixed user-supplied field bound. -/
theorem rh_iff_checked_grid (hB : twoCap K ≤ B) :
    DedekindZetaRH K ↔ ∀ k : ℕ, ∃ (t : ℕ) (D : GridData k k t),
      Measured K t t D ∧ checkGrid k k t t t B D = true := by
  refine ⟨fun h k => (clear_iff_checked_grid K B hB k k).mp (clear_of_rh K h k k), ?_⟩
  intro h
  exact rh_of_cofinal_clear K fun k =>
    ⟨k, le_rfl, k, le_rfl, (clear_iff_checked_grid K B hB k k).mpr (h k)⟩

/-- The cap can also be chosen once before any grid size is specified. -/
theorem rh_iff_exists_checked_grid :
    DedekindZetaRH K ↔ ∃ B : ℚ, twoCap K ≤ B ∧
      ∀ k : ℕ, ∃ (t : ℕ) (D : GridData k k t),
        Measured K t t D ∧ checkGrid k k t t t B D = true := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_nat_gt (twoCap K)
    have hB : twoCap K ≤ ((b : ℚ) : ℝ) := by simpa using hb.le
    exact ⟨b, hB, (rh_iff_checked_grid K b hB).mp h⟩
  · rintro ⟨b, hb, h⟩
    exact (rh_iff_checked_grid K b hb).mpr h

end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.checked_grid_sound
#print axioms FieldTarget.FixedDottieMesh.stable_grid_data
#print axioms FieldTarget.FixedDottieMesh.clear_iff_checked_grid
#print axioms FieldTarget.FixedDottieMesh.rh_iff_checked_grid
#print axioms FieldTarget.FixedDottieMesh.rh_iff_exists_checked_grid
