import FixedDottieRational

/-!
# Uniform cutoffs on finite grids and the cofinal rational criterion

A finite grid admits one order m and one cutoff S for all disks. In fact
every sufficiently large pair works. Even the diagonal m = S is enough.
-/

namespace FieldTarget.FixedDottieMesh

open Filter ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K] (B : ℚ)

/-- One measured order and one Mellin cutoff certify all the addresses at once. -/
theorem clear_iff_eventually_covered (hB0 : 0 ≤ B) (hB : fieldCap K ≤ B) (N H : ℕ) :
    Clear K N H ↔ ∀ᶠ p : ℕ × ℕ in atTop, ∀ a ∈ grid N H, Covered K a B p.1 p.2 := by
  constructor
  · intro h
    exact (Finset.eventually_all (grid N H)).mpr (fun a ha => eventually_covered K a B hB0 (h a ha))
  · intro h
    obtain ⟨p, hp, hall⟩ := ((eventually_ge_atTop ((0,1) : ℕ × ℕ)).and h).exists
    exact fun a ha => covered_sound K a B hB hp.2 (hall a ha)

theorem clear_iff_covered (hB0 : 0 ≤ B) (hB : fieldCap K ≤ B) (N H : ℕ) :
    Clear K N H ↔ ∃ m S : ℕ, 1 ≤ S ∧ ∀ a ∈ grid N H, Covered K a B m S := by
  constructor
  · intro h
    have hall := (clear_iff_eventually_covered K B hB0 hB N H).mp h
    obtain ⟨p, hp, hg⟩ := ((eventually_ge_atTop ((0,1) : ℕ × ℕ)).and hall).exists
    exact ⟨p.1, p.2, hp.2, hg⟩
  · rintro ⟨m, S, hS, hg⟩ a ha
    exact covered_sound K a B hB hS (hg a ha)

/-- Both dimensions may use the very same increasing integer. -/
theorem clear_iff_diagonal (hB0 : 0 ≤ B) (hB : fieldCap K ≤ B) (N H : ℕ) :
    Clear K N H ↔ ∀ᶠ t : ℕ in atTop, ∀ a ∈ grid N H, Covered K a B t t := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := eventually_atTop.mp ((clear_iff_eventually_covered K B hB0 hB N H).mp h)
    exact eventually_atTop.mpr ⟨max p.1 p.2, fun t ht => hp (t,t) (max_le_iff.mp ht)⟩
  · intro h
    obtain ⟨t, ht, hg⟩ := ((eventually_ge_atTop 1).and h).exists
    exact fun a ha => covered_sound K a B hB ht (hg a ha)

/-- A cofinal collection of rationally checked grids, with the analytic
enclosures recorded in Covered, characterizes the field's RH predicate. -/
theorem rh_iff_rational (hB0 : 0 ≤ B) (hB : fieldCap K ≤ B) :
    DedekindZetaRH K ↔ CofinalBoxes (fun N H =>
      ∃ m S : ℕ, 1 ≤ S ∧ ∀ a ∈ grid N H, Covered K a B m S) :=
  cofinal_criterion K (fun N H => (clear_iff_covered K B hB0 hB N H).mpr)
    (fun h N H => (clear_iff_covered K B hB0 hB N H).mp (clear_of_rh K h N H))

/-- It also suffices to run through square boxes and the diagonal of the
two truncation parameters within each box. -/
theorem rh_iff_rational_diagonal (hB0 : 0 ≤ B) (hB : fieldCap K ≤ B) :
    DedekindZetaRH K ↔ ∀ n : ℕ, ∀ᶠ t : ℕ in atTop, ∀ a ∈ grid n n, Covered K a B t t := by
  refine ⟨fun h n => (clear_iff_diagonal K B hB0 hB n n).mp (clear_of_rh K h n n), ?_⟩
  intro h
  exact rh_of_cofinal_clear K fun n =>
    ⟨n, le_rfl, n, le_rfl, (clear_iff_diagonal K B hB0 hB n n).mpr (h n)⟩

end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.clear_iff_eventually_covered
#print axioms FieldTarget.FixedDottieMesh.clear_iff_covered
#print axioms FieldTarget.FixedDottieMesh.clear_iff_diagonal
#print axioms FieldTarget.FixedDottieMesh.rh_iff_rational
#print axioms FieldTarget.FixedDottieMesh.rh_iff_rational_diagonal
