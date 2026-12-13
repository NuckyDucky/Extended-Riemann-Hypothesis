import Lib.Analytic.QuadraticTwist.ZeroFreeTwist

namespace ERH.ExternalResearch.Holtz

open Nat Complex DirichletCharacter

theorem admissibleClass_unit : IsUnit (9239 : ZMod 18480) :=
  (ZMod.isUnit_iff_coprime 9239 18480).mpr (by decide)

theorem admissibleClass_conditions (d : Primes)
    (hd : (d.1 : ZMod 18480) = (9239 : ZMod 18480)) :
    d.1 % 8 = 7 ∧ (18480 : ℕ).Coprime d.1 := by
  have hmod := (ZMod.natCast_eq_natCast_iff' d.1 9239 18480).mp hd
  have hu : IsUnit (d.1 : ZMod 18480) := hd ▸ admissibleClass_unit
  constructor
  · norm_num at hmod
    omega
  · exact ((ZMod.isUnit_iff_coprime d.1 18480).mp hu).symm

/-- The Holtz congruence class supplies a single twist simultaneously
avoiding the proposed pole and the real interval to its right. -/
theorem admissible_twist_avoids_pole_and_real_interval
    (ρ : ℂ) (hβ : 1 / 2 < ρ.re) :
    ∃ d : Primes, (d.1 : ZMod 18480) = (9239 : ZMod 18480) ∧
      ∀ χ : DirichletCharacter ℂ 18480,
        entireL (quadTwist χ d.1) ρ ≠ 0 ∧
        ∀ t : ℝ, ρ.re ≤ t → entireL (quadTwist χ d.1) (t : ℂ) ≠ 0 := by
  obtain ⟨d, hd, hgood⟩ := exists_entireL_quadTwist_ne_zero
    (N := 18480) |ρ.im| hβ admissibleClass_unit
    (fun d hd => admissibleClass_conditions d hd)
  refine ⟨d, hd, fun χ => ⟨hgood χ ρ le_rfl le_rfl, ?_⟩⟩
  intro t ht
  exact hgood χ (t : ℂ) (by simpa only [Complex.ofReal_re] using ht) (by simp)

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.admissibleClass_unit
#print axioms ERH.ExternalResearch.Holtz.admissibleClass_conditions
#print axioms ERH.ExternalResearch.Holtz.admissible_twist_avoids_pole_and_real_interval
