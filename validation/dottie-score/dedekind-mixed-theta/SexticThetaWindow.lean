import SexticThetaRoot
import Discriminant23OrderedSpectrum

/-! Read the two-cutoff complete-split mass through the positive theta row
of the discriminant -23 sextic. The cofinal estimate remains a hypothesis. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture FieldTarget Finset NumberField RampPrimeWindow Set

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

noncomputable section

open scoped Classical in
def thetaCompleteSplitMass (x : ℝ) : ℝ :=
  twoCutoffPrimeMass ((relativeGoodSplitPrimes F23 L23 ⌊2*x⌋₊).filter
    (fun p ↦ sexticPrimeCodeCount p = 3)) x

theorem thetaCompleteSplitMass_eq (x : ℝ) :
    thetaCompleteSplitMass x = classCompleteSplitMass x := by
  classical
  unfold thetaCompleteSplitMass classCompleteSplitMass
  congr 1
  apply Finset.filter_congr
  intro p hp
  obtain ⟨_, hGood, hF⟩ := Finset.mem_filter.mp hp
  have h23 : p ≠ 23 := by
    rintro rfl
    apply hGood.2.1
    rw [discriminant23_quadratic_discriminant]
    norm_num
  have hCount := discriminant23CubicRootCount_eq_split_indicators hGood.1 h23
  rw [ite_eq_left hF] at hCount
  rw [sexticPrimeCodeCount_eq_rootCount hGood.1]
  by_cases hL : rationalPrimeSplitsCompletely L23 p <;> simp [hL] at hCount ⊢ <;> omega

def CofinalThetaSplitMassLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
      classBasePrimeMass (Real.exp u) / 3 - C * Real.exp ((1 / 2 + ε) * u) ≤
        thetaCompleteSplitMass (Real.exp u)

theorem cofinalThetaSplitMassLower_iff :
    CofinalThetaSplitMassLower ↔ CofinalCompleteSplitMassLower := by
  simp only [CofinalThetaSplitMassLower, CofinalCompleteSplitMassLower, thetaCompleteSplitMass_eq]

theorem discriminant23RH_of_mod23_and_thetaMass
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hMass : CofinalThetaSplitMassLower) : DedekindZetaRH L23 :=
  discriminant23RH_of_mod23_and_completeSplitMassLower hD (cofinalThetaSplitMassLower_iff.mp hMass)

theorem paintedSextic_ne_zero_of_thetaMass {D : Set ℂ} {Address : Type*}
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hMass : CofinalThetaSplitMassLower) (chart : D ≃ Address) (w : D)
    (hlo : 1 / 2 < w.val.re) (hhi : w.val.re < 1) :
    paintedCompletedQuotient F23 L23 chart (chart w) ≠ 0 :=
  paintedSextic_ne_zero_of_cofinal_completeSplitMassLower hD
    (cofinalThetaSplitMassLower_iff.mp hMass) chart w hlo hhi

end

#print axioms thetaCompleteSplitMass_eq
#print axioms cofinalThetaSplitMassLower_iff
#print axioms discriminant23RH_of_mod23_and_thetaMass
#print axioms paintedSextic_ne_zero_of_thetaMass

end SuperZetaResearch.Discriminant23SplitMass
