import HelixVisitCapacity
import HelixColorPi

/-! The maximum and the negative count have the same Stirling normalization. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


open Filter Topology Real SuperZeta MemeFrame

/-- Dimensions attainable at height 12 using m fixed visits and primes above K. -/
def reachableAxes (m K : ℕ) : Set ℕ :=
  {n | ∃ ps : List ℕ, ps.length = n ∧ independent ps ∧ (∀ p ∈ ps, K < p) ∧
    ∃ q : Fin m → Fin ps.length → ℕ, separates ps 6 q}

def axisMaximum (m K : ℕ) : ℕ := sSup (reachableAxes m K)

theorem greatest_dimension (K : ℕ) (hm : 2 ≤ m) :
    IsGreatest (reachableAxes m K) (m.choose (m/2)) := by
  have hdim : 2 ≤ m.choose (m/2) := by
    have h := Nat.choose_le_middle 1 m
    rw [Nat.choose_one_right] at h
    exact hm.trans h
  constructor
  · obtain ⟨ps,hl,hi,hK⟩ := FieldTarget.CylinderThesis.Ellipse.supply (m.choose (m/2)) K
    exact ⟨ps,hl,hi,hK,(capacity_twelve hi (by omega)).mpr hl.le⟩
  · rintro n ⟨ps,rfl,hi,_,q,hq⟩
    have h := visit_bound hi (by decide : 0 < 6) (by decide +kernel) (by decide +kernel) hq
    simpa using h

theorem maximum_even (K : ℕ) (hd : 0 < d) :
    axisMaximum (2*d) K = d.centralBinom := by
  have h := (greatest_dimension (m:=2*d) K (by omega)).csSup_eq
  rw [show 2*d/2 = d by omega] at h
  exact h

/-- On d axes, count the grids with negative residual sign at height 4·3^d.
This equals the largest dimension resolved by 2d fixed visits at height 12. -/
theorem maximum_negative (K : ℕ) {ps : List ℕ} (hi : independent ps) (hd : 0 < ps.length) :
    axisMaximum (2*ps.length) K = negative ps ∧ axisMaximum (2*ps.length) K = contrast ps := by
  rw [maximum_even K hd,negative_exact hi,contrast_exact hi hd]
  exact ⟨rfl,rfl⟩

/-- The same normalized limit works for an arbitrary moving prime cutoff. -/
theorem maximum_pi (K : ℕ → ℕ) :
    Tendsto (fun d => piRead d (axisMaximum (2*d) (K d))) atTop (𝓝 π) := by
  refine count_to_pi _ ?_
  intro d hd
  rw [maximum_even (K d) hd]
  rfl

#print axioms greatest_dimension
#print axioms maximum_even
#print axioms maximum_negative
#print axioms maximum_pi
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
