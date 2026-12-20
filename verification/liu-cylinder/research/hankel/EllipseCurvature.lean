import EllipseTriple
import EllipseRise

/-!
The second ellipse can be read on the first. The missing predecessor
contributes zero when the level is not divisible by the chosen multiplier.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse

def previous (q n : ℤ) : ℤ := if q ∣ n then reps A (n/q) else 0
def neighbors (q n : ℤ) := reps A (q*n) + previous q n
def bend (q n : ℤ) := 2*reps A n - neighbors q n

theorem previous_eq {q : ℤ} (hq : q ≠ 0) (n : ℤ) :
    previous q n = ((common q A n).ncard:ℤ) := by
  by_cases hn : q ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [previous,ite_eq_left (dvd_mul_right q m),Int.mul_ediv_cancel_left _ hq,
      (overlap_count q hq A (A_scale q) m).1]
  · simp [previous,hn,(overlap_count q hq A (A_scale q) n).2 hn]

theorem curvature {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    neighbors q n = 2 * reps B n ∧ bend q n = 2 * diff n ∧
      reps A n + neighbors q n = mass n := by
  have he := (h n).1
  unfold bend neighbors diff mass
  rw [previous_eq hq]
  omega

theorem two_samples {q n : ℤ} (hq : q ≠ 0) (h : Balance q) (hn : ¬ q ∣ n) :
    reps A (q*n) = 2 * reps B n ∧ 2 * reps A n - reps A (q*n) = 2 * diff n ∧
      reps A n + reps A (q*n) = mass n := by
  simpa [bend,neighbors,previous,hn] using curvature hq h n

theorem same_neighbors (n : ℤ) : neighbors 2 n = neighbors 3 n := by
  rw [(curvature (by decide) two_balance n).1,(curvature (by decide) three_balance n).1]

theorem rectangle (n : ℤ) (h₂ : ¬2 ∣ n) (h₃ : ¬3 ∣ n) :
    reps A (2*n) = reps A (3*n) ∧
    reps A (6*n) = 2 * reps A n + reps A (2*n) := by
  have h₂' : ¬2 ∣ (3*n) := by omega
  have h₁ := (two_samples (by decide) two_balance h₂).1
  have h₂₃ := (two_samples (by decide) two_balance h₂').1
  have h₄ := (two_samples (by decide) three_balance h₃).1
  have h₅ := (three_balance n).2
  rw [(overlap_count 3 (by decide) B (B_scale 3) n).2 h₃] at h₅
  rw [show (6:ℤ)*n = 2*(3*n) by ring]
  omega

#print axioms curvature
#print axioms two_samples
#print axioms same_neighbors
#print axioms rectangle
end FieldTarget.CylinderThesis.Ellipse
