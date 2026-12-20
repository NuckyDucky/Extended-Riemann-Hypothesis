import HelixExtrapolate

/-! One scalar trace, including every possible start with equal counts. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}
abbrev Trace (d : ℕ) := (Fin d → ℕ) → ℤ

/-- Keep one ellipse throughout. The reader is not told which one. -/
def allTraces (ps : List ℕ) (N : ℕ) : Set (Trace ps.length) :=
  ((fun g j => (g j).1) '' grids ps N) ∪ ((fun g j => (g j).2) '' grids ps N)

theorem traces_finite (hi : independent ps) (hN : 0 < N) : (allTraces ps N).Finite := by
  have hf : (grids ps N).Finite := by
    rw [grids_image hi hN]
    exact (finite_marks _ hN).image _
  exact (hf.image _).union (hf.image _)

def model (N : ℕ) (x : Fin d → ℕ) (a u : ℤ) (f : Trace d) : Prop :=
  weight x ∣ N ∧ 0 < a ∧ a * weight x = 2 * (N:ℤ) ∧
    ∀ j, 3*f j = level a x (chi (weight (x+j)) * u) j

theorem trace_model (hi : independent ps) (hN : 0 < N) {f : Trace ps.length}
    (hf : f ∈ allTraces ps N) : ∃ x a u, model N x a u f := by
  have rep : ∃ g ∈ grids ps N, ∃ c : ℤ, ∀ j,
      3*f j = pairMass (g j) + c * pairDiff (g j) := by
    rcases hf with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
    · exact ⟨g,hg,2,fun j => by simp only [pairMass,pairDiff]; ring⟩
    · exact ⟨g,hg,-1,fun j => by simp only [pairMass,pairDiff]; ring⟩
  obtain ⟨g,hg,c,hc⟩ := rep
  rw [grids_image hi hN] at hg
  obtain ⟨r,hr,rfl⟩ := hg
  obtain ⟨a,ha,he⟩ := height_scale hi hN hr
  refine ⟨r.1,a,c*r.2,?_,ha,?_,fun j => ?_⟩
  · obtain ⟨b,t,h,_⟩ := hr
    exact ⟨b*t,by rw [← mul_assoc,h]⟩
  · simpa using (he 0).symm.trans (start_mass hi hN hr)
  · rw [hc,he,(read_shift hi hN hr j).2,level]
    ring

def phase (e : Fin d → ℕ) (f : Trace d) : Trace d := fun z => f (e+turns z)

theorem phase_model {x : Fin d → ℕ} {a u : ℤ} {f : Trace d} (hf : model N x a u f)
    (e z : Fin d → ℕ) :
    3*phase e f z = level a x (chi (weight (x+e)) * u) (e+turns z) := by
  rw [phase,hf.2.2.2,← add_assoc, same_phase]

theorem phase_affine {x : Fin d → ℕ} {a u : ℤ} {f : Trace d} (hf : model N x a u f)
    (e z : Fin d → ℕ) (i : Fin d) :
    ∃ c k : ℤ, ∀ n : ℕ, 3*phase e f (Function.update z i n) = c*n+k := by
  let q := ∏ j ∈ univ.erase i, ((x+e) j+3*z j)
  refine ⟨3*a*q,a*(x+e) i*q+chi (weight (x+e))*u,fun n => ?_⟩
  rw [phase_model hf,level,← add_assoc,weight_on_line]
  dsimp only [q]
  push_cast
  ring

#print axioms traces_finite
#print axioms trace_model
#print axioms phase_model
#print axioms phase_affine
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
