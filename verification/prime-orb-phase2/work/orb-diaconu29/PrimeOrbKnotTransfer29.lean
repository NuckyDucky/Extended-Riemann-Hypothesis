import PrimeOrbSignedKnot29
import PrimeOrbKnotCover29
import PrimeOrbKnotSign29

/-! Finite signed version of the downward-knot transfer. -/
noncomputable section
namespace PrimeOrb.Knot
open Finset FieldTarget.CylinderThesis.TurnPulse
open FieldTarget.Spire FieldTarget.Spire.Second
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ι : Type*} {u x v p r L R κ M : ℝ} (S : Finset ι) (P a : ι → ℝ)

theorem tilted (β : ℝ) {y : ℝ} (hy : 0 < y) (hp : ∀ i ∈ S, 0 < P i) :
    signal S P a (Real.exp (-β)) y =
    ∑ i ∈ S, a i * (Real.exp (Real.log (y/P i)/2) * overlap β (Real.log (y/P i))) := by
  refine sum_congr rfl fun i hi => ?_
  rw [pulse,Real.exp_log (div_pos hy (hp i hi))]

theorem locate {b : ℝ} (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (hb : b ∈ down S P a r) :
    ∃ i ∈ S, (0 < a i ∧ b = P i) ∨ (a i < 0 ∧ (b = r * P i ∨ b = P i / r)) :=
  KnotSign.locate S P a hr hr' hp (mem_filter.mp hb).2

def within (F : ℝ → ℝ) (κ M y : ℝ) : Prop := F y ≤ κ*y + M*Real.sqrt y

theorem transfer (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (hl : 0 ≤ L) (hle : L ≤ R) (hm : 0 ≤ M) :
    (∀ x ∈ Set.Icc L R, within (signal S P a r) κ M x) ↔
      within (signal S P a r) κ M L ∧ within (signal S P a r) κ M R ∧
      ∀ b ∈ down S P a r, b ∈ Set.Icc L R → within (signal S P a r) κ M b := by
  constructor
  · exact fun h => ⟨h L ⟨le_rfl,hle⟩, h R ⟨hle,le_rfl⟩,fun b _ hb => h b hb⟩
  · rintro ⟨left,right,knots⟩
    exact KnotCover.transfer _ _ L R κ M hl hle hm left right knots
      (fun _ _ _ _ hu hv _ => chord S P a hr hr' hp hu hv)

theorem positive_centers (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hl : 0 ≤ L) (hle : L ≤ R) (hm : 0 ≤ M)
    (left : within (signal S P a r) κ M L) (right : within (signal S P a r) κ M R)
    (test : ∀ i ∈ S, 0 < a i → P i ∈ Set.Icc L R → within (signal S P a r) κ M (P i)) :
    ∀ x ∈ Set.Icc L R, within (signal S P a r) κ M x := by
  refine (transfer S P a hr hr' hp hl hle hm).mpr ⟨left,right,?_⟩
  intro b hb inside
  obtain ⟨i,hi,⟨pos,rfl⟩|⟨neg,_⟩⟩ := locate S P a hr hr' hp hb
  · exact test i hi pos inside
  · exact ((ha i hi).not_gt neg).elim

/-- An isolated upward bend pays its whole amount at once. -/
theorem isolated (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (hu : u < x) (hv : x < v) (hx : x ∈ breaks S P r)
    (only : ∀ b ∈ breaks S P r, u < b → b < v → b = x) :
    (strokePair (signal S P a r) u x v).imI =
      slopeJump S P a r x * ((x-u)*(v-x)) := by
  rw [area_sum S P a hr hr' hp hu.le hv.le, Finset.sum_eq_single_of_mem x hx]
  · rw [kernel, ite_eq_left ⟨hu,hv⟩,min_self,max_self]
  · intro b hb ne
    rw [kernel,ite_eq_right (fun h => ne (only b hb h.1 h.2)),mul_zero]

theorem mixed (F : ℝ → ℝ) (u x v : ℝ) :
    (stroke (jump (u,F u) (x,F x)) * stroke (jump (x,F x) (v,F v))).snd.snd.imI =
      2 * gap F u x v := by
  rw [← oriented,stroke_eq,stroke_eq,jet_mul]
  simp only [one_mul,mul_one,zero_add,add_zero,two_mul]
  rfl
end PrimeOrb.Knot
end
#print axioms PrimeOrb.Knot.tilted
#print axioms PrimeOrb.Knot.locate
#print axioms PrimeOrb.Knot.transfer
#print axioms PrimeOrb.Knot.positive_centers
#print axioms PrimeOrb.Knot.isolated
#print axioms PrimeOrb.Knot.mixed

