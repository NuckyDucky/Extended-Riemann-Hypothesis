import GreenJoin

/-! The weighted variance numerator, including zero-width cells. -/
namespace GreenWaveEnergy
open Finset
noncomputable section
variable {ι : Type*}

def energy (s : Finset ι) (h x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, h i) * (∑ i ∈ s, h i * (x i)^2) - (∑ i ∈ s, h i * x i)^2

theorem energy_nonneg (s : Finset ι) (h x : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) :
    0 ≤ energy s h x := by
  unfold energy
  apply sub_nonneg.mpr
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s hh
  · exact fun i hi => mul_nonneg (hh i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

/-- The exact remainder is the variance numerator of the unsigned rates. -/
theorem remainder (s : Finset ι) (h x : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) :
    let J := GreenJoin.cost s (fun i => h i * x i)
    energy s h x =
      4 * J * (J + |∑ i ∈ s, h i * x i|) + energy s h (fun i => |x i|) := by
  have mass : (∑ i ∈ s, |h i * x i|) = ∑ i ∈ s, h i * |x i| := by
    apply sum_congr rfl
    intro i hi
    rw [abs_mul, abs_of_nonneg (hh i hi)]
  simp only [GreenJoin.cost, energy, mass, sq_abs]
  nlinarith only [sq_abs (∑ i ∈ s, h i * x i)]

theorem bound (s : Finset ι) (h x : ι → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) :
    let J := GreenJoin.cost s (fun i => h i * x i)
    4 * J * (J + |∑ i ∈ s, h i * x i|) ≤ energy s h x := by
  rw [remainder s h x hh]
  exact le_add_of_nonneg_right (energy_nonneg s h (fun i => |x i|) hh)

/-- Here a,b are widths, u,v signed masses and L,R second moments.
Dividing the numerator by total width gives the centered sum of squares. -/
theorem merge (a b u v L R : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((a+b)*(L+R)-(u+v)^2)/(a+b) =
      (a*L-u^2)/a + (b*R-v^2)/b + a*b/(a+b)*(u/a-v/b)^2 := by
  have hab := add_pos ha hb
  field_simp
  ring

#print axioms energy_nonneg
#print axioms remainder
#print axioms bound
#print axioms merge
end
end GreenWaveEnergy
