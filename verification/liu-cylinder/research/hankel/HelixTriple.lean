import HelixSharp
import HelixSilentSeries

/-! The minimum excess for one grid is itself a population. It counts the
permanently equal grids on one fewer axis at triple the original height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N : ℕ}

def pulseAtThree : ArithmeticFunction ℤ := ⟨fun n => if n = 3 then 1 else 0,by decide⟩

theorem divisor_product (f g : ArithmeticFunction ℤ) (n : ℕ) :
    (f*g) n = ∑ t ∈ n.divisors, f t * g (n/t) := by
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)

theorem pulse_triple (f : ArithmeticFunction ℤ) (hN : 0 < N) :
    (pulseAtThree * f) (3*N) = f N := by
  have h3 : 3 ∈ (3*N).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by positivity⟩
  rw [divisor_product]
  simp [pulseAtThree,h3,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem silent_arithmetic (d : ℕ) (hN : 0 < N) :
    (pulseAtThree * (zeta : ArithmeticFunction ℤ)^(d+1)) N = equalCount d N := by
  induction d generalizing N with
  | zero =>
    rw [pow_one,coe_mul_zeta_apply,quiet_start hN]
    simp [pulseAtThree,Nat.mem_divisors,hN.ne']
  | succ d ih =>
    rw [pow_succ,← mul_assoc,coe_mul_zeta_apply,quiet_step d hN,Nat.cast_sum]
    exact sum_congr rfl fun _ ht => ih (Nat.pos_of_mem_divisors ht)

theorem quiet_floor (d : ℕ) (hN : 0 < N) :
    (equalCount d (3*N) : ℤ) = floorCount (d+1) N := by
  rw [← silent_arithmetic d (by positivity),pulse_triple _ hN,floor_zeta]

theorem threefold_bound {ps qs : List ℕ} (hi : independent ps) (hj : independent qs)
    (hd : ps.length = qs.length + 1) (hN : 0 < N) :
    let g := ((shade ps N (0 < ·)).ncard : ℤ) - (shade ps N (· < 0)).ncard
    let q := ((silent qs (3*N)).ncard : ℤ)
    q ≤ g ∧ (q = g ↔ thin N) := by
  dsimp only
  rw [excess_read hi hN,hd,silent_count hj (by positivity),quiet_floor _ hN]
  exact ⟨excess_bound _ hN,sharp_iff _ hN⟩

#print axioms quiet_floor
#print axioms threefold_bound
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
