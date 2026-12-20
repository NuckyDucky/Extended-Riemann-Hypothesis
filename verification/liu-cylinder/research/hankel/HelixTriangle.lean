import HelixArea

/-!
The horizontal spacing gives the signed area a second use. Knowing the
last height within any interval of K+1 consecutive integers suffices to
recover both of the heights following the first one.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Finset

def openTriangle (K H C L : ℤ) : ℤ × ℤ :=
  let W := K*H + C/(K-1)
  let z := L + (-W-L)%(K+1)
  ((W+z)/(K+1),z)

/-- Exact ambiguity of the signed projection. -/
theorem triangle_fiber {K Y Z Y' Z' : ℤ} (hk : 1 < K) (H : ℤ) :
    (K-1)*(K*(Y-H)-(Z-Y)) = (K-1)*(K*(Y'-H)-(Z'-Y')) ↔
      Z-Z' = (K+1)*(Y-Y') := by
  rw [mul_right_inj' (by omega : K-1 ≠ 0)]
  constructor <;> intro h <;> linear_combination -h

theorem read_triangle {K H Y Z L : ℤ} (hk : 1 < K) (hl : L ≤ Z) (hu : Z ≤ L+K) :
    openTriangle K H ((K-1)*(K*(Y-H)-(Z-Y))) L = (Y,Z) := by
  have he : K*H + ((K-1)*(K*(Y-H)-(Z-Y)))/(K-1) = (K+1)*Y-Z := by
    rw [Int.mul_ediv_cancel_left _ (by omega : K-1 ≠ 0)]
    ring
  have hr : L + (-((K+1)*Y-Z)-L)%(K+1) = Z := by
    rw [show -((K+1)*Y-Z)-L = Z-L+(K+1)*(-Y) by ring,
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  simp only [openTriangle,he,hr,sub_add_cancel,
    Int.mul_ediv_cancel_left _ (by omega : K+1 ≠ 0)]

theorem mass_ceiling {ps : List ℕ} (hi : independent ps) (n : ℤ)
    (k : Fin ps.length → ℕ) : mass (scale ps k*n) ≤ height k * mass n := by
  have hm : ∀ x, 0 ≤ mass x := by intro x; unfold mass reps; positivity
  by_cases hn : n = 0
  · subst n
    rw [mul_zero]
    refine le_mul_of_one_le_left (hm _) ?_
    have : 0 < height k := by unfold height; exact prod_pos fun _ _ => by positivity
    omega
  obtain ⟨m,e,hf,rfl⟩ := strip hi hn
  rw [(after hi hf e k).2,(grid hi hf e).2,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hm m)
  unfold height
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
  push_cast
  nlinarith [show (0:ℤ) ≤ (k i:ℤ) * e i by positivity]

/-- A sufficient bound that uses only the initial reading and the offset. -/
theorem short_triangle {ps : List ℕ} (hi : independent ps) (n : ℤ)
    (k : Fin ps.length → ℕ) (hk : 1 < scale ps k)
    (hu : height (fun i => k i+k i) * mass n ≤ scale ps k) :
    let K := scale ps k
    openTriangle K (mass n) (painted K n) 0 = (mass (K*n),mass (K^2*n)) := by
  intro K
  rw [painted_value]
  refine read_triangle hk (by unfold mass reps; positivity) ?_
  have he := mass_ceiling hi n (fun i => k i+k i)
  rw [scale_add,← sq] at he
  rw [zero_add]
  exact he.trans hu

#print axioms triangle_fiber
#print axioms read_triangle
#print axioms mass_ceiling
#print axioms short_triangle
end FieldTarget.CylinderThesis.Ellipse.Corners
