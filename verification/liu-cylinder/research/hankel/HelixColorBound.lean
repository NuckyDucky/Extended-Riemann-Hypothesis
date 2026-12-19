import HelixBinaryMass

/-! A uniform finite bound for the color in a scalar visit. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem chi_bound (t : ℕ) : |chi t| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

theorem small_color {r : Mark d} (hr : r ∈ marks d N) (hN : 0 < N)
    {c : ℤ} (hc : |c| ≤ 2) : |c * r.2| * (weight r.1 : ℤ) ≤ 4 * (N:ℤ) := by
  obtain ⟨b,t,h,he⟩ := hr
  have hb : weight r.1 * b ≤ N :=
    Nat.le_of_dvd hN ⟨t,h.symm⟩
  have h1 : |r.2| ≤ 2 * (b:ℤ) := by
    rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*(b:ℤ))]
    simpa using mul_le_mul_of_nonneg_left (chi_bound t) (by positivity : (0:ℤ) ≤ 2*(b:ℤ))
  rw [abs_mul]
  calc
    _ ≤ 2 * (2 * (b:ℤ)) * (weight r.1 : ℤ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc h1 (abs_nonneg _) (by decide)) (by positivity)
    _ = 4 * (↑(weight r.1 * b) : ℤ) := by push_cast;ring
    _ ≤ _ := by gcongr

/-- Keep the coefficient bound when passing from either label to the scalar model. -/
theorem bounded_trace (hi : independent ps) (hN : 0 < N) {f : Trace ps.length}
    (hf : f ∈ allTraces ps N) : ∃ x a u, model N x a u f ∧ |u| * (weight x : ℤ) ≤ 4 * (N:ℤ) := by
  have rep : ∃ g ∈ grids ps N, ∃ c : ℤ, |c| ≤ 2 ∧ ∀ j,
      3*f j = pairMass (g j) + c * pairDiff (g j) := by
    rcases hf with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
    · exact ⟨g,hg,2,by decide,fun j => by simp only [pairMass,pairDiff]; ring⟩
    · exact ⟨g,hg,-1,by decide,fun j => by simp only [pairMass,pairDiff]; ring⟩
  obtain ⟨g,hg,c,hcb,hc⟩ := rep
  rw [grids_image hi hN] at hg
  obtain ⟨r,hr,rfl⟩ := hg
  obtain ⟨a,ha,he⟩ := height_scale hi hN hr
  refine ⟨r.1,a,c*r.2,⟨?_,ha,?_,fun j => ?_⟩,small_color hr hN hcb⟩
  · obtain ⟨b,t,h,_⟩ := hr
    exact ⟨b*t,by rw [← mul_assoc,h]⟩
  · simpa using (he 0).symm.trans (start_mass hi hN hr)
  · rw [hc,he,(read_shift hi hN hr j).2,level]
    ring


theorem shifted_bound {x : Fin d → ℕ} {u : ℤ} (hp : 0 < weight x)
    (h : |u| * (weight x : ℤ) ≤ 24)
    (e : Fin d → ℕ) : |chi (weight (x+e)) * u| * (↑(∏ i ∈ switched e, x i) : ℤ) ≤ 24 := by
  have h0 : |chi (weight (x+e)) * u| ≤ |u| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (chi_bound (weight (x+e))) (abs_nonneg u)
  have hx := Nat.le_of_dvd hp (switched_dvd x e)
  exact (mul_le_mul h0 (by exact_mod_cast hx) (by positivity) (abs_nonneg _)).trans h

#print axioms small_color
#print axioms bounded_trace
#print axioms shifted_bound
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
