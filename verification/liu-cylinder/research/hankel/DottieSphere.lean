import DottieDimensions

/-!
For every positive height there are fixed spheres at arbitrarily high
sine lobes. The two-slot rule is unchanged as the number of coordinates grows.
A two-round reading of a transverse vector uses d squares, d-1 mixed squares,
and one sign. The zero vector is admitted.
-/
noncomputable section
namespace FieldTarget.Spire.Radial
open Finset
open FieldTarget.CylinderThesis.Triad (paint s s_pos)

variable {ι : Type*} [Fintype ι]

def size (v : ι → ℝ) := ∑ i, v i ^ 2

theorem sphere_nonempty [Nonempty ι] {q : ℝ} (hq : 0 < q) :
    ∃ v : ι → ℝ, size v = q := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨fun j => if i = j then √q else 0,?_⟩
  unfold size
  rw [sum_eq_single i]
  · simp [Real.sq_sqrt hq.le]
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem any_height [Nonempty ι] (Y M : ℝ) (hy : 0 < Y) :
    ∃ r : ℝ, M < r ∧ 0 < r ^ 2 - rise r ^ 2 ∧
      (∃ v : ι → ℝ, size v = r^2 - rise r ^ 2) ∧
      ∀ v : ι → ℝ, size v = r^2 - rise r ^ 2 →
        let z := diag (rise r) v
        rad size z = r ∧ T Y size z = z ∧ pair Y size (z,z) = (z,z) := by
  obtain ⟨r,hm,hr,hs,hY,hq⟩ := high_level Y M hy
  refine ⟨r,hm,hq,sphere_nonempty hq,?_⟩
  intro v hv
  have h := diagonal hr hs.ne' size v hv
  rw [hY] at h
  refine ⟨?_,h,Prod.ext h h⟩
  dsimp only [rad,diag]
  rw [hv,show rise r ^ 2 + (r^2-rise r ^ 2) = r^2 by ring,Real.sqrt_sq hr.le]

omit [Fintype ι] in
theorem distinct (a b : ℝ) (v w : ι → ℝ) (h : diag a v = diag b w) :
    a = b ∧ v = w :=
  ⟨congrArg State.x h,congrArg State.t h⟩

def strongest (v : ι → ℝ) (k : ι) := ∀ i, v i ^ 2 ≤ v k ^ 2

theorem pivot [Nonempty ι] (v : ι → ℝ) :
    ∃ k, strongest v k ∧ size v ≤ (Fintype.card ι : ℝ) * v k ^ 2 := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => v i ^ 2) univ_nonempty
  refine ⟨k,fun i => hk i (mem_univ i),?_⟩
  simpa [size] using (sum_le_sum (s:=univ) hk)

theorem mixed {x y u v : ℝ} (ha : x^2 = u^2) (hb : y^2 = v^2)
    (h : paint x y 1 = paint u v 1) : x*y = u*v := by
  change ((x+s*y)/2)^2 = ((u+s*v)/2)^2 at h
  apply mul_left_cancel₀ s_pos.ne'
  linear_combination 2*h - (1/2:ℝ)*ha - (s^2/2)*hb

omit [Fintype ι] in
theorem adaptive {v w : ι → ℝ} {k : ι} (hk : strongest v k)
    (ha : ∀ i, v i ^ 2 = w i ^ 2)
    (hb : ∀ i, i ≠ k → paint (v k) (v i) 1 = paint (w k) (w i) 1)
    (hs : 0 ≤ v k ↔ 0 ≤ w k) : v = w := by
  have e : v k = w k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha k) with h|h
    · exact h
    · rcases le_total 0 (v k) with a|a
      · linarith [hs.mp a]
      · linarith [hs.mpr (by linarith)]
  funext i
  by_cases hiz : v k = 0
  · have h := hk i
    rw [hiz] at h
    have hv : v i = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v i)])
    have hw : w i = 0 := sq_eq_zero_iff.mp (by linarith [ha i,sq_nonneg (w i)])
    exact hv.trans hw.symm
  by_cases hi : i = k
  · exact hi.symm ▸ e
  have h := mixed (ha k) (ha i) (hb i hi)
  rw [← e] at h
  exact mul_left_cancel₀ hiz h

omit [Fintype ι] in
theorem same_adaptive {v w : ι → ℝ} {k : ι} (hk : strongest v k)
    (ha : ∀ i, v i ^ 2 = w i ^ 2)
    (hb : ∀ i, i ≠ k → paint (v k) (v i) 1 = paint (w k) (w i) 1) :
    v = w ∨ v = -w := by
  by_cases h : 0 ≤ v k ↔ 0 ≤ w k
  · exact Or.inl (adaptive hk ha hb h)
  right
  apply adaptive hk
  · intro i
    simpa using ha i
  · intro i hi
    rw [hb i hi,Pi.neg_apply,Pi.neg_apply,FieldTarget.CylinderThesis.Triad.antipodes]
  · simp only [Pi.neg_apply]
    have he := ha k
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with a|a
    · exact False.elim (h (by rw [a]))
    · rw [a]

#print axioms any_height
#print axioms pivot
#print axioms adaptive
#print axioms same_adaptive
end FieldTarget.Spire.Radial
