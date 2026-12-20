import TentAverage

/-!
Signed prefix estimates for the real or any projected coordinate of a row.
The endpoint slope uses the real mass. The two-run test works for *every*
slope, including slopes selected after the row has been measured.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Cell.Prefix
open Finset

theorem recenter {T D Y X b B : ℝ} (hd : 0 < D) (hx : 0 ≤ X) (hxd : X ≤ D)
    (ht : |T - b * D| ≤ B) (hy : |Y - b * X| ≤ B) :
    |Y - T / D * X| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans ht
  have hz : |(T - b * D) * (X / D)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hx hd.le)]
    exact (mul_le_mul_of_nonneg_right ht (div_nonneg hx hd.le)).trans
      (mul_le_of_le_one_right hB ((div_le_one hd).mpr hxd))
  rw [show Y - T / D * X = (Y - b * X) - (T - b * D) * (X / D) by
    field_simp
    ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add hy hz)

theorem subrun {A B C : ℝ} (ha : |A| ≤ C) (hb : |B| ≤ C) :
    |B - A| ≤ 2 * C := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add hb ha)

theorem overlap {x y b d C E : ℝ} (hx : 0 < x)
    (hb : |y-b*x| ≤ C) (hd : |y-d*x| ≤ E) :
    |b-d| ≤ (C+E)/x := by
  apply (le_div_iff₀ hx).mpr
  rw [← abs_of_pos hx, ← abs_mul,
    show (b-d)*x = (y-d*x)-(y-b*x) by ring, add_comm]
  exact (abs_sub _ _).trans (add_le_add hd hb)

theorem two_runs {x y u v c L : ℝ} (b : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hp : L ≤ y-c*x) (hn : v-c*u ≤ -L) :
    L ≤ y-b*x ∨ v-b*u ≤ -L := by
  rcases le_total b c with h|h
  · exact Or.inl (hp.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right h hx) _))
  · exact Or.inr ((sub_le_sub_left (mul_le_mul_of_nonneg_right h hu) _).trans hn)

theorem detect {x y u v c b L B P Q R S : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hp : L ≤ y-c*x) (hn : v-c*u ≤ -L)
    (hp' : y-b*x = Q-P) (hn' : v-b*u = S-R)
    (hP : |P| ≤ B) (hQ : |Q| ≤ B) (hR : |R| ≤ B) (hS : |S| ≤ B) :
    L ≤ 2*B := by
  rcases two_runs b hx hu hp hn with h|h
  · rw [hp'] at h
    exact h.trans ((le_abs_self _).trans (subrun hP hQ))
  · rw [hn'] at h
    linarith [(abs_le.mp (subrun hR hS)).1]

theorem abel (p w : ℕ → ℝ) (hp : p 0 = 0) (n : ℕ) :
    ∑ k ∈ range n, w k * (p (k+1) - p k) =
      w n * p n + ∑ k ∈ range n, (w k - w (k+1)) * p (k+1) := by
  induction n with
  | zero => simp [hp]
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

theorem weighted {p w : ℕ → ℝ} {n : ℕ} {B : ℝ} (hp : p 0 = 0)
    (hb : ∀ k ≤ n, |p k| ≤ B) :
    |∑ k ∈ range n, w k * (p (k+1) - p k)| ≤
      (|w n| + ∑ k ∈ range n, |w k - w (k+1)|) * B := by
  rw [abel p w hp n, add_mul, sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n le_rfl) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro k hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_range.mp hk)) (abs_nonneg _)

#print axioms recenter
#print axioms subrun
#print axioms overlap
#print axioms two_runs
#print axioms detect
#print axioms abel
#print axioms weighted
end FieldTarget.CylinderThesis.TurnPulse.Cell.Prefix
