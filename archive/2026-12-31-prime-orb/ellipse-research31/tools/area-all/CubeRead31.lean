import AreaCube31
import SecondProduct31
import Mathlib.Data.Nat.Prime.Pow

noncomputable section
namespace E31.PairedArea
open Finset FieldTarget.CylinderThesis.Ellipse.Product

/-- Evaluate the moving vertex at the cube. The two input areas are unnecessary. -/
def readCube (n : ℕ) : ℝ := M 1 (n^3) 2 / (2 * Real.log n)

theorem readCube_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    readCube (p^e) = delta 1 p := by
  have h : 0 < Real.log (↑(p^e : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast one_lt_pow₀ hp.one_lt he.ne')
  rw [readCube, cube_prime_power hp he, mul_div_cancel_left₀ _ (by positivity :
    (2:ℝ) * Real.log (↑(p^e : ℕ) : ℝ) ≠ 0),delta,one_mul]

theorem readCube_away {n : ℕ} (h : ¬IsPrimePow n) : readCube n = 0 := by
  rw [readCube,second_cube_away_all h,zero_div]

theorem readCube_class (n : ℕ) :
    readCube n =
      if IsPrimePow n ∧ coeff true n.minFac = -1 then 3 * Real.log n.minFac else 0 := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [readCube_power hp he,hp.pow_minFac he.ne']
    have ha := power_delta hp 0
    norm_num at ha
    simpa [h] using ha
  simp [readCube_away h,h]

theorem readCube_again (n : ℕ) : readCube (n^3) = readCube n := by
  simp only [readCube_class, Nat.pow_minFac (by decide : (3:ℕ) ≠ 0),
      isPrimePow_pow_iff (by decide : (3:ℕ) ≠ 0)]

theorem readCube_off {n : ℕ} (h : ¬∃ r : ℕ, r^3 = n) :
    readCube n = delta 1 n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hn
    have hx : ¬3 ∣ e := by
      rintro ⟨k,hk⟩
      exact h ⟨p^k,by rw [← pow_mul,mul_comm k,hk]⟩
    rw [readCube_power hp he]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [power_delta hp]
    have ha := power_delta hp 0
    norm_num at ha
    simpa [hx] using ha
  rw [readCube_away hn,delta_support 1 hn]

theorem readCube_zero_area (n : ℕ) :
    M 1 (n^3) 0 = 0 ∧ M 1 (n^3) 1 = 0 ∧ negArea 1 (n^3) = 0 := by
  simp [zero_paired,first,negArea_eq,cube_delta]

theorem readCube_back (n : ℕ) :
    readCube (n^3) - delta 1 (n^3) = readCube n := by
  simp [readCube_again,cube_delta]

/-- A finite product window, with the original labels and no positivity condition on w. -/
theorem readCube_window (N : ℕ) (w : ℕ → ℝ) (hs : ∀ n, N ≤ n → w n = 0) :
    ∑ n ∈ range N, delta 1 n * w n =
    ∑ n ∈ range N, readCube n * (w n - w (n^3)) := by
  let Q := (range N).filter (fun k : ℕ => k^3 < N)
  let f := fun n => (readCube n - delta 1 n) * w n
  have hsub : Q.image (fun k => k^3) ⊆ range N := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_filter.mp hk).2
  have hsum : ∑ n ∈ range N, f n = ∑ n ∈ range N, readCube n * w (n^3) := by
    calc
      _ = ∑ n ∈ Q.image (fun k => k^3), f n := by
        symm
        refine sum_subset hsub ?_
        intro n hn hq
        have ha : ¬∃ r : ℕ, r^3 = n := by
          rintro ⟨r,rfl⟩
          have hle : r ≤ r^3 := by
            by_cases hr : r = 0
            · simp [hr]
            exact Nat.le_self_pow (by decide) r
          have hlt := mem_range.mp hn
          exact hq (mem_image.mpr ⟨r,mem_filter.mpr
            ⟨mem_range.mpr (hle.trans_lt hlt),hlt⟩,rfl⟩)
        simp [f,readCube_off ha]
      _ = ∑ k ∈ Q, f (k^3) := by
        apply sum_image
        intro i _ j _ hij
        exact (pow_left_inj₀ (Nat.zero_le i) (Nat.zero_le j) (by decide : (3:ℕ) ≠ 0)).mp hij
      _ = ∑ k ∈ Q, readCube k * w (k^3) := by simp only [f,readCube_back]
      _ = _ := by
        refine sum_subset (filter_subset _ _) ?_
        intro k hk hq
        have hlt : ¬k^3 < N := fun h => hq (mem_filter.mpr ⟨hk,h⟩)
        rw [hs _ (le_of_not_gt hlt),mul_zero]
  simp only [f, sub_mul,sum_sub_distrib] at hsum
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hsum]

end E31.PairedArea
#print axioms E31.PairedArea.readCube_power
#print axioms E31.PairedArea.readCube_away
#print axioms E31.PairedArea.readCube_class
#print axioms E31.PairedArea.readCube_again
#print axioms E31.PairedArea.readCube_off
#print axioms E31.PairedArea.readCube_zero_area
#print axioms E31.PairedArea.readCube_back
#print axioms E31.PairedArea.readCube_window
