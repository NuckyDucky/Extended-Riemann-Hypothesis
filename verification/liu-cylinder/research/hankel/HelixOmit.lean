import HelixDivisors

/-! Read the top corner, then leave out one prime at a time.
The heights recover every exponent. The color may have one obstruction. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset Crossing
variable {d N : ℕ}

def visit (j : Option (Fin d)) (i : Fin d) : ℕ := if some i = j then 0 else 1

theorem visit_le {ps : List ℕ} (hi : independent ps) (j : Option (Fin ps.length)) :
    scale ps (visit j) ≤ ps.prod :=
  corner_le hi _ fun i => by unfold visit; split <;> decide

theorem restore (e : Fin d → ℕ) (i : Fin d) :
    (fun l => e l + visit (some i) l + oneAt i l) =
      (fun l => e l + visit none l) := by
  funext l
  by_cases h : l = i <;> simp [visit,oneAt,h]

theorem recover_heights {a b : ℤ} (ha : a ≠ 0) (e f : Fin d → ℕ)
    (h : ∀ j, height (fun i => e i + visit j i) * a = height (fun i => f i + visit j i) * b) :
    e = f ∧ a = b := by
  have he : e = f := by
    funext i
    have hh (u : Fin d → ℕ) (m : ℤ) :
        ((u i:ℤ)+1) * (height (fun l => u l + visit none l)*m -
          height (fun l => u l + visit (some i) l)*m) =
          height (fun l => u l + visit (some i) l)*m := by
      have hx := height_step (fun l => u l + visit (some i) l) i
      rw [restore,show visit (some i) i = 0 by simp [visit],add_zero] at hx
      rw [← sub_mul,← mul_assoc,hx]
    have hg := hh f b
    rw [← h none,← h (some i)] at hg
    have heq := (hh e a).trans hg.symm
    have hp := right_ne_zero_of_mul
      (show ((e i:ℤ)+1) * (height (fun l => e l + visit none l)*a -
            height (fun l => e l + visit (some i) l)*a) ≠ 0 by
        rw [hh];exact mul_ne_zero (height_ne _) ha)
    exact_mod_cast add_right_cancel (mul_right_cancel₀ hp heq)
  subst f
  exact ⟨rfl,mul_left_cancel₀ (height_ne _) (h none)⟩

theorem two_of_bad {x k : ℕ} (hd : x ∣ 2 * 3^k) (hb : x%3 = 2) : x = 2 := by
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬3 ∣ x from by omega)).symm.pow_right k
  have hle := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_right hd)
  omega

theorem one_bad {x : Fin d → ℕ} {k : ℕ} (hd : weight x ∣ 2*3^k) {i j : Fin d}
    (hi : x i % 3 = 2) (hj : x j % 3 = 2) : i = j := by
  by_contra h
  have hp : x i * x j ∣ 2*3^k := by
    apply dvd_trans _ hd
    unfold weight
    rw [← mul_prod_erase _ x (mem_univ i)]
    exact mul_dvd_mul_left _ (dvd_prod_of_mem x (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩))
  have hi' := two_of_bad ((dvd_mul_right (x i) (x j)).trans hp) hi
  have hj' := two_of_bad ((dvd_mul_left (x j) (x i)).trans hp) hj
  rw [hi',hj'] at hp
  have ht : 2 ∣ 3^k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hp
  exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow ht)

theorem visit_live {e : Fin d → ℕ} {k : ℕ} (hd : weight (liftExp e) ∣ 2*3^k) :
    ∃ j : Option (Fin d), factor (fun i => e i + visit j i) ≠ 0 := by
  by_cases h : ∃ i, liftExp e i % 3 = 2
  · obtain ⟨i,hi⟩ := h
    refine ⟨some i,(factor_live _).mpr ?_⟩
    intro l
    by_cases he : l = i
    · simp [visit,he]
      unfold liftExp at hi
      omega
    simpa [visit,he,liftExp] using
      (show liftExp e l % 3 ≠ 2 from fun h => he (one_bad hd h hi))
  · exact ⟨none,(factor_live _).mpr (fun i => fun hv => h ⟨i,by simpa [liftExp,visit] using hv⟩)⟩

#print axioms recover_heights
#print axioms visit_live
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
