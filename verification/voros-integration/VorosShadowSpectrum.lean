import VorosReferenceSplit

/-! The two shadow sequences are written in normalized odd-integer
coordinates. For Re w > 1 these correspond to (5/2,9/2,...) and
(3/2,7/2,...). The first mode 1/2 belongs to neither shadow. -/
noncomputable section
namespace SuperZeta.Voros
open Complex

def shadowZeta (w : ℂ) : ℂ :=
  (2:ℂ)^w * ∑' n : ℕ, oddTerm w (2*(n+1))
def shadowBeta (w : ℂ) : ℂ := (2:ℂ)^w * negative w

theorem missing_mode {w : ℂ} (hw : 1 < w.re) :
    positive w = 1 + ∑' n : ℕ, oddTerm w (2*(n+1)) := by
  have h : Summable (fun n : ℕ => oddTerm w (2*n)) :=
    (odd_summable hw).comp_injective (i := fun n : ℕ => 2*n)
      (by intro i j hij; dsimp at hij; omega)
  have h' := h.sum_add_tsum_nat_add 1
  change (∑ i ∈ Finset.range 1, oddTerm w (2*i)) + (∑' n : ℕ, oddTerm w (2*(n+1))) = positive w at h'
  rw [Finset.sum_range_one, show oddTerm w (2*0) = 1 by simp [oddTerm]] at h'
  exact h'.symm

theorem shadow_total {w : ℂ} (hw : 1 < w.re) :
    shadowZeta w + shadowBeta w + (2:ℂ)^w = ((2:ℂ)^w - 1) * riemannZeta w := by
  have hn : (2:ℂ)^w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  calc
    _ = (2:ℂ)^w * (positive w + negative w) := by
      rw [missing_mode hw]
      unfold shadowZeta shadowBeta
      ring
    _ = _ := by rw [normalized_total hw]; field_simp [hn] <;> ring

theorem shadow_difference {w : ℂ} (hw : 1 < w.re) :
    shadowZeta w - shadowBeta w + (2:ℂ)^w = (2:ℂ)^w * beta w := by
  rw [← normalized_beta hw, missing_mode hw]
  unfold shadowZeta shadowBeta
  ring

theorem shadow_reference {s : ℂ} (hs : 1/2 < s.re) :
    evenReading s + oddReading s =
      2 * (Real.pi : ℂ)^(-(2*s)) *
        (shadowZeta (2*s) + shadowBeta (2*s) + (2:ℂ)^(2*s)) := by
  have hw : 1 < (2*s).re := by simp [two_mul]; linarith
  rw [total_reading hs, shadow_total hw, Spectrum.riemannFactor]
  ring

end SuperZeta.Voros
#print axioms SuperZeta.Voros.missing_mode
#print axioms SuperZeta.Voros.shadow_total
#print axioms SuperZeta.Voros.shadow_difference
#print axioms SuperZeta.Voros.shadow_reference
