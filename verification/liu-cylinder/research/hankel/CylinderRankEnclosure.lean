import CylinderRankTwoSums

/-! The moment formula selects a single set of cells. Its signed deficit is
an upper enclosure of the historical positive area, with absolute error
strictly below one for the entire window. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset NumberField DyadicPrimeWindow
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

def projected (t : ℕ) (U V : ℝ) (m : ℕ) :=
  ∑ p ∈ primes V, estimate L (focus L t U V) t (topIndex V) p * pulse m p

def active (t : ℕ) (U V : ℝ) :=
  (cells U V).filter fun m => projected L t U V m ≤ count m

def momentArea (t : ℕ) (U V : ℝ) :=
  ∑ m ∈ cells U V, cellWidth U V m * max (count m - projected L t U V m) 0

theorem projected_sum (t : ℕ) (U V : ℝ) (S : Finset ℕ) :
    (∑ m ∈ S, cellWidth U V m * projected L t U V m) = lower L t S U V := by
  simp only [projected,lower,kernel,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun m _ => mul_left_comm _ _ _

theorem moment_budget (t : ℕ) (U V E : ℝ) :
    momentArea L t U V ≤ E ↔
      ∀ S ⊆ cells U V, reference S U V ≤ E + lower L t S U V := by
  rw [momentArea,sum_max_iff _ _ _ _ _ (cellWidth_nonneg U V)]
  simp only [projected_sum,reference]

theorem active_eq (t : ℕ) (U V : ℝ) :
    momentArea L t U V =
      reference (active L t U V) U V - lower L t (active L t U V) U V := by
  rw [← projected_sum,reference,← sum_sub_distrib,active,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sub]
  split
  · next h => rw [max_eq_left (sub_nonneg.mpr h)]
  · next h => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),mul_zero]

theorem active_channels {t : ℕ} (ht : 0 < t) {U V : ℝ} (hu : 4 ≤ U) :
    let S := active L t U V
    momentArea L t U V = reference S U V + channel L false t S U V -
      channel L true t S U V := by
  dsimp only
  rw [active_eq,lower_eq L ht hu (show active L t U V ⊆ cells U V from filter_subset _ _)]
  ring

variable [IsGalois ℚ L]

theorem budget_singles {U V : ℝ} (hd : 2*((discr L).natAbs:ℝ) ≤ U) (E : ℝ) :
    fieldGreenRankArea L U V ≤ E ↔
      ∀ S ⊆ cells U V, reference S U V ≤ E + target L S U V := by
  refine window_replace L (fun _ p => (Newton.singles L p:ℝ)) (discr L).natAbs ?_ hd E
  intro _ p _ hp
  have h : ¬ (p.val:ℤ) ∣ discr L := fun hh => by
    have hi : p.val ∣ (discr L).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) hi)
  rw [Newton.singles_split L p h]
  split <;> simp

theorem area_enclosure {t : ℕ} (ht : 0 < t) {U V : ℝ} (hu : 4 ≤ U)
    (hd : 2*((discr L).natAbs:ℝ) ≤ U) :
    fieldGreenRankArea L U V ≤ momentArea L t U V ∧
      momentArea L t U V < fieldGreenRankArea L U V + 1 := by
  constructor
  · refine (budget_singles L hd _).mpr fun S hs => ?_
    have h := (moment_budget L t U V _).mp le_rfl S hs
    exact h.trans (add_le_add le_rfl (sub_nonneg.mp (subset_error L ht hu hs).1))
  · have hs : active L t U V ⊆ cells U V := filter_subset _ _
    have h := (budget_singles L (V:=V) hd _).mp le_rfl _ hs
    rw [active_eq]
    linarith only [h,(subset_error L ht hu hs).2]

theorem cofinal_iff_active {t : ℕ} (ht : 0 < t) :
    Cofinal L ↔ ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, 0 ≤ U ∧
        let V := (1+δ)*U
        let S := active L t U V
        reference S U V + channel L false t S U V ≤ Real.exp (κ*U) +
          channel L true t S U V := by
  rw [cofinal_iff_two_sums L ht]
  constructor
  · intro h κ hκ hκ'
    obtain ⟨δ,hδ,h⟩ := h κ hκ hκ'
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,h⟩ := h U₀
    exact ⟨U,hU,hu,h (active L t U ((1+δ)*U)) (filter_subset _ _)⟩
  · intro h κ hκ hκ'
    obtain ⟨δ,hδ,h⟩ := h κ hκ hκ'
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,h⟩ := h (max U₀ 4)
    obtain ⟨hU,hu₄⟩ := max_le_iff.mp hU
    refine ⟨U,hU,hu,fun S hs => ?_⟩
    have hm : momentArea L t U ((1+δ)*U) ≤ Real.exp (κ*U) := by
      rw [active_channels L ht hu₄,sub_le_iff_le_add]
      exact h
    have ha := (moment_budget L t U ((1+δ)*U) _).mp hm S hs
    rw [lower_eq L ht hu₄ hs] at ha
    linarith only [ha]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms active_channels
#print axioms area_enclosure
#print axioms cofinal_iff_active
