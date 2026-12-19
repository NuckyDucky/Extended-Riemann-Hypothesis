import HelixReversal
import HelixSpokes

/-! All nonzero starts at height 4·3^k belong to the same star word.
The last bin holds every star. The tag determines whether the sign flips. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
open Finset
variable {d k : ℕ}

def lastRun (d k : ℕ) : Runs d := fun i => if i = Fin.last d then k else 0

theorem last_runs (d k : ℕ) : lastRun d k ∈ runs d k := by
  simp [lastRun,runs]

theorem last_only (r : Runs d) (hr : r ∈ runs d k) (q : Runs d)
    (hq : ∀ i, powers r i ∣ q i) (c : ℕ) (h : atStart (storeClass c q) ≠ 0) :
    r = lastRun d k := by
  have hz (i : Fin d) : r i.castSucc = 0 := by
    by_contra he
    have hd : 3 ∣ weight (storeClass c q).1 := by
      apply dvd_trans _ (Finset.dvd_prod_of_mem _ (mem_univ i))
      exact dvd_trans (dvd_pow_self 3 he) (hq i.castSucc)
    exact h (by rw [atStart,(chi_zero _).mpr hd,zero_mul])
  change (∑ i, r i) = k at hr
  rw [Fin.sum_univ_castSucc] at hr
  simp only [hz,sum_const_zero,zero_add] at hr
  funext i
  cases i using Fin.lastCases with
  | last => simpa [lastRun] using hr
  | cast j => simp [lastRun,hz]

theorem last_power_weight (d k c : ℕ) :
    weight (storeClass c (powers (lastRun d k))).1 = 1 := by
  simp [weight,storeClass,powers,lastRun]

theorem last_amplify_weight (d k c : ℕ) (j : Fin (d+1)) :
    weight (storeClass c (amplify (j,lastRun d k))).1 =
      if j = Fin.last d then 1 else 2 := by
  let q := amplify (j,lastRun d k)
  have hq := pack_twice.mapsTo (show (j, lastRun d k) ∈ labels d k from
    ⟨Set.mem_univ _,last_runs _ _⟩)
  change (∏ i, q i) = 2*3^k at hq
  rw [Fin.prod_univ_castSucc] at hq
  change weight (storeClass c q).1 * q (Fin.last d) = 2*3^k at hq
  have h : q (Fin.last d) = (if j = Fin.last d then 2 else 1) * 3^k := by
    simp [q,amplify,twice,powers,lastRun,eq_comm]
  rw [h,← mul_assoc] at hq
  have h' := Nat.eq_of_mul_eq_mul_right (show 0 < 3^k by positivity) hq
  change weight (storeClass c q).1 = if j = Fin.last d then 1 else 2
  split_ifs at h' ⊢ <;> omega

#print axioms last_only
#print axioms last_amplify_weight
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
