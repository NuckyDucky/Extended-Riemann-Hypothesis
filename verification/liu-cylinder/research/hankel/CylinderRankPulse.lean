import CylinderRankPrime
import CylinderRankBudget

/-! Exchange the two finite sums. A rational prime p contributes on
exactly the cells p ≤ m < 2p. A single prime cutoff serves every subset
of one window, including subsets containing the clipped endpoints. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset NumberField Newton DyadicPrimeWindow
open scoped Classical

def pulse (m : ℕ) (p : Nat.Primes) : ℝ :=
  if p.val ≤ m ∧ m < 2*p.val then logp p else 0

def kernel (S : Finset ℕ) (U V : ℝ) (p : Nat.Primes) : ℝ :=
  ∑ m ∈ S, cellWidth U V m * pulse m p

def reference (S : Finset ℕ) (U V : ℝ) : ℝ :=
  ∑ m ∈ S, cellWidth U V m * count m

def primes (V : ℝ) := through ⌈Real.exp V⌉₊

theorem kernel_nonneg (S : Finset ℕ) (U V : ℝ) (p : Nat.Primes) :
    0 ≤ kernel S U V p := by
  refine sum_nonneg fun m _ => mul_nonneg (cellWidth_nonneg U V m) ?_
  unfold pulse
  split
  · exact logp_pos p
  · exact le_rfl

variable (L : Type) [Field L] [NumberField L]

theorem cell_split {m W : ℕ} (hm : m ≤ W) :
    mass L m = (Module.finrank ℚ L : ℝ) * LiuDifference.splitMass L (through W) (pulse m) := by
  unfold mass LiuDifference.splitMass
  congr 1
  symm
  let ok (p : Nat.Primes) := LiuPrime.Split L p ∧ p.val ≤ m ∧ m < 2*p.val
  have eq (p : Nat.Primes) :
      (if LiuPrime.Split L p then pulse m p else 0) = if ok p then logp p else 0 := by
    simp only [ok,pulse,ite_and]
  simp_rw [eq]
  rw [← sum_filter]
  refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨_,hs,hm',hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le hm'),hd⟩,p.property⟩,(old_split_iff L p).mpr hs⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro p hp
    obtain ⟨hp',hs⟩ := mem_filter.mp hp
    obtain ⟨hp'',hprime⟩ := mem_filter.mp hp'
    obtain ⟨hm',hd⟩ := mem_filter.mp hp''
    have hpm := Nat.le_of_lt_succ (mem_range.mp hm')
    let q : Nat.Primes := ⟨p,hprime⟩
    exact ⟨q,mem_filter.mpr ⟨mem_through.mpr (hpm.trans hm),
      (old_split_iff L q).mp hs,hpm,hd⟩,rfl⟩
  · exact fun _ _ => rfl

theorem subset_split {U V : ℝ} {S : Finset ℕ} (hs : S ⊆ cells U V) :
    (∑ m ∈ S, cellWidth U V m * mass L m) =
      (Module.finrank ℚ L : ℝ) * LiuDifference.splitMass L (primes V) (kernel S U V) := by
  have hp (m : ℕ) (hm : m ∈ S) :
      mass L m = (Module.finrank ℚ L : ℝ) *
        LiuDifference.splitMass L (primes V) (pulse m) :=
    cell_split L (mem_Ico.mp (hs hm)).2.le
  calc
    _ = ∑ m ∈ S, (Module.finrank ℚ L : ℝ) *
        (cellWidth U V m * LiuDifference.splitMass L (primes V) (pulse m)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [hp m hm]; ring
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simp only [LiuDifference.splitMass,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : LiuPrime.Split L p <;> simp [h,kernel]

theorem window_iff_split (U V E : ℝ) :
    fieldGreenRankArea L U V ≤ E ↔ ∀ S ⊆ cells U V,
      reference S U V ≤ E + (Module.finrank ℚ L : ℝ) *
        LiuDifference.splitMass L (primes V) (kernel S U V) := by
  rw [window_iff]
  exact forall_congr' fun S => forall_congr' fun hs => by rw [subset_split L hs]; rfl

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms cell_split
#print axioms subset_split
#print axioms window_iff_split
