import SexticQuaternionTriples
import SexticPrefixVolume
import SexticGreenRotations

namespace PrimeHorn.Triples
noncomputable section
open Filter FieldTarget SexticRotation
open SuperZetaResearch.LiuComparison
open ArtinPrimitiveRootsConjecture

/-- At most D simultaneously open trios suffice, even if their spans cross.
When interpreting this as deletion, give every prime to at most one trio. -/
theorem trios_window {P : PlaceChoices} {ι : Type*} (s : Finset ι) (t : ι → Trio P)
    (D : ℕ) (hdp : ∀ n, depth s t n ≤ D) (δ U : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U) :
    |remainingVolume (runningSum s t) δ U-sexticSmallerDiskVolume δ U| ≤
      16*(D:ℝ)*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  have cap (n : ℕ) : |runningSum s t n| ≤ (D:ℝ)*2 :=
    (runningSum_bound s t n).trans (by exact_mod_cast (Nat.mul_le_mul_right 2 (hdp n)))
  exact (remaining_window_bound _ (by positivity) cap δ U hd hU).trans_eq (by ring)

/-- Chronologically disjoint balanced trios produce a single error bound,
independent of the number of trios and of the upper end of the window. -/
theorem separated_trios_window {P : PlaceChoices} {ι : Type*} (s : Finset ι) (t : ι → Trio P)
    (hs : Separated s t) (δ U : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U) :
    |remainingVolume (runningSum s t) δ U-sexticSmallerDiskVolume δ U| ≤
      16*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  simpa using trios_window s t 1 (separated_depth s t hs) δ U hd hU

theorem spire_and_trios {P : PlaceChoices} {ι : Type*} (s : Finset ι) (t : ι → Trio P)
    (hs : Separated s t) (v h : ℕ → ℝ)
    (hv : ∀ p : ℕ, Real.pi < (p:ℝ) → |v p-Real.log p| ≤ Real.pi/((p:ℝ)-Real.pi))
    (hh : ∀ g : ℕ, (h g)^2 ≤ g) (δ U : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U)
    (hl : 4*Real.pi ≤ Real.exp U) :
    |markedVolume (blockMarks P v h) δ U-remainingVolume (runningSum s t) δ U| ≤
      (64*Real.pi^2+16)*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  have a := green_rotation_window_error P v h hv hh δ U hd hU hl
  have b := separated_trios_window s t hs δ U hd hU
  rw [abs_sub_comm] at b
  exact (abs_sub_le _ (sexticSmallerDiskVolume δ U) _).trans ((add_le_add a b).trans_eq (by ring))

end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.trios_window
#print axioms PrimeHorn.Triples.separated_trios_window
#print axioms PrimeHorn.Triples.spire_and_trios
