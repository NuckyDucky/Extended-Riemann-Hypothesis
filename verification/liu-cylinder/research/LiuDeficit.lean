import LiuOriginalProbe
/-! Liu, p. 173, Prop. 35.1. The two Parseval conclusions define a
single missing unit. We recover exactly the missing-coordinate measurement
from the existing nested prime paint. No representation existence input here. -/
noncomputable section
namespace FieldTarget.RingPaint.Probes
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hole (j : ι) (i : ι) : ℤ := if i = j then -1 else 0

theorem deficit_iff (v : ι → ℤ) :
    ((∑ i, v i) = -1 ∧ (∑ i, v i ^ 2) = 1) ↔ ∃! j, v = hole j := by
  constructor
  · rintro ⟨hs,he⟩
    have hn : ∃ j, v j ≠ 0 := by
      by_contra! h
      simp [h] at hs
    obtain ⟨j,hj⟩ := hn
    have hz (k : ι) (hk : k ≠ j) : v k = 0 := by
      have hh := add_sum_erase univ (fun i => v i ^ 2) (mem_univ j)
      have hb := single_le_sum (f:=fun i => v i ^ 2) (fun i _ => sq_nonneg _) (mem_erase.mpr ⟨hk,mem_univ k⟩)
      have h1 : 1 ≤ v j ^ 2 := by
        rcases lt_or_gt_of_ne hj with a|a
        · have : v j ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ v j := by omega
          nlinarith
      nlinarith
    have ha : v j = -1 := by
      rw [← hs]
      exact (sum_eq_single_of_mem j (mem_univ j) (fun i _ hi => hz i hi)).symm
    refine ⟨j,?_,?_⟩
    · funext k
      by_cases h : k=j
      · simp [hole,h,ha]
      · simp [hole,h,hz k h]
    · intro k hk
      by_contra h
      have a := congrFun hk k
      simp [hole,hz k h] at a
  · rintro ⟨j,rfl,_⟩
    simp [hole,ite_pow]

theorem missing (q : ℤ) (f : ι → ℝ) (j : ι) :
    crossRead univ f (fun i => ((q + hole j i : ℤ) : ℝ)) = q*(∑ i, f i) - f j := by
  rw [paired]
  push_cast
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  simp [hole,mul_ite]
  ring

theorem recover_deficit (q : ℤ) (b : ι → ℤ)
    (hs : (∑ i, (b i-q)) = -1) (he : (∑ i, (b i-q)^2) = 1) :
    ∃ j : ι, ∀ f : ι → ℝ,
      (q:ℝ)*(∑ i, f i) - crossRead univ f (fun i => (b i : ℝ)) = f j := by
  obtain ⟨j,hj,_⟩ := (deficit_iff (fun i => b i-q)).mp ⟨hs,he⟩
  refine ⟨j,fun f => ?_⟩
  have h : (fun i => (b i : ℝ)) = (fun i => ((q + hole j i : ℤ) : ℝ)) := by
    funext i
    rw [← hj]
    simp
  rw [h,missing]
  ring
end FieldTarget.RingPaint.Probes
end
#print axioms FieldTarget.RingPaint.Probes.deficit_iff
#print axioms FieldTarget.RingPaint.Probes.missing
#print axioms FieldTarget.RingPaint.Probes.recover_deficit
