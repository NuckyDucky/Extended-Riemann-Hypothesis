import XiPersistent

noncomputable section
namespace XiTent
open Finset Real NumberField FieldTarget.CylinderThesis.TurnPulse

variable (K : Type) [Field K] [NumberField K]

def overlap (n : ℕ) (A : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ A, tent (1/2) ((n:ℝ)*k/m) / (k * √((n:ℝ)*k))

lemma single_overlap {n k : ℕ} (hn : 2 ≤ n) (hk : k ∈ Ico n (n^2)) :
    (∑ m ∈ Icc 1 (2*n^3), XiReduced.a K 0 m *
      (tent (1/2) ((n:ℝ)*k/m) / (k * √((n:ℝ)*k)))) =
    c * (√((n:ℝ)*k)/k) - deficit K 0 ((n:ℝ)*k) / (k * √((n:ℝ)*k)) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs := Real.sqrt_pos.mpr (mul_pos hn' hk')
  have hb : ⌊2*((n:ℝ)*k)⌋₊ = 2*(n*k) := by
    rw [← Nat.cast_mul, ← Nat.cast_ofNat (n:=2), ← Nat.cast_mul, Nat.floor_natCast]
  have sub : Icc 1 (2*(n*k)) ⊆ Icc 1 (2*n^3) := by
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    refine mem_Icc.mpr ⟨h₁,h₂.trans ?_⟩
    rw [show n^3 = n*n^2 by ring]
    gcongr
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← sum_subset sub (by
    intro m hm hm'
    have h : 2*(n*k) < m := lt_of_not_ge (fun e => hm' (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,e⟩))
    have h' : 2*((n:ℝ)*k) < m := by exact_mod_cast h
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1)
    have hle := (div_le_iff₀ hm0).mpr (show (n:ℝ)*k ≤ 1/2*m by linarith)
    unfold tent
    rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hle)), mul_zero])]
  unfold deficit XiVariation.P c
  rw [hb, sub_div]
  have hc : Real.log 2 / 2 * ((n:ℝ)*k) / (k * √((n:ℝ)*k)) =
      Real.log 2 / 2 * (√((n:ℝ)*k)/k) := by
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [hc, mul_div_assoc (log 2 / 2), sub_sub_cancel]

theorem overlap_eq {n : ℕ} (hn : 2 ≤ n) (A : Finset ℕ) (ha : A ⊆ Ico n (n^2)) :
    (∑ m ∈ Icc 1 (2*n^3), XiReduced.a K 0 m * overlap n A m) =
    c * (∑ k ∈ A, √((n:ℝ)*k)/k) -
    ∑ k ∈ A, deficit K 0 ((n:ℝ)*k) / (k * √((n:ℝ)*k)) := by
  unfold overlap
  simp_rw [Finset.mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  exact sum_congr rfl fun k hk => single_overlap K hn (ha hk)

theorem overlap_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) (A : Finset ℕ)
    (ha : A ⊆ (Ico n (n^2)).filter (fun k => t ≤ normDef (deficit K 0) n k)) :
    (∑ m ∈ Icc 1 (2*n^3), XiReduced.a K 0 m * overlap n A m) ≤
    c * (∑ k ∈ A, √((n:ℝ)*k)/k) - t*(∑ k ∈ A, wt k) := by
  rw [overlap_eq K hn A (ha.trans (filter_subset _ _))]
  apply sub_le_sub le_rfl
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  obtain ⟨hi,hd⟩ := mem_filter.mp (ha hk)
  have hl := (mem_Ico.mp hi).1
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs := Real.sqrt_pos.mpr (mul_pos hn' hk')
  unfold normDef at hd
  rw [le_div_iff₀ hs] at hd
  have h := (le_max_iff.mp hd).resolve_right (not_le.mpr (mul_pos ht hs))
  rw [wt, le_div_iff₀ (mul_pos hk' hs)]
  convert h using 1
  field_simp

theorem corrected_main {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    √((n:ℝ)*k)/k = n * (1 / √((n:ℝ)*k)) := by
  have hs : 0 < √((n:ℝ)*k) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]

#print axioms corrected_main
#print axioms overlap_eq
#print axioms overlap_le
end XiTent
