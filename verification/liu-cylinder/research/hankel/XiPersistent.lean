import XiLarge
noncomputable section
namespace XiTent
open XiTail Real Finset FieldTarget FieldTarget.NewtonReview NumberField ArtinPrimitiveRootsConjecture
open SquareTest SquareTest.SpectralReview SquareTest.PrimeExpansion
variable (K : Type) [Field K] [NumberField K]

theorem per_site {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    wt k * normDef (deficit K 0) n k ≤ c := by
  have h1 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : (n:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (0:ℝ) < k := h1.trans_le h2
  have hc : 0 ≤ c := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have h : max (deficit K 0 ((n:ℝ)*k)) 0 ≤ c*(n*k) := by
    refine max_le ?_ (by positivity)
    unfold deficit XiVariation.P c
    exact sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (XiReduced.a_nonneg K 0 i)
      (le_max_left _ _))
  have ht : √((n:ℝ)*k) ≤ (k:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨h3.le,by nlinarith⟩
  have hs := Real.sqrt_pos.mpr (mul_pos h1 h3)
  have hh : normDef (deficit K 0) n k ≤ c*k := by
    unfold normDef
    rw [div_le_iff₀ hs]
    calc
      _ ≤ _ := h
      _ = c * (√((n:ℝ)*k) * √((n:ℝ)*k)) := by rw [Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  unfold wt
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/k))
  exact le_of_eq (by field_simp)

theorem persistent (h : ¬ DedekindZetaRH K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ max N 2, ∃ t : ℝ, 0 < t ∧
      let A := (Ico n (n^2)).filter (fun k => t ≤ normDef (deficit K 0) n k)
      (n:ℝ)^ε < t * (∑ k ∈ A, wt k) ∧
      (n:ℝ)^ε < 2*log n*t ∧ (n:ℝ)^ε < A.card*c := by
  have he : ¬ LargeValues (deficit K 0) :=
    fun hl => h (grid_field K 0 ((large_iff _).mp hl))
  unfold LargeValues Tail at he
  push Not at he
  obtain ⟨ε,hε,N,hN⟩ := he
  refine ⟨ε,hε,N,?_⟩
  intro n hn
  obtain ⟨t,ht,hp⟩ := hN n hn
  let A := (Ico n (n^2)).filter (fun k => t ≤ normDef (deficit K 0) n k)
  have hn2 : 2 ≤ n := by omega
  refine ⟨t,ht,hp,hp.trans_le ?_,hp.trans_le ?_⟩
  · rw [mul_comm (2*log _)]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by unfold wt; positivity)).trans
      (harmonic hn2)
  · change t * (∑ k ∈ A, wt k) ≤ (A.card:ℝ)*c
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro k hk
    obtain ⟨hi,hk'⟩ := mem_filter.mp hk
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hk' (by unfold wt; positivity)).trans
      (per_site K hn2 (mem_Ico.mp hi).1)

theorem combined (h : LargeValues (deficit K 0)) :
    DedekindZetaRH K ∧ (∀ n, (freshMatrix K n).PosSemidef) ∧ uniformFloor K 1 := by
  have hs := (large_iff _).mp h
  exact ⟨grid_field K 0 hs, grid_matrices K 0 hs, grid_floor K 0 hs⟩

#print axioms per_site
#print axioms persistent
#print axioms combined
end XiTent
end
