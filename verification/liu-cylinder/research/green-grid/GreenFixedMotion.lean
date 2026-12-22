import GreenFieldPulse
import GreenWordInterior

/-! Total movement of the centered split-prime score on clipped windows.
All integer baselines remain in the pulse. -/
noncomputable section
namespace GreenFixedMotion
open FieldTarget GreenFieldPulse GreenWaveCell GreenWordWeight GreenTraffic
open DyadicPrimeWindow Real Finset
open scoped Classical
variable (L : Type) [Field L] [NumberField L]

def inc (n : ℕ) := coeff L n - exitAt (coeff L) n
def rate := 2 * (1 + (Module.finrank ℚ L : ℝ) * log 4)

theorem rate_pos : 0 < rate L := by
  have : 0 < log 4 := log_pos (by norm_num)
  unfold rate
  positivity

theorem score (k : ℕ) : centeredSplitPrimeCellScore L k =
    ∑ n ∈ range (k+1), inc L n := by
  have e (j : ℕ) : ∑ n ∈ range j, exitAt (coeff L) n =
      ∑ n ∈ range ((j+1)/2), coeff L n := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [sum_range_succ,ih,exitAt]
      split
      · rw [show (j+1)/2 = j/2 by omega,show (j+1+1)/2 = j/2+1 by omega,sum_range_succ]
      · rw [show (j+1+1)/2 = (j+1)/2 by omega,add_zero]
  have hs : cellIndices k = Ico ((k+1+1)/2) (k+1) := by
    ext i
    simp only [cellIndices,mem_filter,mem_range,mem_Ico]
    omega
  simp only [← GreenFieldPulse.cell,hs,inc,sum_sub_distrib,e,sum_Ico_eq_sub _ (show (k+1+1)/2 ≤ k+1 by omega)]

theorem pulse_bound (n : ℕ) :
    (∑ i ∈ range n, |coeff L i|) ≤ (1+(Module.finrank ℚ L : ℝ)*log 4)*n := by
  have hc (i : ℕ) : |coeff L i| ≤ 1+(Module.finrank ℚ L : ℝ)*(if i.Prime then log i else 0) := by
    have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)) (Real.log_natCast_nonneg i)
    rw [coeff,abs_le]
    split_ifs <;> constructor <;> linarith
  have hθ : (∑ i ∈ (range n).filter Nat.Prime, log i) ≤ log 4 * n := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
    rw [Chebyshev.theta_eq_sum_Icc]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hr,hp⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor (Nat.cast_le.mpr (mem_range.mp hr).le)⟩,hp⟩
    · exact fun i _ _ => Real.log_natCast_nonneg i
  refine (sum_le_sum fun i _ => hc i).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,← sum_filter,add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _))

theorem traffic (n : ℕ) : (∑ i ∈ range n, |inc L i|) ≤ rate L * n := by
  refine (sum_le_sum fun i _ => abs_sub (coeff L i) (exitAt (coeff L) i)).trans ?_
  rw [sum_add_distrib,GreenWordTraffic.exits]
  have e := sum_le_sum_of_subset_of_nonneg
    (show range ((n+1)/2) ⊆ range n from range_mono (by omega))
    (fun i _ _ => abs_nonneg (coeff L i))
  unfold rate
  linarith only [pulse_bound L n,e]

def variation (Q k : ℕ) := ∑ i ∈ Ico (k+1-Q) (k+1), |inc L i|
def charge (Q : ℕ) (u : ℝ) := 3 * rate L * Q / root ⌊exp u⌋₊

theorem vpos (Q k : ℕ) : 0 ≤ variation L Q k := sum_nonneg fun _ _ => abs_nonneg _

theorem prefix_sum (Q n : ℕ) :
    ∑ k ∈ range n, variation L Q k ≤ ((Q:ℝ) * rate L) * n := by
  have reindex (k : ℕ) (hk : k ∈ range n) :
      variation L Q k = ∑ i ∈ range n, if k ∈ Ico i (i+Q) then |inc L i| else 0 := by
    rw [variation,← sum_filter]
    congr 1
    ext i
    rw [mem_Ico,mem_filter,mem_range,mem_Ico]
    have he := mem_range.mp hk
    omega
  rw [sum_congr rfl reindex,sum_comm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (traffic L n) (Nat.cast_nonneg Q))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter]
  have h : (range n).filter (fun k => k ∈ Ico i (i+Q)) ⊆ Ico i (i+Q) :=
    fun _ hk => (mem_filter.mp hk).2
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => abs_nonneg _)).trans_eq ?_
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]


theorem history {Q k j : ℕ} (hj : j ≤ k) (hq : k-j ≤ Q) :
    |centeredSplitPrimeCellScore L k - centeredSplitPrimeCellScore L j| ≤ variation L Q k := by
  rw [score,score,← sum_Ico_eq_sub _ (Nat.succ_le_succ hj)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
  intro i hi
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  exact mem_Ico.mpr ⟨by omega,b⟩

theorem integrated (Q : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    ∑ k ∈ s u v, h u v k * variation L Q k ≤ charge L Q u := by
  let N := ⌊Real.exp u⌋₊
  let n := ⌈Real.exp v⌉₊
  have hn : 0 < N := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have hN : N ≤ n := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg u)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp v)))
  have ht := rate_pos L
  calc
    _ ≤ ∑ k ∈ s u v, cap N k * variation L Q k :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (clipped hu hk) (vpos L Q k)
    _ ≤ ∑ k ∈ range n, cap N k * variation L Q k :=
      sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_range.mpr (mem_Ico.mp hk).2)
        (fun k _ _ => mul_nonneg (cap_nonneg hn k) (vpos L Q k))
    _ ≤ ((Q:ℝ) * (rate L)) * (∑ k ∈ range n, cap N k) :=
      abel (variation L Q) (cap N) (cap_anti hn) (cap_nonneg hn) _ (prefix_sum L Q) n
    _ ≤ ((Q:ℝ) * (rate L)) * (3 / root N) :=
      mul_le_mul_of_nonneg_left (total hn hN) (by positivity)
    _ = _ := by unfold charge N; ring


theorem fixed {u : ℝ} (hu : 0 ≤ u) :
    charge L (GreenSquareSampling.stride u) u ≤ 3 * rate L := by
  have hn : 0 < ⌊exp u⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  rw [charge,div_le_iff₀ (root_pos hn)]
  have := rate_pos L
  exact mul_le_mul_of_nonneg_left (GreenWordBudget.stride_root hu) (by positivity)

#print axioms score
#print axioms pulse_bound
#print axioms traffic
#print axioms prefix_sum
#print axioms history
#print axioms integrated
#print axioms fixed
end GreenFixedMotion
