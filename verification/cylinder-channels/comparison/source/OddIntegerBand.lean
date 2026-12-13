import OddIntegerDeficit

/-!
# An error interval for every finite band

I normalize the dyadic sum by its exact rational weight. The ratio
uses just the pair contributions and the integer level numbers.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Real Finset Filter Topology
noncomputable section

def weight (n : ℕ) : ℝ := 2 / ((n:ℝ)+1)
def bandWeight (N : ℕ) : ℝ := ∑ n ∈ Ico N (2*N), weight n
def bandReading (N : ℕ) : ℝ := (∑ n ∈ Ico N (2*N), rawPair n) / bandWeight N

theorem weight_sum (N : ℕ) : (∑ n ∈ range N, weight n) = 2 * (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,harmonic_succ,weight]
    push_cast
    ring

theorem band_formula (N : ℕ) :
    bandWeight N = 2 * ((harmonic (2*N) : ℝ) - (harmonic N : ℝ)) := by
  rw [bandWeight,sum_Ico_eq_sub _ (by omega),weight_sum,weight_sum]
  ring

theorem band_weight_ge {N : ℕ} (hN : 0 < N) : 1 ≤ bandWeight N := by
  have h : 0 < (N:ℝ) := by exact_mod_cast hN
  calc
    (1:ℝ) = ∑ _n ∈ Ico N (2*N), 1/(N:ℝ) := by
      rw [sum_const,Nat.card_Ico, show 2*N-N=N by omega,nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have hu : (n:ℝ)+1 ≤ 2*(N:ℝ) := by
        exact_mod_cast (show n+1 ≤ 2*N from (mem_Ico.mp hn).2)
      rw [weight,div_le_div_iff₀ h (by positivity)]
      linarith

theorem band_gap (N : ℕ) :
    π⁻¹ * bandWeight N - (∑ n ∈ Ico N (2*N),rawPair n) =
      ∑ n ∈ Ico N (2*N), integerDeficit n := by
  rw [bandWeight,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by
    simp only [integerDeficit,weight,endpoint,div_eq_mul_inv,mul_inv_rev]
    ring

theorem band_deficit {N : ℕ} (hN : 0 < N) :
    0 < (∑ n ∈ Ico N (2*N), integerDeficit n) ∧
    (∑ n ∈ Ico N (2*N), integerDeficit n) ≤
      3 * log (42*(N:ℝ))^2 / (4 * π^3 * (N:ℝ)^2) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast hN
  let f (n : ℕ) := logHeight (2*N)^2 / (π^3*(n:ℝ)^2)
  refine ⟨sum_pos (fun n _ => integer_positive n) ⟨N,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩,?_⟩
  calc
    _ ≤ ∑ n ∈ Ico N (2*N), (f n - f (n+1)) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      simpa only [f,Nat.cast_succ] using
        integer_telescoping (hN.trans_le hl) (logHeight_mono (Nat.succ_pos n) hu)
    _ = f N - f (2*N) := by
      rw [sum_Ico_eq_sub _ (by omega),sum_range_sub' f,sum_range_sub' f]
      ring
    _ = _ := by
      have hlog : logHeight (2*N) = log (42*(N:ℝ)) := by
        unfold logHeight
        push_cast
        congr 1
        ring
      simp only [f,hlog,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      ring

/-- Every nonempty dyadic band gives a strict lower bound. -/
theorem band_interval {N : ℕ} (hN : 0 < N) :
    0 < π⁻¹ - bandReading N ∧
    π⁻¹ - bandReading N ≤
      3 * log (42*(N:ℝ))^2 / (4 * π^3 * (N:ℝ)^2 * bandWeight N) := by
  have hw : 0 < bandWeight N := zero_lt_one.trans_le (band_weight_ge hN)
  have he : π⁻¹ - bandReading N =
      (∑ n ∈ Ico N (2*N), integerDeficit n) / bandWeight N := by
    rw [← band_gap, bandReading,sub_div,mul_div_cancel_right₀ _ hw.ne']
  rw [he,← div_div]
  exact ⟨div_pos (band_deficit hN).1 hw,div_le_div_of_nonneg_right (band_deficit hN).2 hw.le⟩

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.weight_sum
#print axioms SuperZeta.RelativeSeries.band_formula
#print axioms SuperZeta.RelativeSeries.band_weight_ge
#print axioms SuperZeta.RelativeSeries.band_gap
#print axioms SuperZeta.RelativeSeries.band_deficit
#print axioms SuperZeta.RelativeSeries.band_interval
