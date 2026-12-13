import OddDottieTail

/-!
# Replacing the external scale by a second, disjoint block of roots

The product over levels 1 through N amplifies a logarithmic scale
error by 2N. I estimate the reciprocal scale from levels N+1 through
2N with an error that survives this amplification.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds Real Finset Filter Topology
noncomputable section

def bandMass (N : ℕ) : ℝ := ∑ n ∈ Ico N (2*N), rawPair n

def fromRoots (N : ℕ) : ℝ :=
  ∏ n ∈ range N, (((n:ℝ)+1)/bandReading N)^2 / ((x (levelHeight n))^2+(levelHeight n)^2)

def rootTail (N : ℕ) : ℝ :=
  (logHeight N^2 + 2*logHeight N + 2)/(9*(N:ℝ)) +
    log (42*(N:ℝ))^2 / (18*(N:ℝ)*bandMass N)

theorem mass_pos {N : ℕ} (hN : 0 < N) : 0 < bandMass N := by
  apply sum_pos _ ⟨N,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  intro n _
  have hx := (show 0 < position n by unfold position; positivity).trans_le
    (level_coordinates n).2.1
  dsimp [rawPair]
  positivity

theorem band_pos {N : ℕ} (hN : 0 < N) : 0 < bandReading N :=
  div_pos (mass_pos hN) (zero_lt_one.trans_le (band_weight_ge hN))

theorem root_scale {N : ℕ} (hN : 0 < N) :
    fromRoots N = dottiePrefix N * (π⁻¹/bandReading N)^(2*N) := by
  rw [fromRoots,dottiePrefix,pow_mul]
  have hc : ((π⁻¹/bandReading N)^2)^N =
      ∏ _n ∈ range N, (π⁻¹/bandReading N)^2 := by rw [prod_const,card_range]
  rw [hc,← prod_mul_distrib]
  refine prod_congr rfl fun n _ => ?_
  have ht := (levelHeight_spec n).1
  have hd : 0 < (x (levelHeight n))^2+(levelHeight n)^2 := by positivity
  have hq := band_pos hN
  unfold dottieFactor endpoint
  field_simp

theorem scale_log {N : ℕ} (hN : 0 < N) :
    0 ≤ (2*(N:ℝ))*log (π⁻¹/bandReading N) ∧
    (2*(N:ℝ))*log (π⁻¹/bandReading N) ≤ log (42*(N:ℝ))^2 / (18*(N:ℝ)*bandMass N) := by
  have hq := band_pos hN
  have hw := zero_lt_one.trans_le (band_weight_ge hN)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hb := mass_pos hN
  obtain ⟨hl,hu⟩ := band_interval hN
  constructor
  · exact mul_nonneg (by positivity) (log_nonneg ((one_le_div hq).mpr (sub_pos.mp hl).le))
  · calc
      _ ≤ 2*(N:ℝ)*((π⁻¹-bandReading N) / bandReading N) := by
        rw [sub_div,div_self hq.ne']
        exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by positivity)
      _ ≤ 2*(N:ℝ)*((3*log (42*(N:ℝ))^2 /
            (4*π^3*(N:ℝ)^2*bandWeight N))/bandReading N) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hq.le) (by positivity)
      _ = (3*log (42*(N:ℝ))^2)/(2*π^3*(N:ℝ)*bandMass N) := by
        rw [show bandReading N = bandMass N / bandWeight N by rfl]
        field_simp
        ring
      _ ≤ _ := by
        have hπ : 27 ≤ π^3 := by
          exact le_trans (by norm_num : (27:ℝ) ≤ 3^3)
            (pow_le_pow_left₀ (by norm_num) pi_gt_three.le 3)
        rw [show log (42*(N:ℝ))^2 / (18*(N:ℝ)*bandMass N) =
            3*log (42*(N:ℝ))^2 / (2*27*(N:ℝ)*bandMass N) by ring]
        gcongr

theorem fromRoots_log {N : ℕ} (hN : 4 ≤ N) :
    0 ≤ log (fromRoots N / dottie) ∧ log (fromRoots N / dottie) ≤ rootTail N := by
  have hp : 0 < N := by omega
  have hq := band_pos hp
  have hpos := prefix_pos N
  have hd := dottie_spec.1.1
  have hπ : 9 ≤ π^2 := by nlinarith [pi_gt_three]
  have h1 := dottie_interval hN
  have h2 := scale_log hp
  rw [root_scale hp,mul_div_right_comm,log_mul (by positivity) (by positivity),log_pow]
  push_cast
  refine ⟨add_nonneg h1.1 h2.1,add_le_add (h1.2.trans ?_) h2.2⟩
  have hm : 0 ≤ logHeight N ^ 2 + 2 * logHeight N + 2 := by nlinarith [sq_nonneg (logHeight N + 1)]
  unfold logTail
  gcongr

theorem fromRoots_bounds {N : ℕ} (hN : 4 ≤ N) :
    fromRoots N / exp (rootTail N) ≤ dottie ∧ dottie ≤ fromRoots N := by
  have hd := dottie_spec.1.1
  have h : 0 < N := by omega
  have hp : 0 < fromRoots N / dottie := by
    rw [root_scale h]
    have hq := band_pos h
    have he := prefix_pos N
    positivity
  obtain ⟨hl,hu⟩ := fromRoots_log hN
  rw [log_le_iff_le_exp hp] at hu
  rw [← exp_le_exp,exp_zero,exp_log hp,le_div_iff₀ hd,one_mul] at hl
  refine ⟨(div_le_iff₀ (exp_pos _)).mpr ?_,hl⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp hu

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.mass_pos
#print axioms SuperZeta.RelativeSeries.band_pos
#print axioms SuperZeta.RelativeSeries.root_scale
#print axioms SuperZeta.RelativeSeries.scale_log
#print axioms SuperZeta.RelativeSeries.fromRoots_log
#print axioms SuperZeta.RelativeSeries.fromRoots_bounds
