import ReflectedClassCounts
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Quaternion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter Topology

namespace FlippedEdgeBounds

/-- Subtract the two traversals at the same abscissa before taking the positive part. -/
theorem paired_positive_le (u v paint : ℝ) :
    max (u-v) 0 ≤ max (u-paint) 0 + max (paint-v) 0 := by
  apply max_le
  · linarith only [le_max_left (u-paint) 0, le_max_left (paint-v) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- Every internal cut occurs with both orientations, with no loss for chaining bands. -/
theorem shared_edges_cancel (phase : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (phase k - phase (k+1)) = phase 0 - phase n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- One canonical Euler logarithm is controlled by the disk containing its input. -/
theorem one_eigenvalue_log_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1-z)‖ ≤ -Real.log (1-r) := by
  have hc := Complex.hasSum_taylorSeries_neg_log' (hz.trans_lt hr)
  have h0 := (norm_nonneg z).trans hz
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg h0).symm ▸ hr)
  rw [← hs.tsum_eq]
  calc
    ‖Complex.log (1-z)‖ = ‖∑' n : ℕ, z ^ (n+1) / (n+1)‖ := by rw [hc.tsum_eq, norm_neg]
    _ ≤ ∑' n : ℕ, ‖z ^ (n+1) / (n+1)‖ := norm_tsum_le_tsum_norm hc.summable.norm
    _ ≤ _ := by
      apply Summable.tsum_le_tsum _ hc.summable.norm hs.summable
      intro n
      simp only [norm_div, norm_pow, ← Nat.cast_succ, Complex.norm_natCast]
      gcongr

private theorem tail_log_step {x : ℝ} (hx : 0 < x) :
    Real.log ((x+1)^2 / (x*(x+2))) =
      Real.log (1+1/x) - Real.log (1+1/(x+1)) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- Summing over every integer after Y majorizes the omitted prime phases.
The factor four allows two local eigenvalues at each of two endpoints.
The bound is in radians, before the reflected contour normalization by π. -/
theorem exterior_phase_tail {Y : ℕ} (hY : 0 < Y) {terms : ℕ → ℝ} {s : ℝ}
    (hs : HasSum terms s)
    (hp : ∀ k : ℕ, |terms k| ≤ 4 * Real.log
      (((Y : ℝ)+k+1)^2 / (((Y : ℝ)+k)*((Y : ℝ)+k+2)))) :
    |s| ≤ 4 * Real.log (1 + 1/(Y : ℝ)) := by
  let phase (k : ℕ) := Real.log (1 + 1/((Y : ℝ)+k))
  have y : (0 : ℝ) < Y := by exact_mod_cast hY
  have hterm (k : ℕ) : |terms k| ≤ 4 * (phase k - phase (k+1)) := by
    have hk := hp k
    rw [tail_log_step (by positivity : 0 < (Y : ℝ) + k)] at hk
    simpa only [phase, Nat.cast_add, Nat.cast_one, add_assoc] using hk
  apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hs.tendsto_sum_nat)
  apply Filter.Eventually.of_forall
  intro n
  calc
    |∑ k ∈ Finset.range n, terms k| ≤ ∑ k ∈ Finset.range n, |terms k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, 4 * (phase k - phase (k+1)) :=
      Finset.sum_le_sum (fun k _ ↦ hterm k)
    _ = 4 * (phase 0 - phase n) := by rw [← Finset.mul_sum, shared_edges_cancel]
    _ ≤ 4 * Real.log (1 + 1/(Y : ℝ)) := by
      have hpos : 0 ≤ phase n := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      simp only [phase, Nat.cast_zero, add_zero] at *
      linarith only [hpos]

/-- Outward six-place upper bound for the two-ended Euler angle allowance after 2,3,5. -/
theorem three_prime_allowance :
    4 / Real.pi * Real.log (8 * Real.pi^2 / 75) < 65462 / 1000000 := by
  have hsq : Real.pi^2 < (3.141593 : ℝ)^2 := by
    exact sq_lt_sq' (by linarith only [Real.pi_pos]) Real.pi_lt_d6
  have hh : 8 * Real.pi^2 / 75 < Real.exp (514135 / 10000000) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 514135 / 10000000) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    linarith only [hsq]
  have hlog := (Real.log_lt_iff_lt_exp (by positivity : 0 < 8 * Real.pi^2 / 75)).mpr hh
  rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
  linarith only [hlog, Real.pi_gt_d6]

open Complex
open scoped ComplexConjugate

/-- A control with the same two reflections as the completed class factor. -/
noncomputable def plantedQuartet (T : ℝ) (w : ℂ) : ℂ :=
  ((w-1/2-T*I)^2-(1/4 : ℂ)^2) * ((w-1/2+T*I)^2-(1/4 : ℂ)^2)

theorem planted_quartet_mirrors_and_zeros (T : ℝ) (w : ℂ) :
    plantedQuartet T (1-conj w) = conj (plantedQuartet T w) ∧
    plantedQuartet T (conj w) = conj (plantedQuartet T w) ∧
    plantedQuartet T (1/4 + T*I) = 0 ∧ plantedQuartet T (3/4 + T*I) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [plantedQuartet, map_mul, map_sub, map_add, map_pow, map_div₀,
    map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  all_goals ring

/-- The middle reading in two consecutive flipped bands survives as a real squared magnitude. -/
theorem flipped_complex_join (a b c : ℂ) :
    (a * conj b) * (b * conj c) = ((‖b‖^2 : ℝ) : ℂ) * (a * conj c) := by
  calc
    _ = (conj b * b) * (a * conj c) := by ring
    _ = _ := by rw [Complex.conj_mul', Complex.ofReal_pow]

open scoped Quaternion

/-- The same cancellation holds in ordered Hamilton paint, including noncommuting inputs. -/
theorem flipped_quaternion_join (a b c : ℍ[ℝ]) :
    (a * star b) * (b * star c) = Quaternion.normSq b • (a * star c) := by
  calc
    _ = a * ((star b * b) * star c) := by simp only [mul_assoc]
    _ = _ := by rw [Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul, mul_smul_comm]

/-- A fixed endpoint error less than half a turn determines at most one count. -/
theorem count_unique (a b : ℕ) (reading err : ℝ) (he : err < 1/2)
    (ha : |(a : ℝ)-reading| ≤ err) (hb : |(b : ℝ)-reading| ≤ err) : a = b := by
  have h1 := (abs_le.mp ha)
  have h2 := (abs_le.mp hb)
  have hlt : (a : ℝ) < b + 1 := by linarith
  have hgt : (b : ℝ) < a + 1 := by linarith
  have ab : a < b+1 := by exact_mod_cast hlt
  have ba : b < a+1 := by exact_mod_cast hgt
  omega

end FlippedEdgeBounds

namespace FieldTarget

open ArtinPrimitiveRootsConjecture MeasureTheory Complex
open scoped ComplexConjugate
local notation "classCount" => discriminant23CharacterCountingFunction.stripZeroCount

/-- The actual field's horizontal angular speed at a fixed height. -/
noncomputable def discriminant23HorizontalSlope (t x : ℝ) : ℝ :=
  let w : ℂ := x + t * Complex.I
  (deriv discriminant23CharacterFold w / discriminant23CharacterFold w).im

/-- A holomorphic realization of the product of the bottom value and the flipped top value. -/
noncomputable def discriminant23FlippedProduct (a b : ℝ) (z : ℂ) : ℂ :=
  discriminant23CharacterFold (z+a*I) * discriminant23CharacterFold (z-b*I)

private theorem cut_conj (x b : ℝ) : conj ((x : ℂ)+b*I) = x-b*I := by simp [sub_eq_add_neg]

theorem discriminant23_flippedProduct_on_cut (a b x : ℝ) :
    discriminant23FlippedProduct a b x =
      discriminant23CharacterFold (x+a*I) * conj (discriminant23CharacterFold (x+b*I)) := by
  rw [discriminant23FlippedProduct, ← cut_conj, discriminant23_characterFold_conj]

theorem discriminant23_flippedProduct_join (a b c x : ℝ) :
    discriminant23FlippedProduct a b x * discriminant23FlippedProduct b c x =
      ((‖discriminant23CharacterFold (x+b*I)‖^2 : ℝ) : ℂ) * discriminant23FlippedProduct a c x := by
  simp only [discriminant23_flippedProduct_on_cut, FlippedEdgeBounds.flipped_complex_join]

/-- The angular speed of the one holomorphic product equals the signed slope difference. -/
theorem discriminant23_flippedProduct_speed (a b x : ℝ)
    (ha : discriminant23CharacterFold (x+a*I) ≠ 0)
    (hb : discriminant23CharacterFold (x+b*I) ≠ 0) :
    (logDeriv (discriminant23FlippedProduct a b) x).im =
      discriminant23HorizontalSlope a x - discriminant23HorizontalSlope b x := by
  let f := discriminant23CharacterFold
  have hdiff : Differentiable ℂ f := discriminant23CharacterCountingFunction.differentiable
  have hconj : conj ∘ f ∘ conj = f := by
    funext z
    simp only [Function.comp_apply, f, discriminant23_characterFold_conj, Complex.conj_conj]
  have hder := congrFun (deriv_conj_conj (f := f)) (conj ((x : ℂ)+b*I))
  rw [hconj] at hder
  have hs : deriv f (x-b*I) = conj (deriv f (x+b*I)) := by
    simp only [Function.comp_apply, Complex.conj_conj] at hder
    rwa [cut_conj] at hder
  have hv : f (x-b*I) = conj (f (x+b*I)) := by
    simpa only [cut_conj] using discriminant23_characterFold_conj ((x : ℂ)+b*I)
  have hb' : f (x-b*I) ≠ 0 := by
    intro hz
    apply hb
    simpa only [map_zero, Complex.conj_conj] using congrArg conj (hv.symm.trans hz)
  change (logDeriv ((fun z : ℂ ↦ f (z+a*I)) * (fun z : ℂ ↦ f (z-b*I))) x).im = _
  rw [logDeriv_mul (f := fun z : ℂ ↦ f (z+a*I)) (g := fun z : ℂ ↦ f (z-b*I)) (x : ℂ) ha hb'
    (hdiff.comp (differentiable_id.add_const _)).differentiableAt
    (hdiff.comp (differentiable_id.sub_const _)).differentiableAt]
  change Complex.im _ = (deriv f (x+a*I) / f (x+a*I)).im - (deriv f (x+b*I) / f (x+b*I)).im
  simp only [logDeriv_apply, deriv_comp_sub_const, deriv_comp_add_const]
  rw [hs, hv, ← map_div₀, Complex.add_im, Complex.conj_im, sub_eq_add_neg]

/-- Flip the top half-edge before integrating. The reflected left half supplies
the same contribution, giving the normalization by π for the full boundary. -/
theorem discriminant23_integral_of_flipped_edges (a b : ℝ)
    (ha : IntervalIntegrable (discriminant23HorizontalSlope a) volume (1/2) 2)
    (hb : IntervalIntegrable (discriminant23HorizontalSlope b) volume (1/2) 2) :
    ((∫ x in (1/2 : ℝ)..2, discriminant23HorizontalSlope a x) +
      (∫ x in (2 : ℝ)..(1/2), discriminant23HorizontalSlope b x)) / Real.pi =
      (∫ x in (1/2 : ℝ)..2, discriminant23HorizontalSlope a x - discriminant23HorizontalSlope b x) / Real.pi := by
  rw [intervalIntegral.integral_sub ha hb,
    intervalIntegral.integral_symm (f := discriminant23HorizontalSlope b) (1/2 : ℝ) 2,
    sub_eq_add_neg]

/-- After a checked prefix only the two ends of each cumulative positive-height
band need readings. A certified upper count less than two beyond the line
witnesses excludes every off-line pair at arbitrarily high checkpoints. -/
theorem discriminant23_dedekindRH_of_endpoint_checkpoints (base : ℝ)
    (hbase : classCount base (fun _ ↦ True) = classCount base (fun z ↦ z.re = 1/2))
    (h : ∀ H > base, ∃ T ≥ H, ∃ (reading err : ℝ) (line : ℕ),
      (classCount T (fun z ↦ base < z.im) : ℝ) ≤ reading + err ∧
      reading + err < (line : ℝ) + 2 ∧
      line ≤ classCount T (fun z ↦ base < z.im ∧ z.re = 1/2)) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply discriminant23_dedekindRH_of_positive_band_cover base hbase
  intro t ht
  obtain ⟨T, hT, reading, err, line, hc, hbudget, hline⟩ := h t ht
  refine ⟨base, T, _, line, ht, hT, Nat.le_refl _, hline, ?_⟩
  exact_mod_cast (lt_of_le_of_lt hc hbudget)

end FieldTarget

#print axioms FlippedEdgeBounds.paired_positive_le
#print axioms FlippedEdgeBounds.shared_edges_cancel
#print axioms FlippedEdgeBounds.one_eigenvalue_log_bound
#print axioms FlippedEdgeBounds.exterior_phase_tail
#print axioms FlippedEdgeBounds.three_prime_allowance
#print axioms FlippedEdgeBounds.planted_quartet_mirrors_and_zeros
#print axioms FlippedEdgeBounds.flipped_complex_join
#print axioms FlippedEdgeBounds.flipped_quaternion_join
#print axioms FlippedEdgeBounds.count_unique
#print axioms FieldTarget.discriminant23_integral_of_flipped_edges
#print axioms FieldTarget.discriminant23_flippedProduct_on_cut
#print axioms FieldTarget.discriminant23_flippedProduct_join
#print axioms FieldTarget.discriminant23_flippedProduct_speed
#print axioms FieldTarget.discriminant23_dedekindRH_of_endpoint_checkpoints
