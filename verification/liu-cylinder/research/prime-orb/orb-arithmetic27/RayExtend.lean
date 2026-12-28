import RayResult

/-! ## One constant for the entire range above two -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points
variable {K : Type} [Field K] [NumberField K] {T x : ℝ} {M : ℕ}

lemma residual_bound (g : Gal(K/ℚ)) (hx : 0 ≤ x) (xt : x ≤ T) :
    |residual g x| ≤ cut (pooled K) T + T := by
  have b : cut (ordinary g) x ≤ cut (pooled K) T := by
    refine le_trans ?_ (cut_mono (pooled_nonneg K) xt)
    exact sum_le_sum fun p _ => single_le_sum (fun i _ => ordinary_nonneg i p) (mem_univ g)
  have d : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have c : center K x ≤ T := (div_le_self hx d).trans xt
  have t0 := hx.trans xt
  rw [residual,abs_le]
  constructor <;> linarith only [c,b,t0,center_nonneg K hx,cut_nonneg (pooled_nonneg K) T,
    cut_nonneg (ordinary_nonneg g) x]

lemma absorb_compact (K : Type) [Field K] [NumberField K] (M : ℕ)
    {B : ℝ} (hB : 1 ≤ B) (one : 1 ≤ T)
    (h : ∀ x ≥ T, intervalsAt K M B x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ≥ (1:ℝ)/2, intervalsAt K M C x := by
  let U := cut (pooled K) T + T
  let D := B * loss M T + 2*U
  let e := ((1:ℝ)/2)^M / floorScale T
  have top := scale_pos T
  have ep : 0 < e := by unfold e; positivity
  have b := zero_lt_one.trans_le hB
  have t := zero_lt_one.trans_le one
  have u : 0 ≤ U := add_nonneg (cut_nonneg (pooled_nonneg K) _) t.le
  have d : 0 ≤ D := by have := loss_pos M t;unfold D;positivity
  have big : B ≤ B+D/e := le_add_of_nonneg_right (div_nonneg d ep.le)
  refine ⟨B+D/e,hB.trans big,?_⟩
  intro x hx y hy g
  have x0 : 0 ≤ x := by linarith only [hx]
  have p := loss_pos M (show 0 < x by linarith only [hx])
  rcases le_total T x with high | low
  · exact (h x high y hy g).trans (mul_le_mul_of_nonneg_right big p.le)
  have eq : |residual g y - residual g x| =
      |cut (ordinary g) y - cut (ordinary g) x - (y-x)/Module.finrank ℚ K| := by
    rw [residual_sub];rfl
  rw [← eq]
  have sy : |residual g y| ≤ B*loss M T + U := by
    rcases le_total y T with le|le
    · exact (residual_bound g (x0.trans hy) le).trans
        (le_add_of_nonneg_left (mul_nonneg b.le (loss_pos M t).le))
    have a : |residual g y - residual g T| ≤ B*loss M T := by
      rw [residual_sub];exact h T le_rfl y le g
    have v : |residual g T| ≤ U := residual_bound g t.le le_rfl
    simpa only [sub_add_cancel] using (abs_add_le (residual g y-residual g T) (residual g T)).trans
      (add_le_add a v)
  have q : e ≤ loss M x := div_le_div₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hx M)
    (scale_pos _) (scale_mono low)
  calc
    _ ≤ D := (abs_sub ..).trans (le_trans (add_le_add sy (residual_bound g x0 low))
      (by unfold D U;linarith))
    _ = D/e*e := (div_mul_cancel₀ _ ep.ne').symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left b.le) q ep.le (b.le.trans big)

theorem global_intervals (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (C : ℝ), 100 ≤ M ∧ 1 ≤ C ∧
      ∀ x ≥ (1:ℝ)/2, intervalsAt K M C x := by
  obtain ⟨M,B,m,b,h⟩ := all_intervals K
  obtain ⟨C,c,cap⟩ := absorb_compact K M b (beginAt_one M) h
  exact ⟨M,C,m,c,cap⟩

#print axioms residual_bound
#print axioms absorb_compact
#print axioms global_intervals
end OrbArithmetic.Sharp
