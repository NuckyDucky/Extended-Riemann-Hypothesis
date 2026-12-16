import SquareDiskBound
import SquareAnchor

/-! Infinitely many distinct zeros of the mixed-theta determinant, proved
without root-location hypotheses. The last implication takes the sole
remaining shifted determinant condition at the actual Euler center. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Complex NumberField ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient

/-- The squared coordinates corresponding to s = 2n. -/
def evenPoint (n : ℕ) : ℂ := (2*(n:ℂ)-1/2)^2

theorem even_norm {n : ℕ} (hn : 1 ≤ n) :
    ‖evenPoint n‖ = (2*(n:ℝ)-1/2)^2 := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [evenPoint,norm_pow]
  congr 1
  simpa using Complex.norm_of_nonneg (show 0 ≤ 2*(n:ℝ)-1/2 by linarith)

theorem even_top : Tendsto (fun n => ‖evenPoint n‖) atTop atTop := by
  apply tendsto_atTop_mono' _ _ square_top
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [even_norm hn]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2

theorem even_ratio : ∀ᶠ n : ℕ in atTop, ‖evenPoint (n+1)‖ ≤ 9*‖evenPoint n‖ := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [even_norm (by omega), even_norm hn,Nat.cast_succ,
    show (9:ℝ) = 3^2 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

variable (K : Type) [Field K] [NumberField K]

theorem even_value {n : ℕ} (hn : 1 ≤ n) :
    ‖D K (evenPoint n)‖ =
      2*(n:ℝ)*(2*n-1) * (G K n * ‖dedekindZeta K (2*(n:ℂ))‖) := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 < (2*(n:ℂ)).re := by simp [mul_re]; linarith
  have he : mixedThetaEntireReading K (2*(n:ℂ)) = D K (evenPoint n) :=
    congrFun (factorD K) _
  have hv : ‖1 - 2*(n:ℂ)‖ = 2*(n:ℝ)-1 := by
    rw [norm_sub_rev]
    simpa using Complex.norm_of_nonneg (show 0 ≤ 2*(n:ℝ)-1 by linarith)
  rw [← he,reading_right K hs,norm_mul,norm_mul,hv,norm_mul,norm_mul,
    norm_ofNat,norm_natCast,G]

/-- On the same path where a finite zero set would bound the ratios,
the actual completed factors force them past every positive constant. -/
theorem large_ratio (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * ‖D K (evenPoint n)‖ < ‖D K (evenPoint (n+1))‖ := by
  obtain ⟨H,_,hH⟩ := zeta_upper K
  filter_upwards [eventually_ge_atTop 1,(step_top K).eventually_gt_atTop (C*H)] with n hn hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ n+1 := by omega
  have hgn := G_pos K hn
  have hgn' := G_pos K h1
  have hx := hH (2*(n:ℂ)) (by simp [mul_re]; linarith)
  have hy : 1 ≤ ‖dedekindZeta K (2*((n+1:ℕ):ℂ))‖ := by
    simpa only [ofReal_mul,ofReal_ofNat,ofReal_natCast] using
      zeta_lower K (2*((n+1:ℕ):ℝ)) (by push_cast; linarith)
  have h0 : 0 < 2*(n:ℝ)*(2*n-1) := by
    apply mul_pos <;> linarith
  rw [even_value K hn,even_value K h1]
  calc
    _ = 2*(n:ℝ)*(2*n-1) * (G K n * (C * ‖dedekindZeta K (2*(n:ℂ))‖)) := by ring
    _ < 2*(n:ℝ)*(2*n-1) * (G K n * step K n) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
        ((mul_le_mul_of_nonneg_left hx hc.le).trans_lt hs) hgn) h0
    _ ≤ _ := by
      rw [← G_step K hn]
      apply mul_le_mul _ (le_mul_of_one_le_right hgn'.le hy) hgn'.le
      · push_cast
        nlinarith
      · push_cast
        nlinarith

theorem infinite_D : Set.Infinite {z | D K z = 0} := by
  intro hf
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  obtain ⟨C,hC,hb⟩ := finite_ratio (entireD K) hn (small_D K) hf evenPoint even_top even_ratio
  obtain ⟨n,h₁,h₂⟩ := (hb.and (large_ratio K C hC)).exists
  exact (not_lt_of_ge h₁) h₂

theorem field_of_minors_only (h : Minors (9/4) (atTwo K)) : DedekindZetaRH K :=
  infinite_anchor K h (infinite_D K)

theorem statement_of_minors_only
    (h : ∀ (L : Type) [Field L] [NumberField L], Minors (9/4) (atTwo L)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  fun L _ _ => (PaintBlock.entire_iff_field L).mpr (field_of_minors_only L (h L))

/-- The polynomial is chosen first. Only one successful shift is needed,
and its position may depend on that polynomial. -/
theorem minors_iff_difference {a : ℝ} (ha : 0 < a) (b : ℕ → ℂ) :
    Minors a b ↔ ∀ (N : ℕ) (p : ℕ → ℝ), ∃ t : ℕ,
      0 ≤ (LiuMoments.H (LiuMoments.diff (scaled a b N p t)) 2).det := by
  constructor
  · intro h N p
    obtain ⟨m,hm,hb⟩ := minors_late h N p 2
    refine ⟨m-2,?_⟩
    rw [exactDet,Nat.sub_add_cancel hm]
    exact mul_nonneg (by positivity) hb
  · intro h N p
    obtain ⟨t,ht⟩ := h N p
    rw [exactDet] at ht
    exact ⟨t+2,nonneg_of_mul_nonneg_right ht (by positivity)⟩

theorem statement_of_difference
    (h : ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (p : ℕ → ℝ), ∃ t : ℕ,
      0 ≤ (LiuMoments.H (LiuMoments.diff (scaled (9/4) (atTwo L) N p t)) 2).det) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  statement_of_minors_only fun L _ _ => (minors_iff_difference (by norm_num) _).mpr (h L)

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.large_ratio
#print axioms FieldTarget.NewtonReview.SquareTest.infinite_D
#print axioms FieldTarget.NewtonReview.SquareTest.statement_of_minors_only
#print axioms FieldTarget.NewtonReview.SquareTest.statement_of_difference
