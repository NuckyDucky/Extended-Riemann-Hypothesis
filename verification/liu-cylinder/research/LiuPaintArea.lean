import LiuPaintPair
import LiuAreaEven

/-! Evaluate the translation matrix on the existing three cyclic readings.
The field values come from the analytic construction, not from choosing
a Frobenius representative. -/
noncomputable section
namespace FieldTarget.PaintBlock
open AreaReview AreaReview.Scale MeasureTheory StripCover ArtinPrimitiveRootsConjecture
open scoped ComplexConjugate

def small (F : ℂ → ℂ) (d : ℂ → ℝ) (n : ℕ) (t : ℝ) : Set ℂ :=
  {s ∈ rightBox n | -pair T (probe (d s) (F s)) (probe (d s) (F s)) < 18*t^2}

theorem small_eq (F : ℂ → ℂ) (d : ℂ → ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    small F d n t = low F (rightBox n) t := by
  ext s
  simp only [small,low,Set.mem_ofPred_eq,(diagonal (d s) (F s)).1]
  exact and_congr_right fun _ => by
    constructor
    · intro h
      by_contra! h'
      linarith [pow_le_pow_left₀ ht.le h' 2]
    · intro h
      linarith [sq_lt_sq' (by linarith [norm_nonneg (F s)] : -t < ‖F s‖) h]

def PaintArea (F : ℂ → ℂ) (d : ℂ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
    volume (small F d n (level k)) < ENNReal.ofReal (budget n (level k))

theorem field_iff_paint (K : Type) [Field K] [NumberField K] (d : ℂ → ℝ) :
    DedekindZetaRH K ↔ PaintArea (mixedThetaEntireReading K) d := by
  rw [field_iff_sparse]
  constructor
  · intro h N
    obtain ⟨n,hn,k,hk⟩ := h N
    refine ⟨n,hn,k,?_⟩
    rw [small_eq _ _ _ (level_pos k)]
    exact (measure_mono low_subset_hits).trans_lt hk
  · intro h
    apply (sparse_iff (mixedThetaEntireReading_differentiable K).differentiableOn).mpr
    apply thin_of_one_scale
    intro N
    obtain ⟨n,hn,k,hk⟩ := h N
    rw [small_eq _ _ _ (level_pos k)] at hk
    exact ⟨n,hn,level k,level_pos k,level_le k,hk⟩

/-- The fixed pairing recovers the logarithmic derivative from a supplied
value and its first derivative, wherever the value is nonzero. -/
theorem log_read (F : ℂ → ℂ) (s : ℂ) (h : F s ≠ 0) (d e : ℝ) :
    read (probe d (F s)) (probe e (deriv F s)) /
      read (probe d (F s)) (probe d (F s)) = deriv F s / F s :=
  recover d e _ _ h

/-- The same matrix evaluates the squared truncation error of the
even Taylor approximation at its original, unsquared input. -/
theorem paired_error (K : Type) [Field K] [NumberField K] (m : ℕ) (s : ℂ) (d : ℝ) :
    let z := mixedThetaEntireReading K s - paired K m s;
    -pair T (probe d z) (probe d z) = 18 * ‖z‖^2 := (diagonal d _).1

theorem actual_sextic (d : ℂ → ℝ) :
    DedekindZetaRH Discriminant23GaloisField ↔
      PaintArea (mixedThetaEntireReading Discriminant23GaloisField) d :=
  field_iff_paint _ d

end FieldTarget.PaintBlock
end
#print axioms FieldTarget.PaintBlock.field_iff_paint
#print axioms FieldTarget.PaintBlock.log_read
#print axioms FieldTarget.PaintBlock.actual_sextic
