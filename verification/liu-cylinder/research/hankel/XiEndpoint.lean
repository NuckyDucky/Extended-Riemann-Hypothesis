import XiCriterion
import XiReduced
import XiDyadic

/-! Critical normalization uses one exponent on the finite grid.
No endpoint estimate for interpolation between grid points is needed. -/
noncomputable section
namespace XiTent
open XiTail Real FieldTarget FieldTarget.NewtonReview NumberField ArtinPrimitiveRootsConjecture
open SquareTest SquareTest.SpectralReview SquareTest.PrimeExpansion

def Critical (P : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2, gridSum P (1/2) n ≤ (n:ℝ)^ε

theorem sandwich (P : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1/2 ≤ t) :
    gridSum P t n * (n:ℝ)^(2*(t-1/2)) ≤ gridSum P (1/2) n ∧
    gridSum P (1/2) n ≤ gridSum P t n * (n:ℝ)^(3*(t-1/2)) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have aux (k : ℕ) (hk : k ∈ Finset.Ico n (n^2)) :
      2*log n ≤ log ((n:ℝ)*k) ∧ log ((n:ℝ)*k) ≤ 3*log n := by
    obtain ⟨h,h'⟩ := Finset.mem_Ico.mp hk
    have hh : (n:ℝ) ≤ k := by exact_mod_cast h
    have hh' : (k:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast h'.le
    have hk0 : (0:ℝ) < k := by linarith
    have hi := log_le_log hk0 hh'
    rw [log_pow] at hi
    rw [log_mul hn0.ne' hk0.ne']
    push_cast at hi
    constructor <;> linarith [log_le_log hn0 hh]
  unfold gridSum
  rw [Finset.sum_mul,Finset.sum_mul]
  constructor
  all_goals
    refine Finset.sum_le_sum fun k hk => ?_
    rw [div_mul_eq_mul_div,mul_assoc,Real.rpow_def_of_pos hn0,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    apply Real.exp_le_exp.mpr
    obtain ⟨hl,hu⟩ := aux k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]

theorem critical_iff (P : ℝ → ℝ) : Critical P ↔ UnitBound P := by
  constructor
  · intro h t ht _ N
    obtain ⟨n,hn,hg⟩ := h (2*(t-1/2)) (by linarith) N
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine ⟨n,hn,(mul_le_mul_iff_left₀ (show 0 < (n:ℝ)^(2*(t-1/2)) by positivity)).mp ?_⟩
    rw [one_mul]
    exact (sandwich P (by omega : 2 ≤ n) ht.le).1.trans hg
  intro h ε he N
  let t := 1/2 + min (ε/3) (1/4)
  have ht : 1/2 < t := by unfold t; exact lt_add_of_pos_right _ (lt_min (by linarith) (by norm_num))
  have hu : t < 1 := by unfold t; linarith [min_le_right (ε/3) (1/4)]
  obtain ⟨n,hn,hg⟩ := h t ht hu N
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨n,hn,(sandwich P (by omega : 2 ≤ n) ht.le).2.trans ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg (by linarith) _)) ?_
  rw [one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by unfold t; linarith [min_le_left (ε/3) (1/4)])

variable (K : Type) [Field K] [NumberField K]

def deficit (B : ℕ) := XiVariation.P (XiReduced.a K B)

theorem signed_deficit (B : ℕ) {X : ℝ} (hx : 0 < X) :
    deficit K B X = X * ∫ y in X..2*X, XiDyadic.Δ (XiReduced.a K B) y / y^2 :=
  XiDyadic.identity _ hx

theorem grid_to_area (B : ℕ) (h : Critical (deficit K B)) : AreaWindows (Z K) := by
  have hc := XiReduced.continuous_P (XiReduced.a K B)
  apply monotone_area K hc (XiReduced.Z_le K B)
  apply gridWindows (deficit K B) (deficit K B) hc _ ((unit_iff_grid _).mp ((critical_iff _).mp h))
  intro θ ht ht'
  exact XiVariation.variation _ (Module.finrank ℚ K) (Nat.cast_nonneg _)
    (XiReduced.a_nonneg K B) (XiReduced.a_le K B) θ ht ht'

theorem grid_field (B : ℕ) (h : Critical (deficit K B)) : DedekindZetaRH K :=
  field_of_area K (grid_to_area K B h)
theorem grid_matrices (B : ℕ) (h : Critical (deficit K B)) :
    ∀ n, (freshMatrix K n).PosSemidef := (field_iff_psd K).mp (grid_field K B h)
theorem grid_floor (B : ℕ) (h : Critical (deficit K B)) :
    uniformFloor K 1 := (field_iff_unit_floor K).mp (grid_field K B h)

theorem grid_ERH (h : ∀ (L : Type) [Field L] [NumberField L], ∃ B, Critical (deficit L B)) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  apply statement_iff_psd.mpr
  intro L _ _
  obtain ⟨B,hB⟩ := h L
  exact grid_matrices L B hB

#print axioms sandwich
#print axioms critical_iff
#print axioms signed_deficit
#print axioms grid_to_area
#print axioms grid_field
#print axioms grid_matrices
#print axioms grid_floor
#print axioms grid_ERH
end XiTent
end
