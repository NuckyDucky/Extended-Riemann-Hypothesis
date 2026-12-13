import DiskMatrixJet
import DottieRationalWeight

/-! # Exact rational columns and their outer circle bound -/
namespace FieldTarget.DiskMatrix

open Metric Finset Complex

noncomputable section

def value (b : ℚ × ℚ) : ℂ := (b.1 : ℝ) + I * (b.2 : ℝ)

def column {d : ℕ} (b : Fin d → ℚ × ℚ) (i : ℕ) : ℂ :=
  if h : i < d then value (b ⟨i,h⟩) else 0

def cap {d : ℕ} (b : Fin d → ℚ × ℚ) (R : ℝ) : ℝ :=
  ∑ i : Fin d, ‖value (b i)‖ * R ^ i.val

theorem norm_weight_le {c z : ℂ} {R : ℝ} {d : ℕ} (b : Fin d → ℚ × ℚ)
    (hz : z ∈ closedBall c R) : ‖dottieRationalWeight c b z‖ ≤ cap b R := by
  have hd : ‖z - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
  unfold dottieRationalWeight cap
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) (norm_nonneg _)

theorem monomial (a c : ℂ) (k n : ℕ) :
    iteratedDeriv n (fun z => a * (z - c)^k) c =
      if k = n then a * n.factorial else 0 := by
  rw [iteratedDeriv_const_mul_field a (fun z => (z-c)^k),
    iteratedDeriv_comp_sub_const n (fun z : ℂ => z ^ k) c]
  simp only [sub_self, iteratedDeriv_pow]
  rcases lt_trichotomy k n with h | h | h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h, h.ne]
  · subst k
    simp [Nat.descFactorial_self]
  · simp [zero_pow (Nat.sub_pos_of_lt h).ne', h.ne']

theorem weight_jet (c : ℂ) {d : ℕ} (b : Fin d → ℚ × ℚ) :
    jet (dottieRationalWeight c b) c = column b := by
  funext n
  let p := fun i : Fin d => fun z : ℂ => value (b i) * (z - c)^i.val
  have hp : dottieRationalWeight c b = ∑ i : Fin d, p i := by
    ext z : 1
    rw [Finset.sum_apply]
    rfl
  have hreg : ∀ i ∈ (univ : Finset (Fin d)), ContDiffAt ℂ (n : ℕ) (p i) c :=
    fun i _ => by unfold p; fun_prop
  rw [jet, hp, iteratedDeriv_sum hreg]
  simp only [p, monomial]
  by_cases hn : n < d
  · rw [sum_eq_single_of_mem (⟨n,hn⟩ : Fin d) (mem_univ _)]
    · simp [column, hn, Nat.factorial_ne_zero]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (Fin.ext h))
  · have hzero : ∀ i : Fin d, i.val ≠ n := fun i hi => hn (hi ▸ i.isLt)
    simp [column, hn, hzero]

/-- The first m Taylor entries of WF−1 are an ordinary matrix product minus e₀. -/
theorem product_entry {F : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F c)
    {d m : ℕ} (b : Fin d → ℚ × ℚ) (j : Fin m) :
    jet (defect (dottieRationalWeight c b) F) c j.val =
      (lower (jet F c) m).mulVec (fun i => column b i.val) j -
        (if j.val = 0 then 1 else 0) := by
  rw [mulVec_eq, defect_jet ((dottieRationalWeight_differentiable c b).analyticAt c) hF,
    weight_jet]

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.norm_weight_le
#print axioms FieldTarget.DiskMatrix.monomial
#print axioms FieldTarget.DiskMatrix.weight_jet
#print axioms FieldTarget.DiskMatrix.product_entry
