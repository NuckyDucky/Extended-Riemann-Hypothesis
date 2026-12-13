import TertiaryCounts

/-! Ordered log gaps and prime marks on a sharp shell. Matrix indices in this
file are zero-based. The (0,2) entry is the signed score. -/
namespace FieldTarget.PrimePairs.CylinderMatrix
open DyadicPrimeWindow Finset LiuStepFive TertiaryBridge TertiaryLiu
open scoped Classical
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def block (g c z : ℝ) : Mat := !![1, g, z; 0, 1, c; 0, 0, 1]

theorem compose (g c z h d w : ℝ) :
    block g c z * block h d w = block (g+h) (c+d) (z+w+g*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def event (g c : ℝ) := block g 0 0 * block 0 c 0

theorem order_defect (g c h d : ℝ) :
    (event g c * event h d) 0 2 - (event h d * event g c) 0 2 = g*d-h*c := by
  simp only [event,compose]
  change 0 + 0 + g*c + (0 + 0 + h*d) + (g+0)*(0+d) -
    (0 + 0 + h*d + (0 + 0 + g*c) + (h+0)*(0+c)) = _
  ring

def walk (d : ℕ → ℝ) (a : ℕ) : ℕ → Mat
  | 0 => block 0 0 0
  | n+1 => walk d a n * event (step (a+n)) (d (a+n) - d (a+n+1))

def spanLog (a n : ℕ) := Real.log ((a+n:ℕ):ℝ) - Real.log a

def localScore (d : ℕ → ℝ) (a n : ℕ) :=
  ∑ i ∈ range n, step (a+i) * (d (a+i) - d (a+n))

theorem width_sum (a n : ℕ) :
    ∑ i ∈ range n, step (a+i) = spanLog a n := by
  induction n with
  | zero => simp [spanLog]
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [spanLog,step,← Nat.add_assoc]
    ring

theorem product_formula (d : ℕ → ℝ) (a n : ℕ) :
    walk d a n = block (spanLog a n) (d a - d (a+n)) (localScore d a n) := by
  induction n with
  | zero => simp [walk,localScore,spanLog]
  | succ n ih =>
    rw [walk,ih,event,compose,compose]
    congr 1
    · rw [← width_sum,← width_sum,sum_range_succ]
      ring
    · rw [← Nat.add_assoc]
      ring
    · unfold localScore
      rw [sum_range_succ,← width_sum, sum_mul]
      simp only [← Nat.add_assoc]
      rw [show (∑ i ∈ range n, step (a+i) * (d (a+i) - d (a+n+1))) =
          (∑ i ∈ range n, step (a+i) * (d (a+i) - d (a+n))) +
          (∑ i ∈ range n, step (a+i) * (0 + (d (a+n) - d (a+n+1)))) by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun i _ => by ring]
      ring

theorem block_cap (d : ℕ → ℝ) (a n : ℕ) (r : ℝ)
    (hr : ∀ i < n, d (a+i) - d (a+n) ≤ r) :
    localScore d a n ≤ spanLog a n * r := by
  rw [← width_sum,sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hr i (mem_range.mp hi)) (step_nonneg _)

theorem cap_glue {g c z h d w r s : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hz : z ≤ g*r) (hw : w ≤ h*s) :
    (block g c z * block h d w) 0 2 ≤ (block g c (g*r) * block h d (h*s)) 0 2 ∧
    (block g c (g*r) * block h d (h*s)) 0 2 ≤ (g+h)*max (r+d) s := by
  rw [compose,compose]
  change z+w+g*d ≤ g*r+h*s+g*d ∧ g*r+h*s+g*d ≤ _
  constructor
  · linarith
  · nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (r+d) s) hg,
      mul_le_mul_of_nonneg_left (le_max_right (r+d) s) hh]

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem last_zero (m : ℕ) : discrepancy K L m m = 0 := by
  have he (F : Type) [Field F] [NumberField F] : splitCellSuffixCount F m m = 0 := by
    unfold splitCellSuffixCount
    rw [card_eq_zero,filter_eq_empty_iff]
    simp only [mem_filter,cellIndices,mem_range]
    grind
  rw [discrepancy,he,he]
  simp

theorem shell_matrix (m : ℕ) :
    walk (discrepancy K L m) 0 m =
    block (Real.log m) (discrepancy K L m 0) (score (weight K L) m) := by
  rw [product_formula,← tauCell_eq,tauCell_eq_liu]
  simp only [localScore,spanLog,Nat.zero_add,last_zero,sub_zero,Nat.cast_zero,Real.log_zero]
  rfl

theorem radial_product (tag : ℕ → Bool) (m : ℕ) (t : ℝ) :
    readout tag (weight K L) t m =
      Real.exp (t * (walk (discrepancy K L m) 0 m) 0 2) := by
  rw [readout_eq,shell_matrix]
  rfl

/-- The integer scan supplies the premises, separately from the Lean replay.
Both numerators here have already been divided by exp(1). -/
theorem finite_gap {cap old W : ℝ}
    (hc : cap ≤ 73255152870703231063 / 10^22)
    (ho : 73855354099885091453 / 10^22 ≤ old)
    (lo : 73289532396538410931 / 10^22 ≤ W)
    (hi : W ≤ 73289532396538410968 / 10^22) :
    cap ≤ 9995309082/10^10 * W ∧ 10077203617/10^10 * W ≤ old ∧ cap < W ∧ W < old := by
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

end
end FieldTarget.PrimePairs.CylinderMatrix

#print axioms FieldTarget.PrimePairs.CylinderMatrix.compose
#print axioms FieldTarget.PrimePairs.CylinderMatrix.order_defect
#print axioms FieldTarget.PrimePairs.CylinderMatrix.width_sum
#print axioms FieldTarget.PrimePairs.CylinderMatrix.product_formula
#print axioms FieldTarget.PrimePairs.CylinderMatrix.block_cap
#print axioms FieldTarget.PrimePairs.CylinderMatrix.cap_glue
#print axioms FieldTarget.PrimePairs.CylinderMatrix.last_zero
#print axioms FieldTarget.PrimePairs.CylinderMatrix.shell_matrix
#print axioms FieldTarget.PrimePairs.CylinderMatrix.radial_product
#print axioms FieldTarget.PrimePairs.CylinderMatrix.finite_gap
