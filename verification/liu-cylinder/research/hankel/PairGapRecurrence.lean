import PairGapLimit
import PairGapBudget

/-! The finite arithmetic recurrence and the propagation of coefficient error. -/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open Filter Topology

/-- The even rows implement the affine change (1 - 9X/4)/64. -/
def ladder (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, l => a l
  | 1, _ => 0
  | j+2, l => (ladder a j l - 9/4*ladder a j (l+1))/64

def pair (a : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => ladder a i 0 * ladder a j 0
  | n+1, i, j => pair a n i j - pair a n (i+2) j +
      2*pair a n (i+1) (j+1) - pair a n i (j+2)

def spread : ℝ := Real.sqrt (13/256)
lemma spread_pos : 0 < spread := by unfold spread; positivity
lemma spread_sq : spread^2 = 13/256 := Real.sq_sqrt (by norm_num)

theorem ladder_sub (a c : ℕ → ℝ) (j l : ℕ) :
    ladder a j l - ladder c j l = ladder (fun i => a i - c i) j l := by
  induction j using Nat.twoStepInduction generalizing l with
  | zero => rfl
  | one => simp [ladder]
  | more j h _ =>
    rw [ladder,ladder,ladder,← h l,← h (l+1)]
    ring

theorem ladder_bound {a : ℕ → ℝ} {M : ℝ} (h : ∀ l, |a l| ≤ M) (j l : ℕ) :
    |ladder a j l| ≤ M*spread^j := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have hs := spread_pos
  induction j using Nat.twoStepInduction generalizing l with
  | zero => simpa [ladder] using h l
  | one => simp only [ladder,abs_zero]; positivity
  | more j h _ =>
    rw [ladder,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 64),pow_add,spread_sq]
    have h0 := abs_le.mp (h l)
    have h1 := abs_le.mp (h (l+1))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 64),abs_le]
    constructor <;> linarith

theorem pair_difference {a c : ℕ → ℝ} {M E : ℝ}
    (hm : ∀ l, |c l| ≤ M) (he : ∀ l, |a l - c l| ≤ E)
    (n i j : ℕ) :
    |pair a n i j - pair c n i j| ≤ (2*M+E)*E*amplify^n*spread^(i+j) := by
  have hm0 := (abs_nonneg _).trans (hm 0)
  have he0 := (abs_nonneg _).trans (he 0)
  have hs := spread_pos
  induction n generalizing i j with
  | zero =>
    have ha (l : ℕ) : |a l| ≤ M+E := by
      have ht := abs_add_le (c l) (a l-c l)
      rw [add_sub_cancel] at ht
      exact ht.trans (add_le_add (hm l) (he l))
    have hd (k : ℕ) : |ladder a k 0 - ladder c k 0| ≤ E*spread^k := by
      rw [ladder_sub]
      exact ladder_bound he k _
    rw [pair,pair,pow_zero,mul_one,pow_add]
    rw [show ladder a i 0 * ladder a j 0 - ladder c i 0 * ladder c j 0 =
        (ladder a i 0 - ladder c i 0)*ladder a j 0 +
          ladder c i 0*(ladder a j 0 - ladder c j 0) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (hd i) (ladder_bound ha j 0) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (ladder_bound hm i 0) (hd j) (abs_nonneg _) (by positivity)
    linarith only [h₁,h₂]
  | succ n h =>
    have hp := abs_le.mp (h i j)
    have h₁ := abs_le.mp (h (i+2) j)
    have h₂ := abs_le.mp (h (i+1) (j+1))
    have h₃ := abs_le.mp (h i (j+2))
    rw [show i+2+j = i+j+2 by omega,pow_add,spread_sq] at h₁
    rw [show i+1+(j+1) = i+j+2 by omega,pow_add,spread_sq] at h₂
    rw [← Nat.add_assoc,pow_add,spread_sq] at h₃
    rw [pair,pair,abs_le,pow_succ]
    unfold amplify at *
    constructor <;> linarith only [hp,h₁,h₂,h₃]

theorem error_limit {a : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {M E : ℝ}
    (hm : ∀ l, |c l| ≤ M) (he : ∀ n l, |a n l - c l| ≤ E*(3/4)^n) :
    Tendsto (fun n => (pair (a n) n 0 0 - pair c n 0 0)/scale^n) atTop (𝓝 0) := by
  have he0 : 0 ≤ E := by simpa using (abs_nonneg _).trans (he 0 0)
  have ha : 0 < amplify := by norm_num [amplify]
  have hs : 0 < scale := by norm_num [scale]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 77/80)
    (by norm_num)).const_mul ((2*M+E)*E)
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  apply Eventually.of_forall
  intro n
  have h := pair_difference hm (he n) n 0 0
  simp only [Nat.add_zero,pow_zero,mul_one] at h
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hs _)]
  have hE : E*(3/4)^n ≤ E := mul_le_of_le_one_right he0
    (pow_le_one₀ (by norm_num) (by norm_num))
  refine (div_le_div_of_nonneg_right h (pow_pos hs n).le).trans ?_
  calc
    _ ≤ (2*M+E)*(E*(3/4)^n)*amplify^n/scale^n := by gcongr
    _ = _ := by
      rw [show (77/80:ℝ) = 3/4*amplify/scale by norm_num [amplify,scale],
        div_pow (3/4*amplify) scale, mul_pow]
      ring

end FieldTarget.CylinderThesis.PairGap
