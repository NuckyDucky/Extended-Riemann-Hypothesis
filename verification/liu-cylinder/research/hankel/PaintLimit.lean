import PaintPath

/-!
Evaluate the ordered product at a real parameter. Factoring t² from the
closed return gives a continuous extension of the difference quotient.
-/
noncomputable section
namespace FieldTarget.Spire.Second
open Filter Topology PrimeHorn.Planimeter

def factor (t : ℝ) (q : H) : H := 1 + t • q

def realPath (z : Path) (t : ℝ) : ℕ → H
  | 0 => 1
  | n + 1 => realPath z t n * factor t (jump (z n) (z (n+1)))

def realLoop (z : Path) (n : ℕ) (t : ℝ) : H :=
  realPath z t n * factor t (jump (z n) (z 0))

def up (t : ℝ) (u v q : H) := v + u*q + t • (v*q)

def tail (z : Path) (t : ℝ) : ℕ → H
  | 0 => 0
  | n + 1 => up t (jump (z 0) (z n)) (tail z t n) (jump (z n) (z (n+1)))

def finish (z : Path) (n : ℕ) (t : ℝ) : H :=
  up t (jump (z 0) (z n)) (tail z t n) (jump (z n) (z 0))

theorem multiply (t : ℝ) (u v q : H) :
    (1 + t • u + t^2 • v) * factor t q =
      1 + t • (u+q) + t^2 • up t u v q := by
  simp only [factor,up,add_mul,mul_add,mul_one,one_mul,smul_add,smul_mul_assoc,
    mul_smul_comm,smul_smul,pow_two,mul_assoc]
  abel

theorem expand (z : Path) (t : ℝ) (n : ℕ) :
    realPath z t n = 1 + t • jump (z 0) (z n) + t^2 • tail z t n := by
  induction n with
  | zero => simp [realPath,tail,jump_same]
  | succ n ih => rw [realPath,ih,multiply,jump_add,tail]

theorem departure (z : Path) (n : ℕ) (t : ℝ) :
    realLoop z n t - 1 = t^2 • finish z n t := by
  rw [realLoop,expand,multiply,jump_add,jump_same,smul_zero,add_zero,add_sub_cancel_left]
  rfl

theorem at_zero (z : Path) (n : ℕ) : finish z n 0 = coeff z n := by
  have h (k : ℕ) : tail z 0 k = openCoeff z k := by
    induction k with
    | zero => rw [tail,coeff_zero]
    | succ k ih => rw [tail,up,ih,zero_smul,add_zero,coeff_succ]
  rw [finish,h,up,zero_smul,add_zero,close_coeff]

theorem smooth_tail (z : Path) (n : ℕ) : Continuous (finish z n) := by
  have h (k : ℕ) : Continuous (fun t => tail z t k) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      simp only [tail,up]
      exact (ih.add continuous_const).add (continuous_id.smul (ih.mul continuous_const))
  unfold finish up
  exact ((h n).add continuous_const).add (continuous_id.smul ((h n).mul continuous_const))

theorem second_limit (z : Path) (n : ℕ) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (realLoop z n t - 1)) (𝓝[≠] 0) (𝓝 (coeff z n)) := by
  rw [← at_zero z n]
  apply ((smooth_tail z n).continuousAt.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ht
  rw [departure,inv_smul_smul₀ (pow_ne_zero 2 h)]

theorem signed_ratio (z : Path) (n : ℕ) (he : 0 < energy z n) :
    Tendsto (fun t : ℝ => (realLoop z n t - 1).imI / (realLoop z n t - 1).re)
      (𝓝[≠] 0) (𝓝 (4 * closedArea z n / energy z n)) := by
  have h := second_limit z n
  have hp : (coeff z n).re ≠ 0 := (half_pos he).ne'
  have g := (Quaternion.continuous_imI.continuousAt.tendsto.comp h).div
    (Quaternion.continuous_re.continuousAt.tendsto.comp h) hp
  rw [show 4 * closedArea z n / energy z n = (coeff z n).imI / (coeff z n).re by
    simp only [coeff];ring]
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  change ((t^2)⁻¹ • (realLoop z n t - 1)).imI / ((t^2)⁻¹ • (realLoop z n t - 1)).re = _
  rw [Quaternion.imI_smul,Quaternion.re_smul,smul_eq_mul,smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 hn))

#print axioms departure
#print axioms second_limit
#print axioms signed_ratio
end FieldTarget.Spire.Second
