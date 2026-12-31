import DivisorPair31

noncomputable section
namespace E31.PairedArea
open Finset S3Windows FieldTarget.CylinderThesis.Ellipse
open FieldTarget.CylinderThesis.Ellipse.Product

def I (n : ℕ) : ℝ := (Λ false n + 2 * Λ true n)/6
def T (n : ℕ) : ℝ := (Λ false n - Λ true n)/6

/-- The energy here is minus the determinant, read from the quaternion's
    mixed imaginary coordinate. The real coordinate has different units. -/
def negArea (θ : ℝ) (n : ℕ) : ℝ :=
  -(FieldTarget.Spire.Second.loop (triangle θ n) 2).snd.snd.imI / 2

theorem det_all (θ : ℝ) (n : ℕ) : det θ n = -(delta θ n)^2 := by
  by_cases h : n = 1
  · subst n
    simp [det,M,delta,Λ,Scott.EllipseLog.weighted]
  exact det_away θ h

theorem negArea_eq (θ : ℝ) (n : ℕ) : negArea θ n = (delta θ n)^2 := by
  rw [negArea,quaternion,det_all]
  ring

theorem delta_nonneg (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) (n : ℕ) : 0 ≤ delta θ n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [delta,Λ,Scott.EllipseLog.weighted]
  | one => simp [delta,Λ,Scott.EllipseLog.weighted]
  | prime_pow p j hp hj =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
    by_cases h : p = 23
    · subst p
      rw [at_23]
      exact mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
    obtain ⟨g,hg⟩ := regular hp h
    unfold delta Λ
    rw [EllipseInverse30.mass_log hp hg,EllipseInverse30.regular_log hp hg, ← mul_assoc θ,
      ← sub_mul]
    apply mul_nonneg _ hlog
    rcases joint_values (baseAt g (k+1)) with ⟨ha,hm⟩|⟨ha,hm⟩|⟨ha,hm⟩ <;>
      rw [ha,hm] <;> push_cast <;> linarith
  | coprime a b ha hb hc _ _ => rw [coprime_zero _ ha hb hc]

theorem tilt_read (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) (n : ℕ) :
    Real.sqrt (negArea θ n) = Λ false n - θ * Λ true n := by
  rw [negArea_eq,Real.sqrt_sq (delta_nonneg θ hl hu n)]
  rfl

theorem I_read (n : ℕ) : Real.sqrt (negArea (-2) n)/6 = I n := by
  rw [tilt_read (-2) (by norm_num) (by norm_num)]
  unfold I
  ring

theorem T_read (n : ℕ) : Real.sqrt (negArea 1 n)/6 = T n := by
  rw [tilt_read 1 (by norm_num) (by norm_num)]
  unfold T
  ring

theorem field_read {p : ℕ} (hp : p.Prime) (k : ℕ) :
    I (p^(k+1)) = (fieldCoefficient p (k+1):ℝ)*Real.log p / 6 := by
  unfold I Λ
  rw [EllipseInverse30.combined hp k]

theorem turn_read {p : ℕ} (hp : p.Prime) (k : ℕ) :
    T (p^(k+1)) = if coeff true p = -1 ∧ ¬3 ∣ k+1 then Real.log p / 2 else 0 := by
  rw [← T_read,negArea_eq, Real.sqrt_sq (delta_nonneg 1 (by norm_num) (by norm_num) _),
    power_delta hp k]
  split <;> ring

theorem disjoint_rows (n : ℕ) : I n = 0 ∨ T n = 0 := by
  rcases mul_eq_zero.mp (disjoint_area n) with h|h
  · left
    rw [← I_read,negArea,quaternion,h]
    simp
  right
  rw [← T_read,negArea,quaternion,h]
  simp

theorem linear_rows (θ : ℝ) (n : ℕ) :
    delta θ n = 2*(1-θ)*I n + 2*(2+θ)*T n := by
  unfold I T delta
  ring

/-- Arbitrary real tilt. Only the two scalar multipliers need absolute values. -/
theorem absolute_read (θ : ℝ) (n : ℕ) :
    Real.sqrt (negArea θ n) = 2*|1-θ| * I n + 2*|2+θ| * T n := by
  have hi : 0 ≤ I n := by rw [← I_read]; positivity
  have ht : 0 ≤ T n := by rw [← T_read]; positivity
  rw [negArea_eq,Real.sqrt_sq_eq_abs,linear_rows]
  rcases disjoint_rows n with h|h
  · rw [h, mul_zero, zero_add, mul_zero, zero_add, abs_mul, abs_mul,
      abs_of_nonneg ht,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [h, mul_zero, add_zero, mul_zero, add_zero, abs_mul, abs_mul,
    abs_of_nonneg hi,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem finite_read (θ : ℝ) (P : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ P, w n * (Real.sqrt (negArea θ n) : ℂ)) =
      (2*|1-θ|:ℝ) * (∑ n ∈ P, w n * (I n:ℂ)) +
      (2*|2+θ|:ℝ) * (∑ n ∈ P, w n * (T n:ℂ)) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [absolute_read,Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  push_cast
  ring

def mixture (θ : ℝ) := 2*(1-θ)^2/(3*(2+θ^2))

theorem mixture_range (θ : ℝ) : 0 ≤ mixture θ ∧ mixture θ ≤ 1 := by
  unfold mixture
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ)<3*(2+θ^2))]
  nlinarith [sq_nonneg (θ+2)]

theorem normalized_area (θ : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    negArea θ (p^(k+1)) / (6*(2+θ^2)*Real.log p) =
      (1-mixture θ)*T (p^(k+1)) + mixture θ*I (p^(k+1)) -
      (if p=23 then mixture θ/4*Real.log p else 0) := by
  have hlog : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hq : 2+θ^2 ≠ 0 := by positivity
  rw [negArea,quaternion,tilt_det θ hp k]
  unfold mixture I T
  split <;> field_simp <;> ring

#print axioms det_all
#print axioms negArea_eq
#print axioms delta_nonneg
#print axioms tilt_read
#print axioms I_read
#print axioms T_read
#print axioms field_read
#print axioms turn_read
#print axioms disjoint_rows
#print axioms linear_rows
#print axioms absolute_read
#print axioms finite_read
#print axioms mixture_range
#print axioms normalized_area

end E31.PairedArea

