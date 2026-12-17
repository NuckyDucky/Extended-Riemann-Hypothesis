import LiuPaintBlock

/-! The three cyclic probes and the fixed pairing from the quaternion marks.
Rows can be real weights in any one coset. The offset in a probe is free. -/
noncomputable section
namespace FieldTarget.PaintBlock
open PrimeHorn.InnerPaint.Opening
open scoped ComplexConjugate

abbrev Row := Fin 3 → ℝ

def act (A : M) (x : Row) (i : Fin 3) : ℝ := ∑ j, (A i j : ℝ) * x j
def pair (A : M) (x y : Row) : ℝ := ∑ i, x i * act A y i

/-- Liu's translated standard-character sum, with weights already binned
by the six group elements. No class-invariance assumption on the bins. -/
def translated (x : Bool → Row) (a : Bool) (i : Fin 3) : ℝ :=
  ∑ b : Bool, ∑ j : Fin 3, (s3StandardTrace (slot b j * (slot a i)⁻¹) : ℝ) * x b j

theorem translated_eq (x : Bool → Row) (a : Bool) (i : Fin 3) :
    translated x a i = -act T (x a) i := by
  simp only [translated,kernel_trace,act,Int.cast_neg,ite_mul,Int.cast_ite,
    Int.cast_zero,neg_mul,← Finset.sum_neg_distrib]
  cases a <;> simp

theorem cross (x y : Row) :
    ∑ i, act D x i * act D y i = -pair T x y := by
  norm_num [pair,act,T,D,Fin.sum_univ_three]
  ring

theorem translated_cross (x y : Bool → Row) (a : Bool) :
    ∑ i, translated x a i * translated y a i =
      3 * ∑ i, act D (x a) i * act D (y a) i := by
  simp only [translated_eq,cross]
  norm_num [pair,act,T,Fin.sum_univ_three]
  ring

def probe (d : ℝ) (z : ℂ) : Row :=
  let q := shifted d (phases z.re z.im)
  ![q.1,q.2.1,q.2.2]

theorem radial (d e : ℝ) (z w : ℂ) :
    pair T (probe d z) (probe e w) = -18 * (conj z * w).re := by
  norm_num [pair,act,T,probe,shifted,phases,Fin.sum_univ_three,Complex.mul_re]
  linear_combination -6*z.im*w.im * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

theorem angular (d e : ℝ) (z w : ℂ) :
    pair D (probe d z) (probe e w) = -6 * Real.sqrt 3 * (conj z * w).im := by
  norm_num [pair,act,D,probe,shifted,phases,Fin.sum_univ_three,Complex.mul_im]
  ring

/-- A fixed common orientation reads the full complex cross product. -/
def read (x y : Row) : ℂ :=
  ⟨-pair T x y / 18, -Real.sqrt 3 * pair D x y / 18⟩

theorem read_eq (d e : ℝ) (z w : ℂ) :
    read (probe d z) (probe e w) = conj z * w := by
  apply Complex.ext
  · simp only [read, radial]
    ring
  · simp only [read, angular]
    linear_combination (conj z * w).im/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

theorem diagonal (d : ℝ) (z : ℂ) :
    -pair T (probe d z) (probe d z) = 18 * ‖z‖^2 ∧
    pair D (probe d z) (probe d z) = 0 := by
  rw [radial, angular, Complex.sq_norm]
  simp [Complex.normSq_apply,Complex.mul_re, Complex.mul_im]
  ring

theorem recover (d e : ℝ) (z w : ℂ) (hz : z ≠ 0) :
    read (probe d z) (probe e w) / read (probe d z) (probe d z) = w / z := by
  rw [read_eq,read_eq,mul_div_mul_left _ _ (by simpa using hz : conj z ≠ 0)]

/-- The old ordered turn matrix implements multiplication by i on
the three probes, up to the scale √3. -/
theorem quarter (d : ℝ) (z : ℂ) (i : Fin 3) :
    act D (probe d z) i = Real.sqrt 3 * probe 0 (Complex.I * z) i := by
  fin_cases i <;> norm_num [act,D,probe,shifted,phases,Fin.sum_univ_three,
    Complex.mul_re,Complex.mul_im] <;> ring_nf <;>
    rw [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

/-- The quadratic part of the two-phase identity on p. 29. -/
theorem two_phases (d e : ℝ) (z w : ℂ) :
    -pair T (probe d z) (probe e w) / 9 =
    twoPhase 0 0 z.re z.im w.re w.im := by
  rw [radial]
  simp only [twoPhase,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def paintedSum {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (Z : ι → ℂ) : Row :=
  fun j => ∑ i ∈ S, a i * probe (b i) (Z i) j

theorem sum_pair {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (Z : ι → ℂ)
    (A : M) (v : Row) :
    pair A v (paintedSum S a b Z) = ∑ i ∈ S, a i * pair A v (probe (b i) (Z i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [paintedSum,pair,act]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    simp only [pair, act, paintedSum, Finset.sum_insert hi, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    ring_nf
    simp [mul_comm,mul_assoc]
    exact add_comm _ _

/-- Any finite weighted probe sum is decoded before or after summation.
The offset can change between inputs. -/
theorem sum_read {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (Z : ι → ℂ) (d : ℝ) :
    read (probe d 1) (paintedSum S a b Z) = ∑ i ∈ S, (a i:ℂ) * Z i := by
  apply Complex.ext
  · simp only [read,sum_pair,radial,map_one,one_mul,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← Finset.sum_neg_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · simp only [read,sum_pair,angular,map_one,one_mul,Complex.im_sum,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination a i * (Z i).im/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

/-- Specialize to the p. 225 form with any finite weights, selected
unramified Frobenius representatives, and phases (e.g. p^(-iγ)).
The caller supplies these data. The real part is the signed test. -/
theorem weighted23 (P : Finset ℕ) (a b : ℕ → ℝ) (phase : ℕ → ℂ)
    (g : ℕ → (Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)) :
    let Z := fun p => (discriminant23StandardTrace (g p) : ℂ) * phase p
    read (probe 1 1) (paintedSum P a b Z) = ∑ p ∈ P, (a p:ℂ) * Z p :=
  sum_read P a b _ 1

end FieldTarget.PaintBlock
end
#print axioms FieldTarget.PaintBlock.translated_cross
#print axioms FieldTarget.PaintBlock.read_eq
#print axioms FieldTarget.PaintBlock.diagonal
#print axioms FieldTarget.PaintBlock.recover
#print axioms FieldTarget.PaintBlock.quarter
#print axioms FieldTarget.PaintBlock.weighted23
