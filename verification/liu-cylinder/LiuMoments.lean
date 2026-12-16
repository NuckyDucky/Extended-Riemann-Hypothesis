import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module
import Mathlib.NumberTheory.Real.Irrational

/-! Gaussian moments. The input is the sampled zero sum including multiplicities.
No finite truncation or assertion about the location of actual zeros is used. -/
noncomputable section
namespace FieldTarget.LiuMoments
open Matrix Filter
open scoped MatrixOrder

def H (z : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => z (i.val + j.val + 2)

def diff (z : ℕ → ℝ) (k : ℕ) := z k - z (k + 1)

variable {ι : Type*} {z : ℕ → ℝ} {q m : ι → ℝ}

/-- Each atom is an outer product. Entrywise convergence suffices in any size. -/
theorem gram (hm : ∀ r, 0 ≤ m r)
    (hs : ∀ k : ℕ, 2 ≤ k → HasSum (fun r => m r * q r ^ k) (z k)) (n : ℕ) :
    (H z n).PosSemidef := by
  let a (r : ι) (i : Fin n) := q r ^ (i.val + 1)
  let M (r : ι) := m r • vecMulVec (a r) (star (a r))
  have hM (r : ι) : 0 ≤ M r :=
    ((posSemidef_vecMulVec_self_star (a r)).smul (hm r)).nonneg
  have h : HasSum M (H z n) := by
    change HasSum (fun r i j => M r i j) (fun i j => H z n i j)
    refine Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => ?_
    have he : (fun r => M r i j) =
        (fun r => m r * q r ^ (i.val + j.val + 2)) := by
      funext r
      simp only [M,Matrix.smul_apply,vecMulVec_apply,star_trivial,
        smul_eq_mul,a,← pow_add]
      rw [show i.val + 1 + (j.val + 1) = i.val + j.val + 2 by omega]
    rw [he]
    exact hs _ (by omega)
  apply nonneg_iff_posSemidef.mp
  exact ge_of_tendsto' h fun t => Finset.sum_nonneg fun r _ => hM r

/-- A nonnegative zero measure with q ≤ 1 passes both Hankel tests. -/
theorem both (hm : ∀ r, 0 ≤ m r) (hq : ∀ r, q r ≤ 1)
    (hs : ∀ k : ℕ, 2 ≤ k → HasSum (fun r => m r * q r ^ k) (z k)) (n : ℕ) :
    (H z n).PosSemidef ∧ (H (diff z) n).PosSemidef := by
  refine ⟨gram hm hs n, gram (q := q) (m := fun r => m r * (1 - q r))
    (fun r => mul_nonneg (hm r) (sub_nonneg.mpr (hq r))) ?_ n⟩
  intro k hk
  have he : (fun r => m r * (1 - q r) * q r ^ k) =
      (fun r => m r * q r ^ k - m r * q r ^ (k + 1)) := by
    funext r
    rw [pow_succ]
    ring
  rw [he]
  exact (hs k hk).sub (hs (k+1) (by omega))

/-- The exponent for a critical-line ordinate is −hγ², including γ = 0. -/
theorem gaussian (γ : ι → ℝ) (hm : ∀ r, 0 ≤ m r) {h : ℝ} (hh : 0 ≤ h)
    (hs : ∀ k : ℕ, 2 ≤ k → HasSum
      (fun r => m r * Real.exp (-(k:ℝ) * h * (γ r)^2)) (z k)) (n : ℕ) :
    (H z n).PosSemidef ∧ (H (diff z) n).PosSemidef := by
  apply both (q := fun r => Real.exp (-h * (γ r)^2)) hm
  · intro r
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (sq_nonneg _))
  intro k hk
  have he : (fun r => m r * Real.exp (-h * (γ r)^2) ^ k) =
      (fun r => m r * Real.exp (-(k:ℝ) * h * (γ r)^2)) := by
    funext r
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [he]
  exact hs k hk

/-- The sum controls the signed difference exactly when both parts are positive. -/
theorem paired {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) :
    (-(A+C) ≤ A-C ∧ A-C ≤ A+C) ↔ A.PosSemidef ∧ C.PosSemidef := by
  rw [Matrix.le_iff,Matrix.le_iff,show A-C - -(A+C) = (2:ℝ) • A by module,
    show A+C - (A-C) = (2:ℝ) • C by module]
  have scale (X : Matrix (Fin n) (Fin n) ℝ) :
      ((2:ℝ) • X).PosSemidef ↔ X.PosSemidef := by
    refine ⟨fun hp => ?_, fun hp => hp.smul (by norm_num)⟩
    have ht := hp.smul (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at ht
    exact ht
  rw [scale,scale]

/-- Real sampled exponentials on these two grids force a real exponent. -/
theorem two_grids (z : ℂ)
    (h : (Complex.exp ((↑(1/32 : ℝ) : ℂ) * z)).im = 0)
    (h' : (Complex.exp ((↑(Real.sqrt 2/32 : ℝ) : ℂ) * z)).im = 0) :
    z.im = 0 := by
  have angle (b : ℝ) (hb : (Complex.exp ((b : ℂ) * z)).im = 0) :
      ∃ a : ℤ, (a:ℝ) * Real.pi = b * z.im := by
    rw [Complex.exp_im] at hb
    have ht := (mul_eq_zero.mp hb).resolve_left (Real.exp_pos _).ne'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,add_zero] at ht
    exact Real.sin_eq_zero_iff.mp ht
  obtain ⟨a,ha⟩ := angle _ h
  obtain ⟨b,hb⟩ := angle _ h'
  by_cases hz : (a:ℝ) = 0
  · rw [hz,zero_mul] at ha
    linarith
  exfalso
  apply irrational_sqrt_two.ne_rational b a
  apply (eq_div_iff hz).mpr
  apply mul_right_cancel₀ Real.pi_pos.ne'
  rw [mul_assoc,ha,hb]
  ring

/-- Applied after individual atoms have been isolated. One upper bound suffices. -/
theorem on_line (ρ : ℂ)
    (h : (Complex.exp ((↑(1/32 : ℝ) : ℂ) * (ρ-1/2)^2)).im = 0)
    (h' : (Complex.exp ((↑(Real.sqrt 2/32 : ℝ) : ℂ) * (ρ-1/2)^2)).im = 0)
    (hle : (Complex.exp ((↑(1/32 : ℝ) : ℂ) * (ρ-1/2)^2)).re ≤ 1) :
    ρ.re = 1/2 := by
  have he := two_grids _ h h'
  rw [Complex.exp_re] at hle
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    he,zero_mul,mul_zero,sub_zero,add_zero,Real.cos_zero,mul_one,Real.exp_le_one_iff] at hle
  norm_num [pow_two,Complex.mul_im,Complex.mul_re] at he hle
  by_cases hz : ρ.im = 0
  · rw [hz] at hle
    nlinarith [sq_nonneg (ρ.re - 1/2)]
  have hs : (ρ.re - 1/2) * ρ.im = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hz)

end FieldTarget.LiuMoments
#print axioms FieldTarget.LiuMoments.gaussian
#print axioms FieldTarget.LiuMoments.paired
#print axioms FieldTarget.LiuMoments.on_line
