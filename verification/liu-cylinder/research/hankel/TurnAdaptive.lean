import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
Take either sign before multiplying by the positive weight. Index zero here
is the first comparison. The decay budget is small enough that every order
must give a large reading at the same argument somewhere in the average.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Adaptive
open MeasureTheory

def SmallSteps (a : ℕ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ j t, |a (j+1) t - a j t| ≤ (7/32:ℝ)*(1/8)^j * |a j (t+L)|

theorem weighted_steps (u : ℕ → ℝ → ℝ) (w : ℝ → ℝ) (L : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hr : ∀ t, w t ≤ 4 * w (t+L))
    (hu : ∀ j t, u (j+1) t = u j t - Real.sqrt 8 / 8^(j+2) * u j (t+L)) :
    SmallSteps (fun j t => w t * u j t) L := by
  intro j t
  have hs : Real.sqrt 8 ≤ 7/2 := by
    exact (Real.sqrt_le_iff.mpr (by norm_num))
  have hscale : Real.sqrt 8 / 8^(j+2) = Real.sqrt 8 / 64 * (1/8)^j := by
    rw [pow_add,div_pow,one_pow]
    field_simp
    ring
  dsimp only
  rw [hu,←mul_sub,sub_sub_cancel_left,abs_mul,abs_neg,abs_mul,abs_mul (w (t+L)),
    abs_of_nonneg (hw t),abs_of_nonneg (hw (t+L)),abs_of_nonneg (by positivity :
      0 ≤ Real.sqrt 8 / 8^(j+2)),hscale]
  calc
    _ ≤ 4*w (t+L) * (7/2 / 64 * (1/8)^j * |u j (t+L)|) := by
      have := hw (t+L)
      gcongr
      exact hr t
    _ = _ := by ring

theorem excursion {a : ℕ → ℝ → ℝ} {L : ℝ} (h : SmallSteps a L)
    (t b : ℝ) (hb : ∀ j, |a j (t+L)| ≤ b) (k : ℕ) :
    |a k t - a 0 t| ≤ b/4 := by
  have hp := (abs_nonneg _).trans (hb 0)
  have aux (j : ℕ) : |a j t - a 0 t| ≤ (1-(1/8:ℝ)^j)*b/4 := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ |a (j+1) t - a j t| + |a j t - a 0 t| := abs_sub_le _ _ _
        _ ≤ 7/32*(1/8)^j * |a j (t+L)| + (1-(1/8:ℝ)^j)*b/4 :=
          add_le_add (h j t) ih
        _ ≤ 7/32*(1/8)^j * b + (1-(1/8:ℝ)^j)*b/4 := by gcongr;exact hb j
        _ = _ := by rw [pow_succ];ring
  linarith [aux k,show 0 ≤ (1/8:ℝ)^k * b by positivity]

/-- Even the pointwise infimum over all depths retains a fraction of the
first absolute integral, up to the signed mean. Apply also to the negated data. -/
theorem simultaneous {a : ℕ → ℝ → ℝ} {L : ℝ} (h : SmallSteps a L)
    {B P : ℝ → ℝ} (hb : ∀ t, IsLUB (Set.range fun j => |a j t|) (B t))
    (hp : ∀ t, IsGLB (Set.range fun j => max (a j t) 0) (P t))
    (ia : Integrable (a 0)) (ib : Integrable B) (ip : Integrable P) :
    (∫ t, |a 0 t|) + 3 * (∫ t, a 0 t) ≤ 6 * (∫ t, P t) := by
  have hn (t : ℝ) (k : ℕ) : |a k t| ≤ B t := (hb t).1 ⟨k,rfl⟩
  have hd (t : ℝ) (k : ℕ) := excursion h t (B (t+L)) (hn (t+L)) k
  have h1 (t : ℝ) : B t ≤ |a 0 t| + B (t+L)/4 := by
    apply (hb t).2
    rintro _ ⟨j,rfl⟩
    linarith [hd t j,abs_sub_abs_le_abs_sub (a j t) (a 0 t)]
  have h2 (t : ℝ) : |a 0 t| + a 0 t ≤ 2 * P t + B (t+L)/2 := by
    have hl : (|a 0 t| + a 0 t)/2 - B (t+L)/4 ≤ P t := by
      apply (hp t).2
      rintro _ ⟨j,rfl⟩
      have h₀ := (abs_nonneg _).trans (hn (t+L) 0)
      rcases le_total 0 (a 0 t) with ht|ht
      · rw [abs_of_nonneg ht]
        linarith [(abs_le.mp (hd t j)).1,le_max_left (a j t) 0]
      · rw [abs_of_nonpos ht]
        linarith [le_max_right (a j t) 0]
    linarith
  have it : Integrable (fun t => B (t+L)) :=
    (measurePreserving_add_right volume L).integrable_comp_of_integrable ib
  have i1 := integral_mono ib (ia.abs.add (it.div_const 4)) h1
  have i2 := integral_mono (ia.abs.add ia) ((ip.const_mul 2).add (it.div_const 2)) h2
  simp only [Pi.add_apply] at i1 i2
  rw [integral_add ia.abs (it.div_const 4),integral_div,integral_add_right_eq_self] at i1
  rw [integral_add ia.abs ia,integral_add (ip.const_mul 2) (it.div_const 2),
    integral_const_mul,integral_div,integral_add_right_eq_self] at i2
  linarith

#print axioms weighted_steps
#print axioms excursion
#print axioms simultaneous
end FieldTarget.CylinderThesis.Adaptive
