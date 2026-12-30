import PairGapSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Perturbing a pair reading through its two supports

Test the two moment functionals against finite linear combinations
of coordinates. This works for sums on a discrete spectrum and for
the complex density on an error contour. No count of the support enters.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
namespace Test
open Filter MeasureTheory

abbrev Row := ℕ → ℂ
abbrev Site := ℂ → Prop

def point (z : ℂ) : Row := fun i => z^i

def moments (a : ℕ → ℝ) : Row := fun i => ladder a i 0

inductive FiniteRead : (Row → ℂ) → Prop
  | atIdx (i : ℕ) : FiniteRead (fun f => f i)
  | add {F G} : FiniteRead F → FiniteRead G → FiniteRead (fun f => F f + G f)
  | scale (c : ℂ) {F} : FiniteRead F → FiniteRead (fun f => c * F f)

theorem FiniteRead.sub {F G} (h : FiniteRead F) (g : FiniteRead G) :
    FiniteRead (fun f => F f - G f) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (g.scale (-1))

theorem FiniteRead.map_sub {F} (h : FiniteRead F) (u v : Row) :
    F (u-v) = F u - F v := by
  induction h with
  | atIdx => rfl
  | add _ _ ha hb => simp only [ha,hb]; ring
  | scale _ _ ha => simp only [ha]; ring

def Bound (u : Row) (S : Site) (M : ℝ) : Prop :=
  ∀ F, FiniteRead F → ∀ R : ℝ, 0 ≤ R →
    (∀ z, S z → ‖F (point z)‖ ≤ R) → ‖F u‖ ≤ M * R

variable {ι : Type*} {u v : Row} {S T : Site} {M E : ℝ}

theorem FiniteRead.sum {F} (h : FiniteRead F) {m z : ι → ℂ}
    (hs : ∀ i, HasSum (fun a => m a * z a ^ i) (u i)) :
    HasSum (fun a => m a * F (point (z a))) (F u) := by
  induction h with
  | atIdx i => exact hs i
  | add _ _ ha hb =>
    exact (ha.add hb).congr_fun (fun i => by ring)
  | scale c _ ha =>
    exact (ha.mul_left c).congr_fun (fun i => by ring)

theorem of_series {m z : ι → ℂ} (hm : Summable fun i => ‖m i‖)
    (hz : ∀ i, S (z i)) (hs : ∀ i, HasSum (fun a => m a * z a ^ i) (u i)) :
    Bound u S (∑' i, ‖m i‖) := by
  intro F hf R hr hb
  have h := hf.sum hs
  rw [← h.tsum_eq]
  refine le_trans (norm_tsum_le_tsum_norm h.summable.norm) ?_
  rw [← tsum_mul_right]
  exact h.summable.norm.tsum_le_tsum (fun i => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (hz i)) (norm_nonneg _)) (hm.mul_right R)

theorem spectral {a : ℕ → ℝ} {m z : ι → ℂ} {b : ℝ}
    (d : ArrayData m z b) (hs : Realizes a m z) :
    Bound (moments a) (fun x => ‖x‖ ≤ 1/8 ∧ x.im ^ 2 ≤ b ^ 2) (∑' i, ‖m i‖) :=
  of_series d.summable (fun i => ⟨d.disk i,d.bound i⟩) hs

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem FiniteRead.integral {F} (h : FiniteRead F) {g z : α → ℂ}
    (hf : ∀ j : ℕ, Integrable (fun t => g t * z t ^ j) μ)
    (hm : ∀ j : ℕ, (∫ t, g t * z t ^ j ∂μ) = u j) :
    Integrable (fun t => g t * F (point (z t))) μ ∧
      (∫ t, g t * F (point (z t)) ∂μ) = F u := by
  induction h with
  | atIdx i => exact ⟨hf i,hm i⟩
  | @add F G _ _ ha hb =>
    simp only [mul_add, integral_add ha.1 hb.1, ha.2, hb.2, and_true]
    exact ha.1.add hb.1
  | @scale c F _ ha =>
    simp only [mul_left_comm (g _) c,integral_const_mul,ha.2,and_true]
    exact ha.1.const_mul c

theorem of_integral {g z : α → ℂ}
    (hf : ∀ j : ℕ, Integrable (fun t => g t * z t ^ j) μ)
    (hm : ∀ j : ℕ, (∫ t, g t * z t ^ j ∂μ) = u j)
    (hz : ∀ᵐ t ∂μ, S (z t)) :
    Bound u S (∫ t, ‖g t‖ ∂μ) := by
  have ig : Integrable g μ := by simpa using hf 0
  intro F h R hr hb
  rw [← (h.integral hf hm).2, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (ig.norm.mul_const R)
  filter_upwards [hz] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ ht) (norm_nonneg _)

/-- The polarized version of the existing nilpotent recurrence. -/
def cross (u v : Row) : ℕ → ℕ → ℕ → ℂ
  | 0, i, j => u i * v j
  | n+1, i, j => cross u v n i j - cross u v n (i+2) j +
      2*cross u v n (i+1) (j+1) - cross u v n i (j+2)

theorem cross_left (v : Row) (n i j : ℕ) :
    FiniteRead (fun f => cross f v n i j) := by
  induction n generalizing i j with
  | zero =>
    simpa only [cross,mul_comm (v j)] using (FiniteRead.atIdx i).scale (v j)
  | succ n ih =>
    exact (((ih i j).sub (ih (i+2) j)).add ((ih (i+1) (j+1)).scale 2)).sub (ih i (j+2))

theorem cross_right (u : Row) (n i j : ℕ) :
    FiniteRead (fun f => cross u f n i j) := by
  induction n generalizing i j with
  | zero => exact (FiniteRead.atIdx j).scale (u i)
  | succ n ih =>
    exact (((ih i j).sub (ih (i+2) j)).add ((ih (i+1) (j+1)).scale 2)).sub (ih i (j+2))

theorem cross_point (z w : ℂ) (n i j : ℕ) :
    cross (point z) (point w) n i j = kernel z w ^ n * z ^ i * w ^ j := by
  induction n generalizing i j with
  | zero => simp [cross,point]
  | succ n ih =>
    rw [cross, ih, ih, ih, ih,pow_succ]
    simp only [pow_add,pow_one,kernel]
    ring

theorem recover (a : ℕ → ℝ) (n i j : ℕ) :
    cross (moments a) (moments a) n i j = (pair a n i j : ℂ) := by
  induction n generalizing i j with
  | zero => simp [pair,cross,moments]
  | succ n ih =>
    rw [cross,pair,ih,ih,ih,ih]
    push_cast
    rfl

theorem bound_cross (hu : Bound u S M) (hv : Bound v T E)
    (he : 0 ≤ E) {B : ℝ} (hb : 0 ≤ B)
    (k : ∀ z, S z → ∀ w, T w → ‖kernel z w‖ ≤ B) (n : ℕ) :
    ‖cross u v n 0 0‖ ≤ M * (E * B ^ n) := by
  refine hu _ (cross_left v n 0 0) _ (by positivity) fun z hz => ?_
  refine hv _ (cross_right (point z) n 0 0) _ (by positivity) fun w hw => ?_
  simpa only [cross_point,pow_zero,mul_one,norm_pow] using
    (show ‖kernel z w‖ ^ n ≤ B ^ n from pow_le_pow_left₀ (norm_nonneg _) (k z hz w hw) n)

/-- The same input and perturbation can have different supports. -/
theorem change_three (x : Row) (w : Row) (n : ℕ) :
    cross w w n 0 0 - cross x x n 0 0 =
    cross x (w-x) n 0 0 + cross (w-x) x n 0 0 + cross (w-x) (w-x) n 0 0 := by
  have L (b : Row) : cross (w-x) b n 0 0 =
      cross w b n 0 0 - cross x b n 0 0 := (cross_left b n 0 0).map_sub w x
  have R (b : Row) : cross b (w-x) n 0 0 =
      cross b w n 0 0 - cross b x n 0 0 := (cross_right b n 0 0).map_sub w x
  rw [L,L,R,R]
  ring

theorem perturb {a c : ℕ → ℝ} {K B : ℝ} (hm : 0 ≤ M) (he : 0 ≤ E)
    (hk : 0 ≤ K) (hb : 0 ≤ B)
    (ha : Bound (moments a) S M) (hc : Bound (moments c - moments a) T E)
    (mixed : ∀ z, S z → ∀ w, T w → ‖kernel z w‖ ≤ K)
    (both : ∀ z, T z → ∀ w, T w → ‖kernel z w‖ ≤ B) (n : ℕ) :
    |pair c n 0 0 - pair a n 0 0| ≤ 2*M*E*K^n + E^2*B^n := by
  have flip (z : ℂ) (hz : T z) (w : ℂ) (hw : S w) : ‖kernel z w‖ ≤ K := by
    rw [show kernel z w = kernel w z by unfold kernel; ring]
    exact mixed w hw z hz
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← recover,
    ← recover,change_three]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (bound_cross ha hc he hk mixed n)
    (bound_cross hc ha hm hk flip n)) (bound_cross hc hc he hb both n)) ?_
  exact le_of_eq (by ring)

end Test
end FieldTarget.CylinderThesis.PairGap
end

open FieldTarget.CylinderThesis.PairGap.Test
#print axioms of_series
#print axioms of_integral
#print axioms spectral
#print axioms recover
#print axioms perturb
