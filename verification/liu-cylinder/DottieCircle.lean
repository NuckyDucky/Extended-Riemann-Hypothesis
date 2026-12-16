import SuperZeta.Dottie
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
The ordered reciprocal exponential with a common left lift. The real cap
stays in the complex slice. An explicit transverse circle of fixed pairs
exists at the same parameter as the planar Dottie fold.
-/
noncomputable section
namespace FieldTarget.Spire
open Real Set SuperZeta.Dottie
open scoped Quaternion

abbrev H := Quaternion ℝ

def rise (r : ℝ) := (r / sin r) * cos r
def level (r : ℝ) := r / sin r * Real.exp (-rise r)

theorem before_quarter {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) :
    d < π/4 := by
  have h : cos (π/4) < π/4 := by
    rw [Real.cos_pi_div_four]
    have hs : Real.sqrt 2 < 3/2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [Real.pi_gt_three]
  by_contra! hge
  rcases eq_or_lt_of_le hge with hq|hq
  · rw [← hq] at he
    linarith
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) hd.2.le hq
    linarith

theorem fold_above {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) :
    level (π/4) < height d := by
  have hq := before_quarter hd he
  have hc (x : ℝ) (hx : x ∈ Icc d (π/4)) : 0 < cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,hd.1,pi_pos],by linarith [hx.2,pi_pos]⟩
  have ha : StrictAntiOn height (Icc d (π/4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun x hx => (height_hasDerivAt (hc x hx).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hpos := hc x ⟨hx.1.le,hx.2.le⟩
      have hl := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hd.1.le
        (show x ≤ π/2 by linarith [hx.2,pi_pos]) hx.1
      rw [(height_hasDerivAt hpos.ne').deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith [hx.1,hd.1])) (by positivity)
  have eq : level (π/4) = height (π/4) := by
    simp only [level,rise,height,amplitude,eccentricity,Real.cos_pi_div_four,Real.sin_pi_div_four]
  rw [eq]
  exact ha ⟨le_rfl,hq.le⟩ ⟨hq.le,le_rfl⟩ hq

theorem angle_exists {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) :
    ∃ r ∈ Ioo (π/4) (π/2), level r = height d := by
  have h₁ := fold_above hd he
  have h₂ : height d < level (π/2) := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
    have hb := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
    rw [(dottie_fixed_multiplier hd he).2.2]
    simp only [level,rise,Real.sin_pi_div_two,Real.cos_pi_div_two,div_one,mul_zero,
        neg_zero, Real.exp_zero,mul_one]
    linarith [Real.pi_gt_three]
  have hc : ContinuousOn level (Icc (π/4) (π/2)) := by
    intro x hx
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < x by linarith [hx.1,pi_pos])
      (by linarith [hx.2,pi_pos])
    apply ContinuousAt.continuousWithinAt
    unfold level rise
    fun_prop (disch := exact hs.ne')
  obtain ⟨r,hr,hey⟩ := intermediate_value_Icc (show π/4 ≤ π/2 by linarith [pi_pos]) hc
    (show height d ∈ Icc _ _ from ⟨h₁.le,h₂.le⟩)
  refine ⟨r,⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩,hey⟩
  · rintro rfl
    exact h₁.ne hey
  · rintro rfl
    exact h₂.ne hey.symm

theorem radius_pos {r : ℝ} (hr : r ∈ Ioo (π/4) (π/2)) :
    0 < r^2 - (rise r)^2 := by
  have hp : 0 < r := by linarith [hr.1,pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hr.2,pi_pos])
  have hc : 0 < cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hr.2⟩
  have ha := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) hr.2.le hr.1
  have hb := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hr.2.le hr.1
  rw [Real.cos_pi_div_four] at ha
  rw [Real.sin_pi_div_four] at hb
  have h : rise r < r := by
    rw [rise,div_mul_eq_mul_div,div_lt_iff₀ hs]
    exact mul_lt_mul_of_pos_left (ha.trans hb) hp
  have h0 : 0 < rise r := by unfold rise; positivity
  nlinarith


def param (y : ℝ) : H := ⟨0,y,0,0⟩
def step (L : H) (z : H × H) :=
  (NormedSpace.exp (L*z.2), NormedSpace.exp (-L*z.1))

def first (a b c : ℝ) : H := ⟨a,a,b,c⟩
def second (a b c : ℝ) : H := ⟨a,-a,c,-b⟩
def point (y a b c : ℝ) : H × H :=
  (y⁻¹ • first a b c, y⁻¹ • second a b c)

theorem crossed (y a b c : ℝ) (hy : y ≠ 0) :
    param y * (point y a b c).2 = first a b c ∧
    -param y * (point y a b c).1 = second a b c := by
  constructor <;> apply Quaternion.ext <;>
    simp [param,point,first,second] <;> field_simp

theorem scale_exp (r : ℝ) (hr : 0 < r) (hs : 0 < sin r)
    (x : H) (ha : x.re = rise r) (hm : Quaternion.normSq x.im = r^2) :
    NormedSpace.exp x = (level r)⁻¹ • x := by
  have hn : ‖x.im‖ = r := by
    rw [Quaternion.normSq_eq_norm_mul_self] at hm
    nlinarith [norm_nonneg x.im]
  have h₁ : Real.exp (rise r) * (sin r / r) = (level r)⁻¹ := by
    rw [level,Real.exp_neg,mul_inv_rev,inv_inv,inv_div]
  have h₂ : Real.exp (rise r) * cos r = (level r)⁻¹ * rise r := by
    rw [← h₁]
    unfold rise
    field_simp
  rw [Quaternion.exp_eq, ← Real.exp_eq_exp_ℝ,hn,ha]
  apply Quaternion.ext
  · simpa [ha] using h₂
  · simp [← mul_assoc,h₁]
  · simp [← mul_assoc,h₁]
  · simp [← mul_assoc,h₁]

theorem fixed {r : ℝ} (hr : r ∈ Ioo (π/4) (π/2)) (b c : ℝ)
    (h : b^2 + c^2 = r^2 - (rise r)^2) :
    step (param (level r)) (point (level r) (rise r) b c) = point (level r) (rise r) b c := by
  have hp : 0 < r := by linarith [hr.1,pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hr.2,pi_pos])
  have hy : 0 < level r := by unfold level; positivity
  obtain ⟨hu,hv⟩ := crossed (level r) (rise r) b c hy.ne'
  rw [step,hu,hv]
  apply Prod.ext
  · apply scale_exp r hp hs _ rfl
    simp [Quaternion.normSq_def',first]
    linarith
  · apply scale_exp r hp hs _ rfl
    simp [Quaternion.normSq_def',second]
    linarith

def plane (x : H) := x.imJ = 0 ∧ x.imK = 0

theorem cap_planar (y : ℝ) (n : ℕ) :
    let z := (step (param y))^[n] (1,1)
    plane z.1 ∧ plane z.2 := by
  have ex (x : H) (hx : plane x) : plane (NormedSpace.exp x) := by
    simp [plane,Quaternion.exp_eq,hx.1,hx.2]
  have pos (x : H) (hx : plane x) : plane (param y * x) := by
    simp [param,plane,hx.1,hx.2]
  have neg (x : H) (hx : plane x) : plane (-param y * x) := by
    simp [param,plane,hx.1,hx.2]
  induction n with
  | zero => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hp,hq⟩ := ih
    constructor
    · exact ex _ (pos _ hq)
    · exact ex _ (neg _ hp)


theorem off_plane (y a b c : ℝ) (hy : y ≠ 0) (h : 0 < b^2+c^2) :
    ¬ plane (point y a b c).1 := by
  intro hp
  have hb : b = 0 := by simpa [point,first,hy] using hp.1
  have hc : c = 0 := by simpa [point,first,hy] using hp.2
  simp [hb,hc] at h

/-- The ordinary Dottie fold and an entire circle of transverse fixed pairs
share precisely the same imaginary parameter. -/
theorem at_fold {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) :
    ∃ r ∈ Ioo (π/4) (π/2), level r = height d ∧ 0 < r^2 - (rise r)^2 ∧
      ∀ b c : ℝ, b^2+c^2 = r^2 - (rise r)^2 →
        let z := point (height d) (rise r) b c
        step (param (height d)) z = z ∧ ¬plane z.1 ∧
          ∀ n : ℕ, (step (param (height d)))^[n] (1,1) ≠ z := by
  obtain ⟨r,hr,hy⟩ := angle_exists hd he
  refine ⟨r,hr,hy,radius_pos hr,?_⟩
  intro b c h
  have hp : 0 < height d := by rw [(dottie_fixed_multiplier hd he).2.2]; positivity
  have ho := off_plane (height d) (rise r) b c hp.ne' (h.symm ▸ radius_pos hr)
  refine ⟨by rw [← hy]; exact fixed hr b c h,ho,?_⟩
  intro n hn
  have hm := (cap_planar (height d) n).1
  rw [hn] at hm
  exact ho hm

theorem point_injective (y a : ℝ) (hy : y ≠ 0) :
    Function.Injective (fun t : ℝ × ℝ => point y a t.1 t.2) := by
  rintro ⟨b,c⟩ ⟨b',c'⟩ h
  have hq := congrArg Prod.fst h
  have hj := congrArg (fun x : H => x.imJ) hq
  have hk := congrArg (fun x : H => x.imK) hq
  simp [point, first,hy] at hj hk
  exact Prod.ext hj hk

theorem circle_nonempty {r : ℝ} (hr : r ∈ Ioo (π/4) (π/2)) (t : ℝ) :
    let R := Real.sqrt (r^2 - (rise r)^2)
    (R*cos t)^2 + (R*sin t)^2 = r^2 - (rise r)^2 := by
  dsimp only
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq, mul_one,
    Real.sq_sqrt (radius_pos hr).le]

theorem no_cap_limit (y : ℝ) (z : H × H) (ho : ¬plane z.1) :
    ¬Filter.Tendsto (fun n : ℕ => (step (param y))^[n] (1,1)) Filter.atTop
      (nhds z) := by
  intro ht
  have cl : IsClosed {w : H × H | plane w.1} :=
    (isClosed_eq (Quaternion.continuous_imJ.comp continuous_fst) continuous_const).inter
      (isClosed_eq (Quaternion.continuous_imK.comp continuous_fst) continuous_const)
  exact ho (cl.mem_of_tendsto ht (Filter.Eventually.of_forall (fun n => (cap_planar y n).1)))

end FieldTarget.Spire
end

#print axioms FieldTarget.Spire.angle_exists
#print axioms FieldTarget.Spire.cap_planar
#print axioms FieldTarget.Spire.at_fold
#print axioms FieldTarget.Spire.no_cap_limit
#print axioms FieldTarget.Spire.point_injective
