import OrbPairResponse29

/-!
# Two supports for the signed pair recurrence

The shifted disk gives separate constants on the mixed and quadratic errors.
The contour surrounding a strip instead increases the common base by 4δ².
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap.Test
open Filter Topology

def strip (y : ℝ) (z : ℂ) := ‖z‖ ≤ 1/2 ∧ z.im ^ 2 ≤ y

theorem on_strip {y : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (h : (z.im-w.im)^2 ≤ y) : ‖kernel z w‖ ≤ 1 + y := by
  let v := z-w
  have hv : ‖v‖ ≤ 1 := (norm_sub_le z w).trans (by linarith)
  have hs := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hs
  have h0 : 0 ≤ 2-2*v.im^2-v.re^2 := by nlinarith [sq_nonneg v.re]
  have k := kernel_sq v
  have h1 : ‖1-v^2‖ ≤ 1+v.im^2 := by
    nlinarith only [k,mul_nonneg (sq_nonneg v.re) h0,sq_nonneg v.im]
  refine h1.trans (add_le_add le_rfl ?_)
  exact h

theorem common {y : ℝ} {z w : ℂ} (hz : strip y z) (hw : strip y w) :
    ‖kernel z w‖ ≤ 1+4*y :=
  on_strip hz.1 hw.1 (by nlinarith [hz.2,hw.2,sq_nonneg (z.im+w.im)])

variable {ι : Type*} {a c : ℕ → ℝ} {m z : ι → ℂ} {b : ℝ}

def massSum (m : ι → ℂ) := ∑' i, ‖m i‖

theorem mass_nonneg (m : ι → ℂ) : 0 ≤ massSum m := tsum_nonneg fun _ => norm_nonneg _

/-- Compare against the infinite reading through the two moment functionals. -/
theorem box_error (d : ArrayData m z b) (r : Realizes a m z)
    {e E : ℝ} (he : 0 ≤ e) (hE : 0 ≤ E)
    (h : Bound (moments c - moments a) (strip (b^2+e)) E) (n : ℕ) :
    |pair c n 0 0 - full m z n| ≤
      (2*massSum m + E)*E*(1+4*(b^2+e))^n := by
  have hm := mass_nonneg m
  have hs : Bound (moments a) (strip (b^2+e)) (massSum m) := by
    intro F hF R hr ic
    refine spectral d r _ hF _ hr fun x hx => ic x ?_
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [← pair_eq_full r]
  have base : 0 ≤ 1+4*(b^2+e) := by positivity
  exact (perturb hm hE base base hs h (fun _ hp _ hq => common hp hq)
    (fun _ hp _ hq => common hp hq) n).trans_eq (by ring)

theorem disk_error (d : ArrayData m z b) (r : Realizes a m z) (hb : b ≤ 9/200)
    {E : ℝ} (hE : 0 ≤ E)
    (h : Bound (moments c - moments a) (fun p => ‖p‖ ≤ Real.sqrt 5 / 16) E) (n : ℕ) :
    |pair c n 0 0 - full m z n| ≤
      2*massSum m*E*(1+(37/200)^2)^n + E^2*(1+5/64)^n := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hR : Real.sqrt 5/16 ≤ (7:ℝ)/50 := by nlinarith
  have hp {x : ℂ} (hx : ‖x‖ ≤ Real.sqrt 5/16) : strip (5/256) x := by
    refine ⟨by linarith, ?_⟩
    have hi := pow_le_pow_left₀ (abs_nonneg x.im) ((Complex.abs_im_le_norm x).trans hx) 2
    rw [sq_abs] at hi
    nlinarith
  rw [← pair_eq_full r]
  refine perturb (mass_nonneg m) hE (by positivity) (by positivity) (spectral d r) h ?_ ?_ n
  · intro v hv w hw
    refine on_strip (by linarith [hv.1]) (hp hw).1 ?_
    have hv' : |v.im| ≤ b := by
      nlinarith only [d.nonneg,hv.2,sq_abs v.im]
    have hw' : |w.im| ≤ 7/50 := (Complex.abs_im_le_norm w).trans (hw.trans hR)
    have le : |v.im-w.im| ≤ 37/200 := (abs_sub _ _).trans (by linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) le 2
  · intro v hv w hw
    exact (common (hp hv) (hp hw)).trans_eq (by norm_num)

theorem mixed_base : (904/1000 : ℝ) * (1+(37/200)^2) < scale := by norm_num [scale]
theorem error_base : (904/1000 : ℝ)^2 * (1+5/64) < scale := by norm_num [scale]
theorem rounding_margin : (1:ℝ) < 2^3*(903/1000)^20 := by norm_num

abbrev smallDisk : Site := fun z => ‖z‖ ≤ Real.sqrt 5/16

theorem disk_limit {f : ℕ → ℕ → ℝ} (d : ArrayData m z b) (r : Realizes a m z)
    (hb : b ≤ 9/200) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ᶠ n in atTop, Bound (moments (f n) - moments a) smallDisk (E*(904/1000)^n)) :
    Tendsto (fun n => (pair (f n) n 0 0 - full m z n)/scale^n) atTop (𝓝 0) := by
  let x : ℝ := 904/1000
  let k : ℝ := 1 + (37/200)^2
  let j : ℝ := 1 + 5/64
  have hs : 0 < scale := by norm_num [scale]
  have ht (u : ℝ) (hu : 0 ≤ u) (hu' : u < scale) (C : ℝ) :
      Tendsto (fun n : ℕ => C*(u/scale)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hu hs.le)
      ((div_lt_one hs).mpr hu')).const_mul C
  have hlim := (ht (x*k) (by unfold x k; positivity) mixed_base (2*massSum m*E)).add
    (ht (x^2*j) (by unfold j; positivity) error_base (E^2))
  rw [add_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hs _)]
  refine (div_le_div_of_nonneg_right (disk_error d r hb (by positivity) hn n)
    (pow_pos hs n).le).trans_eq ?_
  simp only [x,k,j,div_pow,mul_pow,← pow_mul]
  ring

theorem disk_criterion {f : ℕ → ℕ → ℝ} (d : ArrayData m z b) (r : Realizes a m z)
    (hb : b ≤ 9/200) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ᶠ n in atTop, Bound (moments (f n) - moments a) smallDisk (E*(904/1000)^n)) :
    (∀ i, (z i).im = 0) ↔ ∃ᶠ n in atTop, pair (f (n+1)) (n+1) 0 0 ≤ pair (f n) n 0 0 :=
  adjacent_iff (G := fun n => pair (f n) n 0 0) d (disk_limit d r hb hE h)

end FieldTarget.CylinderThesis.PairGap.Test
end

open FieldTarget.CylinderThesis.PairGap.Test
#print axioms on_strip
#print axioms common
#print axioms box_error
#print axioms disk_error
#print axioms rounding_margin
#print axioms disk_limit
#print axioms disk_criterion
