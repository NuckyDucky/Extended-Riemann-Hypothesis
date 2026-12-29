import OrbStripEdge29
import OrbStripConstants29

/-! Real coordinates for the two edge tests. -/

noncomputable section
namespace OrbStrip
open Metric Set Complex

def arc (d t : ℝ) : ℂ :=
  centerPoint + (pole d - centerPoint) * Complex.exp ((t:ℂ) * I)

theorem arc_zero (d : ℝ) : arc d 0 = pole d := by simp [arc]

theorem arc_mem (d t : ℝ) : arc d t ∈ sphere centerPoint (diskRadius d) := by
  rw [mem_sphere, dist_eq_norm_sub, arc, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, diskRadius]

theorem arc_cover {d : ℝ} (hr : 0 < diskRadius d) {z : ℂ}
    (hz : z ∈ sphere centerPoint (diskRadius d)) : ∃ t : ℝ, |t| ≤ 4 ∧ z = arc d t := by
  let b := pole d - centerPoint
  let w := (z - centerPoint) / b
  have hn : ‖b‖ = diskRadius d := rfl
  have hb : b ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have hw : ‖w‖ = 1 := by
    rw [mem_sphere,dist_eq_norm_sub] at hz
    rw [show w = (z - centerPoint) / b from rfl,norm_div,hz,hn,div_self hr.ne']
  have he := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at he
  refine ⟨Complex.arg w,(Complex.abs_arg_le_pi w).trans Real.pi_lt_four.le,?_⟩
  change z = centerPoint + b * Complex.exp ((Complex.arg w:ℂ) * I)
  rw [he, show w = (z - centerPoint) / b from rfl,mul_div_cancel₀ _ hb]
  ring

def test (d : ℝ) (L : ℂ) (t : ℝ) : ℝ :=
  ‖ret L (arc d t) - centerPoint‖^2 - diskRadius d ^ 2

theorem test_eq (d : ℝ) (L : ℂ) (t : ℝ) :
    test d L t = traceDist L (arc d t)^2 - diskRadius d^2 := by
  rw [traceDist, dist_eq_norm_sub, test]

theorem test_zero {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    test d (tip d) 0 = 0 := by
  rw [test,arc_zero,(neutral hd he).1,diskRadius,sub_self]

def topParam (d x : ℝ) : ℂ := (x:ℂ) + tip d
def leftParam (d u : ℝ) : ℂ := tip d - (u:ℂ) * I

theorem edges_from_tests {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (left : ∀ u t : ℝ, u ∈ Icc 0 (radius d) → |t| ≤ 4 → test d (leftParam d u) t ≤ 0)
    (top : ∀ x t : ℝ, x ∈ Ioc 0 32 → |t| ≤ 4 → test d (topParam d x) t < 0) :
    EdgeBounds (radius d) (diskRadius d) := by
  obtain ⟨hl,hu⟩ := disk_bounds hd he
  have hr : 0 < diskRadius d := by linarith
  have hs := strip_constants hd he
  refine ⟨hl,hu.le,Real.exp_pos _,by linarith [hs.2.2.2],?_,?_⟩
  · intro L z hx hy hz
    obtain ⟨t,ht,rfl⟩ := arc_cover hr hz
    have e : leftParam d (radius d - L.im) = L := by
      apply Complex.ext <;> simp [leftParam,tip,hx]
    have h := left (radius d - L.im) t ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩ ht
    rw [e, test_eq] at h
    nlinarith
  · intro L z hx hy hz
    obtain ⟨t,ht,rfl⟩ := arc_cover hr hz
    have e : topParam d L.re = L := by
      apply Complex.ext <;> simp [topParam,tip,hy]
    have h := top L.re t hx ht
    rw [e,test_eq] at h
    nlinarith

end OrbStrip

#print axioms OrbStrip.test_zero
#print axioms OrbStrip.edges_from_tests
