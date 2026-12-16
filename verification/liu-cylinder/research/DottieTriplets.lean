import DottieDecoder
noncomputable section
namespace FieldTarget.Spire.Wind
open NormedSpace

def J (b p q r s : ℝ) : D := box ⟨0,0,b,0⟩ ⟨p,q,r,s⟩
def K (b p q r s : ℝ) : D := box ⟨0,0,0,b⟩ ⟨p,q,s,r⟩
def edge (d : ℝ) (z : D) : D := exp (plain (param (quarter*d))*z)
def sign (x : ℝ) : Prop := x = 1 ∨ x = -1

theorem sign.mul {b d : ℝ} (hb : sign b) (hd : sign d) : sign (b*d) := by
  rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num [sign]
theorem sign.neg {b : ℝ} (hb : sign b) : sign (-b) := by
  rcases hb with rfl|rfl <;> norm_num [sign]

theorem tilt (x h t v y w : H) (hx : exp x = y) (hv : h - bracket t x = v)
    (hc : bracket x v = 0) (hw : y*v + bracket t y = w) :
    exp (box x h) = box y w := by
  apply TrivSqZeroExt.ext
  · exact (project (box x h)).trans hx
  · have e := transport x h t (by rw [hv,hc])
    rw [hv,hx] at e
    exact (sub_eq_iff_eq_add.mp e).trans hw

theorem plain_prod (l u v : H) : plain l * box u v = box (l*u) (l*v) := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    change l*v+0*u = l*v
    simp

theorem fromJ {b d : ℝ} (hb : sign b) (hd : sign d) (p q r s : ℝ) :
    edge d (J b p q r s) =
      K (d*b) (-quarter*b*r) (d*p) (-quarter*b*q) (-d*s) := by
  rw [edge,J,K,plain_prod]
  apply tilt _ _ (⟨0,b*s/2,b*p/2,0⟩ : H) (⟨-quarter*d*q,0,0,quarter*d*r⟩ : H)
  · rw [exp_quarter _ (by simp [param]) (by
      rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;> simp [Quaternion.normSq_def',param])]
    have ha : quarter ≠ 0 := by unfold quarter; positivity
    apply Quaternion.ext <;> simp [param]; field_simp
  · rcases hb with rfl|rfl <;> apply Quaternion.ext <;> simp [param,bracket] <;> ring
  · apply Quaternion.ext <;> simp [param,bracket] <;> ring
  · rcases hd with rfl|rfl <;> rcases hb with rfl|rfl <;>
      apply Quaternion.ext <;> simp [bracket] <;> ring

theorem fromK {b d : ℝ} (hb : sign b) (hd : sign d) (p q r s : ℝ) :
    edge d (K b p q r s) =
      J (-(d*b)) (-quarter*b*r) (d*p) (quarter*b*q) (d*s) := by
  rw [edge,K,J,plain_prod]
  apply tilt _ _ (⟨0,-b*s/2,0,b*p/2⟩ : H) (⟨-quarter*d*q,0,-quarter*d*r,0⟩ : H)
  · rw [exp_quarter _ (by simp [param]) (by
      rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;> simp [Quaternion.normSq_def',param])]
    have ha : quarter ≠ 0 := by unfold quarter; positivity
    apply Quaternion.ext <;> simp [param]; field_simp
  · rcases hb with rfl|rfl <;> apply Quaternion.ext <;> simp [param,bracket] <;> ring
  · apply Quaternion.ext <;> simp [param,bracket] <;> ring
  · rcases hd with rfl|rfl <;> rcases hb with rfl|rfl <;>
      apply Quaternion.ext <;> simp [bracket] <;> ring

def three (x y z : ℝ) (v : D) := edge z (edge y (edge x v))

theorem triplet {x y z : ℝ} (hx : sign x) (hy : sign y) (hz : sign z)
    (p q r s : ℝ) :
    three x y z (J 1 p q r s) =
    K (-(x*y*z)) (quarter^2*x*y*p) (quarter^2*x*z*q) (-quarter^2*x*r) (x*y*z*s) := by
  have h1 : sign 1 := Or.inl rfl
  rw [three,fromJ h1 hx,fromK (hx.mul h1) hy,fromJ (hy.mul (hx.mul h1)).neg hz]
  congr 1 <;> (rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> ring)

theorem four {x y z w : ℝ} (hx : sign x) (hy : sign y) (hz : sign z) (hw : sign w)
    (p q r s : ℝ) :
    edge w (three x y z (J 1 p q r s)) =
    J (x*y*z*w) (-quarter^3*y*z*r) (quarter^2*w*x*y*p) (-quarter^3*y*q) (x*y*z*w*s) := by
  rw [triplet hx hy hz,fromK ((hx.mul hy).mul hz).neg hw]
  congr 1 <;> (rcases hx with rfl|rfl <;> rcases hz with rfl|rfl <;> ring)

theorem four_collision {x y z w : ℝ} (hx : sign x) (hy : sign y) (hz : sign z) (hw : sign w)
    (v : H) :
    edge w (three x y z (box axisJ v)) =
    edge (-w) (three (-x) y z (box axisJ v)) := by
  change edge w (three x y z (J 1 v.re v.imI v.imJ v.imK)) =
    edge (-w) (three (-x) y z (J 1 v.re v.imI v.imJ v.imK))
  rw [four hx hy hz hw,four hx.neg hy hz hw.neg]
  congr 1 <;> ring

def pairRead (x y z : ℝ) :=
  (three x y z (exp (paint jx)), three x y z (paint axisJ))

theorem read_three {x y z : ℝ} (hx : sign x) (hy : sign y) (hz : sign z) :
    pairRead x y z = (K (-(x*y*z)) (-quarter^3*x*y) 0 0 0,
      K (-(x*y*z)) 0 0 (-quarter^2*x) 0) := by
  have a : exp (paint jx) = J 1 (-quarter) 0 0 0 := by
    rw [paint,dual_exp _ _ rfl,exp_jx]
    apply TrivSqZeroExt.ext
    · rfl
    · change axisJ*jx = (⟨-quarter,0,0,0⟩ : H)
      apply Quaternion.ext <;> simp [axisJ,jx]
  rw [pairRead,a,show paint axisJ = J 1 0 0 1 0 from rfl,triplet hx hy hz,triplet hx hy hz]
  congr 2 <;> ring

theorem triplet_unique {x y z u v w : ℝ} (hx : sign x) (hy : sign y) (hz : sign z)
    (hu : sign u) (hv : sign v) (hw : sign w)
    (eq : pairRead x y z = pairRead u v w) : x=u ∧ y=v ∧ z=w := by
  rw [read_three hx hy hz,read_three hu hv hw] at eq
  have e1 : -quarter^2*x = -quarter^2*u :=
    congrArg (fun t : D × D => t.2.snd.imK) eq
  have e2 : -quarter^3*x*y = -quarter^3*u*v :=
    congrArg (fun t : D × D => t.1.snd.re) eq
  have e3 : -(x*y*z) = -(u*v*w) :=
    congrArg (fun t : D × D => t.1.fst.imK) eq
  have ha : 0 < quarter := by unfold quarter; positivity
  have h1 := mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 ha.ne')) e1
  subst u
  have nx : x ≠ 0 := by rcases hx with rfl|rfl <;> norm_num
  have ny : y ≠ 0 := by rcases hy with rfl|rfl <;> norm_num
  have h2 := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ha.ne')) nx) e2
  subst v
  exact ⟨rfl,rfl,mul_left_cancel₀ (mul_ne_zero nx ny) (neg_injective e3)⟩

/-- Combine the logarithmic and radial readings in one square-zero mark. -/
def mixed (x y z : ℝ) := three x y z (J 1 (-quarter) 0 1 0)

theorem mixed_formula {x y z : ℝ} (hx : sign x) (hy : sign y) (hz : sign z) :
    mixed x y z = K (-(x*y*z)) (-quarter^3*x*y) 0 (-quarter^2*x) 0 := by
  rw [mixed,triplet hx hy hz]
  congr 1 <;> ring

theorem mixed_unique {x y z u v w : ℝ} (hx : sign x) (hy : sign y) (hz : sign z)
    (hu : sign u) (hv : sign v) (hw : sign w)
    (eq : mixed x y z = mixed u v w) : x=u ∧ y=v ∧ z=w := by
  rw [mixed_formula hx hy hz,mixed_formula hu hv hw] at eq
  have e1 : -quarter^2*x = -quarter^2*u := congrArg (fun t : D => t.snd.imK) eq
  have e2 : -quarter^3*x*y = -quarter^3*u*v := congrArg (fun t : D => t.snd.re) eq
  have e3 : -(x*y*z) = -(u*v*w) := congrArg (fun t : D => t.fst.imK) eq
  apply triplet_unique hx hy hz hu hv hw
  rw [read_three hx hy hz,read_three hu hv hw,e1,e2,e3]

end FieldTarget.Spire.Wind
end
#print axioms FieldTarget.Spire.Wind.triplet
#print axioms FieldTarget.Spire.Wind.four
#print axioms FieldTarget.Spire.Wind.triplet_unique
#print axioms FieldTarget.Spire.Wind.mixed_unique
#print axioms FieldTarget.Spire.Wind.four_collision
