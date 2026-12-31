import UnitGrid31

/-! A radius-to-root decoder using a continuous real height parameter.
The four local comparison lemmas and argument formula are adapted from
SuperZeta/MellinRootPeeling.lean in the project's stable ports. -/
noncomputable section
namespace SuperZeta.Radial31
open Set MellinFilter31 QuartetShiftContinuation
open scoped Topology Classical

private lemma heights : StrictMono UnitSpectrum.levelHeight := by
  intro n m h
  obtain ⟨hn,en⟩ := UnitSpectrum.levelHeight_spec n
  obtain ⟨hm,em⟩ := UnitSpectrum.levelHeight_spec m
  apply (QuartetRadius.level_strictMonoOn.lt_iff_lt hn hm).mp
  change QuartetRadius.level (UnitSpectrum.levelHeight n) <
    QuartetRadius.level (UnitSpectrum.levelHeight m)
  rw [en,em]
  gcongr

private lemma cosh_div_increases : StrictMonoOn (fun t : ℝ => Real.cosh t / t)
    (Ici (9/5:ℝ)) := by
  have df (t : ℝ) (ht : (9/5:ℝ) ≤ t) := (Real.hasDerivAt_cosh t).div
    (hasDerivAt_id t) (by dsimp; linarith : id t ≠ 0)
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  rw [(df t ht.le).deriv]
  apply div_pos _ (sq_pos_of_pos (by dsimp; linarith))
  have h₁ := Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ t)
  have h₂ := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  have h₃ := Real.cosh_sub_sinh t
  dsimp
  nlinarith only [h₂,h₃,mul_le_mul (show 4/5 ≤ t-1 by linarith)
    (show 9/5 ≤ Real.sinh t by linarith) (by norm_num) (by linarith : 0 ≤ t-1)]

private lemma a_decreases : StrictAntiOn QuartetRadius.a (Ici (9/5:ℝ)) := by
  have df (t : ℝ) (ht : (9/5:ℝ) ≤ t) := (hasDerivAt_id t).div
    (Real.hasDerivAt_sinh t) (Real.sinh_pos_iff.mpr (by linarith : 0 < t)).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  change deriv (id / Real.sinh) t < 0
  rw [(df t ht.le).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (Real.sinh_pos_iff.mpr (by linarith)))
  simp only [one_mul, id_eq]
  nlinarith only [Real.cosh_sub_sinh t, Real.exp_pos (-t),
    mul_pos (show 0 < t-1 by linarith) (Real.cosh_pos t)]

private lemma slope_order {y z : ℝ} (hy : (9/5:ℝ) ≤ y) (hyz : y < z) :
    RootBounds.x y / y < RootBounds.x z / z := by
  have hz := hy.trans hyz.le
  have ya : 0 < QuartetRadius.a y := div_pos (by linarith) (Real.sinh_pos_iff.mpr (by linarith))
  have za : 0 < QuartetRadius.a z := div_pos (by linarith) (Real.sinh_pos_iff.mpr (by linarith))
  have ya' : QuartetRadius.a y < 1 := (div_lt_one (Real.sinh_pos_iff.mpr (by linarith))).mpr
    (Real.self_lt_sinh_iff.mpr (by linarith))
  have az := a_decreases hy hz hyz
  have sin_eq (t : ℝ) : Real.sin (QuartetRadius.θ t) =
      Real.sqrt (1 - (-(QuartetRadius.a t))^2) := Real.sin_arccos _
  have sy : 0 < Real.sin (QuartetRadius.θ y) := by
    rw [sin_eq]; apply Real.sqrt_pos.mpr
    nlinarith only [mul_pos (sub_pos.mpr ya') (show 0 < 1+QuartetRadius.a y by linarith)]
  have syz : Real.sin (QuartetRadius.θ y) ≤ Real.sin (QuartetRadius.θ z) := by
    rw [sin_eq,sin_eq]; apply Real.sqrt_le_sqrt
    nlinarith only [mul_self_le_mul_self za.le az.le]
  have hx := mul_lt_mul_of_pos_right (cosh_div_increases hy hz hyz) sy
  have hw := mul_le_mul_of_nonneg_left syz
    (div_pos (Real.cosh_pos z) (by linarith : 0 < z)).le
  simpa only [RootBounds.x, mul_div_right_comm] using hx.trans_le hw

private lemma arg_formula {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan (by linarith [h.1]) h.2]

theorem x_positive {y : ℝ} (hy : 0 < y) : 0 < RootBounds.x y := by
  have ha : 0 < QuartetRadius.a y := div_pos hy (Real.sinh_pos_iff.mpr hy)
  have hb : QuartetRadius.a y < 1 :=
    (div_lt_one (Real.sinh_pos_iff.mpr hy)).mpr (Real.self_lt_sinh_iff.mpr hy)
  apply mul_pos (Real.cosh_pos y)
  rw [QuartetRadius.θ, Real.sin_arccos, Real.sqrt_pos]
  nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1+QuartetRadius.a y by linarith)]

theorem angle_decreasing :
    StrictAntiOn (fun t => (RootBounds.u t).arg) (Ici (9/5 : ℝ)) := by
  intro y hy z hz hyz
  change 9/5 ≤ y at hy
  change 9/5 ≤ z at hz
  have yp : 0 < y := by linarith
  have zp : 0 < z := by linarith
  have hx : 0 < (RootBounds.u y).re := x_positive yp
  have hz' : 0 < (RootBounds.u z).re := x_positive zp
  change (RootBounds.u z).arg < (RootBounds.u y).arg
  rw [arg_formula hz',arg_formula hx]
  apply Real.arctan_strictMono
  apply (div_lt_div_iff₀ hz' hx).mpr
  change z * RootBounds.x y < y * RootBounds.x z
  linarith only [(div_lt_div_iff₀ yp zp).mp (slope_order hy hyz)]

def poleRadius (t : ℝ) := Real.exp (-2 * (RootBounds.u t).arg)

theorem radius_increasing : StrictMonoOn poleRadius (Ici (9/5 : ℝ)) := by
  intro y hy z hz hyz
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left (angle_decreasing hy hz hyz) (by norm_num))

def recoverHeight (R : ℝ) := Function.invFunOn poleRadius (Ici (9/5 : ℝ)) R

def decode (R : ℝ) := RootBounds.u (recoverHeight R)

theorem recover_height {t : ℝ} (ht : 9/5 ≤ t) :
    recoverHeight (poleRadius t) = t :=
  radius_increasing.injOn.leftInvOn_invFunOn ht

theorem decode_radius {t : ℝ} (ht : 9/5 ≤ t) :
    decode (poleRadius t) = RootBounds.u t := by
  rw [decode,recover_height ht]

theorem actual_radius (j : ℕ) :
    ‖(node 1 j)⁻¹‖ = poleRadius (UnitSpectrum.levelHeight j) := by
  rw [norm_inv,node_norm,mul_one,← Real.exp_neg,poleRadius,neg_mul]
  rfl

theorem decode_node (j : ℕ) :
    decode ‖(node 1 j)⁻¹‖ = upper j := by
  have ht : (9/5:ℝ) ≤ UnitSpectrum.levelHeight j := by
    linarith [QuartetLeading.height_interval.1, heights.monotone (Nat.zero_le j)]
  rw [actual_radius,decode_radius ht]
  rfl

end SuperZeta.Radial31

#print axioms SuperZeta.Radial31.x_positive
#print axioms SuperZeta.Radial31.angle_decreasing
#print axioms SuperZeta.Radial31.radius_increasing
#print axioms SuperZeta.Radial31.recover_height
#print axioms SuperZeta.Radial31.decode_radius
#print axioms SuperZeta.Radial31.actual_radius
#print axioms SuperZeta.Radial31.decode_node
