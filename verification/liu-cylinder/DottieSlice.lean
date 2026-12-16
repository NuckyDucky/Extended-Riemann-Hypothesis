import DottieTilt

/-! Determine planarity relative to the parameter's own imaginary axis,
independently of the coordinate plane used to render a picture. -/
noncomputable section
namespace FieldTarget.Spire
open Real Set SuperZeta.StirlingCorrection

def inSlice (L : H) (z : H × H) := Commute L z.1 ∧ Commute L z.2

theorem cap_slice (L : H) (n : ℕ) : inSlice L ((step L)^[n] (1,1)) := by
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  induction n with
  | zero => exact ⟨Commute.one_right _,Commute.one_right _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨((Commute.refl L).mul_right ih.2).exp_right,
      ((Commute.refl L).neg_right.mul_right ih.1).exp_right⟩

theorem cap_limit_slice (L : H) (z : H × H)
    (h : Filter.Tendsto (fun n : ℕ => (step L)^[n] (1,1)) Filter.atTop (nhds z)) :
    inSlice L z := by
  have hc : IsClosed {w : H × H | inSlice L w} :=
    (isClosed_eq (continuous_const.mul continuous_fst) (continuous_fst.mul continuous_const)).inter
      (isClosed_eq (continuous_const.mul continuous_snd) (continuous_snd.mul continuous_const))
  exact hc.mem_of_tendsto h (Filter.Eventually.of_forall (cap_slice L))

theorem plane_commute (x y : ℝ) (hy : 0 < y) (p : H) :
    Commute (put (⟨x,y⟩ : ℂ)) p ↔ plane p := by
  constructor
  · intro h
    have hj := congrArg (fun q : H => q.imJ) h.eq
    have hk := congrArg (fun q : H => q.imK) h.eq
    simp [put] at hj hk
    exact ⟨(mul_eq_zero.mp (show y * p.imJ = 0 by linarith)).resolve_left hy.ne',
      (mul_eq_zero.mp (show y * p.imK = 0 by linarith)).resolve_left hy.ne'⟩
  · intro h
    change _ * p = p * _
    apply Quaternion.ext <;> simp [put,h.1,h.2] <;> ring

theorem move_iter {u L M : H} (hu : u ≠ 0) (he : u*L = M*u) (z : H × H) (n : ℕ) :
    move u ((step L)^[n] z) = (step M)^[n] (move u z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',move_step hu he,ih,
      Function.iterate_succ_apply']

theorem move_inj {u : H} (hu : u ≠ 0) : Function.Injective (move u) :=
  fun _ _ e => Prod.ext (turn_injective hu (congrArg Prod.fst e))
    (turn_injective hu (congrArg Prod.snd e))

theorem moved_slice {u L M : H} (hu : u ≠ 0) (he : u*L = M*u) (z : H × H) :
    inSlice M (move u z) ↔ inSlice L z := by
  have hl : turn u L = M := by rw [turn,he,mul_assoc,mul_inv_cancel₀ hu,mul_one]
  have hm (p q : H) : turn u (p*q) = turn u p * turn u q := by
    simp only [turn,mul_assoc]
    rw [← mul_assoc u⁻¹ u,inv_mul_cancel₀ hu,one_mul]
  have ht (p : H) : Commute M (turn u p) ↔ Commute L p := by
    rw [← hl]
    change turn u L * turn u p = turn u p * turn u L ↔ L * p = p * L
    rw [← hm,← hm,(turn_injective hu).eq_iff]
  exact and_congr (ht z.1) (ht z.2)

theorem rotate_axis (x y j k Y : ℝ) (hy : 0 < y) (hp : 0 < Y)
    (h : Y^2 = y^2+j^2+k^2) :
    ∃ u : H, u ≠ 0 ∧ u * put (⟨x,Y⟩ : ℂ) = radial x y j k * u := by
  refine ⟨radial 0 (Y+y) j k,?_,?_⟩
  · intro e
    exact (add_pos hp hy).ne' (congrArg (fun q : H => q.imI) e)
  · apply Quaternion.ext <;> simp [radial,put] <;> nlinarith

theorem relative_return (x y j k : ℝ) (hx : x ≠ 0) (hy : 0 < y) (m : ℕ) (hm : 0 < m)
    (hs : 2*(↑(2*m:ℕ):ℝ)*|x| < y) (z : H × H)
    (h : (step (radial x y j k))^[2*m] z = z) : inSlice (radial x y j k) z := by
  let Y := √(y^2+j^2+k^2)
  have hb : y ≤ Y := (Real.le_sqrt hy.le (by positivity)).mpr (by nlinarith)
  obtain ⟨u,hu,he⟩ := rotate_axis x y j k Y hy (hy.trans_le hb) (Real.sq_sqrt (by positivity))
  have hs' : Function.Surjective (move u) := by
    intro w
    refine ⟨move u⁻¹ w,?_⟩
    have undo (p : H) : turn u (turn u⁻¹ p) = p := by
      simp only [turn,inv_inv,← mul_assoc,mul_inv_cancel₀ hu,one_mul]
      rw [mul_assoc,mul_inv_cancel₀ hu,mul_one]
    exact Prod.ext (undo _) (undo _)
  obtain ⟨w,rfl⟩ := hs' z
  rw [moved_slice hu he]
  rw [← move_iter hu he] at h
  obtain ⟨hp,hq⟩ := flank_planar x Y hx (hy.trans_le hb) m hm (hs.trans_le hb) w (move_inj hu h)
  exact ⟨(plane_commute _ _ (hy.trans_le hb) _).mpr hp,
    (plane_commute _ _ (hy.trans_le hb) _).mpr hq⟩

/-- On the entire equal-height sphere, an intrinsically transverse return
at 640 steps exists exactly at the pure imaginary equator. The witness
there can be chosen fixed, so it does not certify minimal period 640. -/
theorem sphere_classification (x j k : ℝ) (h : x^2+j^2+k^2 = archivedDottieFlank^2) :
    let L := radial x archivedDottieMidIm j k
    (∃ z, (step L)^[640] z = z ∧ ¬inSlice L z) ↔ x = 0 := by
  have hy : 0 < archivedDottieMidIm := by norm_num [archivedDottieMidIm]
  dsimp only
  constructor
  · rintro ⟨z,hz,ho⟩
    by_contra hn
    have ha : |x| ≤ archivedDottieFlank := by
      apply (sq_le_sq₀ (abs_nonneg x) (by norm_num [archivedDottieFlank])).mp
      rw [sq_abs]
      nlinarith
    apply ho
    refine relative_return x _ j k hn hy 320 (by decide) ?_ z hz
    norm_num [archivedDottieFlank,archivedDottieMidIm] at ha ⊢
    linarith
  · rintro rfl
    let y := archivedDottieMidIm
    let Y := √(y^2+j^2+k^2)
    have hb : y ≤ Y := (Real.le_sqrt hy.le (by positivity)).mpr (by nlinarith)
    have hp := hy.trans_le hb
    have hh : Y < π/2 := by
      apply lt_trans _ (show (1:ℝ) < π/2 by linarith [Real.pi_gt_three])
      rw [show Y = √(y^2+j^2+k^2) by rfl,Real.sqrt_lt (by positivity) (by norm_num)]
      norm_num [y,archivedDottieMidIm,archivedDottieFlank] at h ⊢
      linarith
    obtain ⟨u,hu,he⟩ := rotate_axis 0 y j k Y hy hp (Real.sq_sqrt (by positivity))
    obtain ⟨r,hr,hrY⟩ := ring_from_mid hb hh
    let R := √(r^2-rise r^2)
    have hR : R^2+0^2 = r^2-rise r^2 := by simp [R,Real.sq_sqrt (radius_pos hr).le]
    let z := point Y (rise r) R 0
    have hf : step (put (⟨0,Y⟩ : ℂ)) z = z := by
      change step (param Y) (point Y (rise r) R 0) = point Y (rise r) R 0
      rw [← hrY]
      exact fixed hr _ _ hR
    refine ⟨move u z,?_,?_⟩
    · rw [← move_iter hu he,Function.iterate_fixed hf]
    · rw [moved_slice hu he]
      intro hm
      exact off_plane Y (rise r) R 0 hp.ne' (hR.symm ▸ radius_pos hr)
        ((plane_commute 0 Y hp _).mp hm.1)

end FieldTarget.Spire
end
#print axioms FieldTarget.Spire.cap_slice
#print axioms FieldTarget.Spire.cap_limit_slice
#print axioms FieldTarget.Spire.sphere_classification
