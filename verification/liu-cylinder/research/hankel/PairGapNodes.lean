import CylinderPaint
import SquareStrict
import SquareFreshSeries

/-!
A signed square root of the affine moment coordinate distinguishes
exceptional real zeros too. None of the bounds require the field
critical-line hypothesis.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.PairGap
open NewtonReview.SquareTest NewtonReview.SquareTest.SpectralReview
open PrimeRotation Complex Filter Topology ArtinPrimitiveRootsConjecture NumberField
open scoped ComplexConjugate

def lift (x : ℂ) : ℂ := ((1-9*x/4)/64)^((2:ℂ)⁻¹)

theorem lift_sq (x : ℂ) : lift x ^ 2 = (1-9*x/4)/64 := by simp [lift]

theorem lift_coord {x y : ℂ} (hy : y^2 = (1-9*x/4)/64) :
    x = 4/9*(1-64*y^2) := by rw [hy]; ring

theorem lift_real {x : ℂ} {t : ℝ} (he : x = t) (hp : 9/4*t ≤ 1) :
    (lift x).im = 0 := by
  have h₁ := congrArg Complex.re (lift_sq x)
  have h₂ := congrArg Complex.im (lift_sq x)
  have hx : (1-9*x/4)/64 = (((1-9*t/4)/64:ℝ):ℂ) := by rw [he]; push_cast; rfl
  rw [hx,Complex.ofReal_re,pow_two,mul_re] at h₁
  rw [hx,Complex.ofReal_im,pow_two,mul_im] at h₂
  have h : (lift x).re * (lift x).im = 0 := by linarith
  rcases mul_eq_zero.mp h with h|h
  · rw [h] at h₁
    nlinarith [sq_nonneg (lift x).im]
  · exact h

theorem small_im {x y : ℂ} (hy : y^2 = (1-9*x/4)/64) :
    y.im^2 ≤ ‖x‖ := by
  have h1 : (1:ℂ)-64*y^2 = 9*x/4 := by rw [hy]; ring
  have h2 : ‖(1:ℂ)-64*y^2‖ = 9*‖x‖/4 := by rw [h1]; norm_num [norm_div,norm_mul]
  have hr := re_le_norm ((1:ℂ)-64*y^2)
  have ht := norm_sub_norm_le (64*y^2) (1:ℂ)
  rw [norm_sub_rev,h2,norm_mul,norm_pow,Complex.sq_norm,normSq_apply] at ht
  rw [h2] at hr
  norm_num [pow_two,mul_re] at ht hr
  nlinarith [norm_nonneg x]

variable (K : Type) [Field K] [NumberField K]

theorem disk_facts (i : Copies K) :
    ‖q K i‖ ≤ 1/2 ∧ ‖1-9*q K i/4‖ < 1 := by
  obtain ⟨h₁,h₂⟩ := node_sector K (is_root K i)
  change ‖q K i‖ ≤ 1/2 at h₁
  change ‖q K i‖ ≤ 5/4*(q K i).re at h₂
  have hn : 0 < ‖q K i‖ := by
    apply norm_pos_iff.mpr
    exact inv_ne_zero (sub_ne_zero.mpr fun e =>
      nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4) (e.symm ▸ is_root K i))
  have eq : ‖1-9*q K i/4‖^2 =
      1 - 9/2*(q K i).re + (9/4)^2*‖q K i‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply]
    norm_num [div_eq_mul_inv,mul_re,mul_im]
    ring
  exact ⟨h₁, by nlinarith [mul_le_mul_of_nonneg_left h₁ hn.le]⟩

theorem in_disk (i : Copies K) : ‖lift (q K i)‖ < 1/8 := by
  have h : ‖lift (q K i)‖^2 = ‖1-9*q K i/4‖/64 := by
    rw [← norm_pow,lift_sq,norm_div]
    norm_num
  nlinarith [(disk_facts K i).2]

theorem norm_weight (i : Copies K) : ‖W (q K i)‖ ≤ 4*‖q K i‖ := by
  obtain ⟨h₁,h₂⟩ := disk_facts K i
  have h₃ : ‖1-2*q K i‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    norm_num
    linarith
  rw [W,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ ‖q K i‖*1*2^2 := by gcongr
    _ = _ := by ring

theorem weighted_sum : Summable (fun i : Copies K => ‖W (q K i)‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (norm_weight K) ((absolute K).mul_left 4)

theorem nonzero_node (i : Copies K) (hi : lift (q K i) ≠ 0) : W (q K i) ≠ 0 := by
  have hq : q K i ≠ 0 := by
    exact inv_ne_zero (sub_ne_zero.mpr fun e =>
      nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4) (e.symm ▸ is_root K i))
  have ht : 1-9*q K i/4 ≠ 0 := by
    intro h
    have h1 := lift_sq (q K i)
    rw [h,zero_div] at h1
    exact hi (sq_eq_zero_iff.mp h1)
  have hw : 1-2*q K i ≠ 0 := by
    intro h
    have h2 : q K i = 1/2 := by linear_combination -h/2
    have hx : (↑((9:ℝ)/4):ℂ)-i.1 = 2 := by
      rw [q,node,one_div] at h2
      exact inv_injective h2
    have he : i.1 = (↑((1:ℝ)/4):ℂ) := by
      push_cast at hx ⊢
      linear_combination -hx
    have hh := is_root K i
    rw [he] at hh
    exact at_quarter K hh
  exact mul_ne_zero (mul_ne_zero hq ht) (pow_ne_zero _ hw)

theorem far_node : ∃ i : Copies K, lift (q K i) ≠ 0 := by
  obtain ⟨x,hx,hlt⟩ := (far_zeros K 0).nonempty
  let i : Copies K := ⟨x,⟨0,Nat.pos_of_ne_zero (order_ne_zero K hx)⟩⟩
  refine ⟨i,fun h => ?_⟩
  have he := lift_coord (lift_sq (q K i))
  rw [h] at he
  have h1 : (↑((9:ℝ)/4):ℂ) - x = (9/4:ℂ) := by
    apply inv_injective
    change q K i = _
    rw [he]
    norm_num
  have h2 : x = 0 := by push_cast at h1; linear_combination -h1
  simp [h2] at hlt

theorem zero_position {i : Copies K} (h : (lift (q K i)).im = 0) :
    i.1.im = 0 ∧ i.1.re ≤ 0 := by
  have hn : (↑((9:ℝ)/4):ℂ) - i.1 ≠ 0 := sub_ne_zero.mpr
    fun e => nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4) (e.symm ▸ is_root K i)
  let t : ℝ := (lift (q K i)).re
  have ht : lift (q K i) = (t:ℂ) := Complex.ext rfl (by simp [h])
  have he := lift_coord (lift_sq (q K i))
  rw [ht] at he
  let r : ℝ := 4/9*(1-64*t^2)
  have hr : q K i = (r:ℂ) := by rw [he]; unfold r; push_cast; rfl
  have hs : 0 ≤ r := by
    have hh := (node_sector K (is_root K i)).2
    change ‖q K i‖ ≤ 5/4*(q K i).re at hh
    rw [hr,Complex.ofReal_re] at hh
    linarith [norm_nonneg (r:ℂ)]
  apply locate hn
  · change conj (q K i) = q K i
    rw [hr,Complex.conj_ofReal]
  · change 0 ≤ (weight (9/4) (q K i)).re
    have hh : weight (9/4) (q K i) = ((r*(64*t^2):ℝ):ℂ) := by
      rw [weight,hr]
      unfold r
      push_cast
      ring
    rw [hh,Complex.ofReal_re]
    positivity

theorem support_iff :
    (∀ i : Copies K, (lift (q K i)).im = 0) ↔ DedekindZetaRH K := by
  constructor
  · intro h
    rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
    intro s h₁ h₂ h₃
    have hz := match_zero K s h₁ h₂ h₃
    let i : Copies K := ⟨_,⟨0,Nat.pos_of_ne_zero (order_ne_zero K hz)⟩⟩
    obtain ⟨hi,hr⟩ := zero_position K (h i)
    let w := s - 1/2
    change (w^2).im = 0 at hi
    change (w^2).re ≤ 0 at hr
    rw [pow_two,Complex.mul_im] at hi
    rw [pow_two,Complex.mul_re] at hr
    have hzero : w.re * w.im = 0 := by nlinarith
    have hw : w.re = 0 := by
      rcases mul_eq_zero.mp hzero with h'|h'
      · exact h'
      · rw [h'] at hr
        nlinarith
    simpa [w,sub_eq_zero] using hw
  · intro h i
    obtain ⟨t,he,_,hp⟩ := q_interval K h i
    exact lift_real he hp

theorem W_real (h : DedekindZetaRH K) (i : Copies K) :
    (W (q K i)).im = 0 ∧ 0 ≤ (W (q K i)).re := by
  obtain ⟨t,he,ht,hp⟩ := q_interval K h i
  have hv : W (q K i) = ((t*(1-9*t/4)*(1-2*t)^2:ℝ):ℂ) := by
    rw [W,he]
    push_cast
    rfl
  rw [hv,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,mul_nonneg (mul_nonneg ht.le (by linarith)) (sq_nonneg _)⟩

theorem fresh_W (n : ℕ) (i : Copies K) :
    W (q K i) * q K i ^ n = freshTerm n i.1 := by
  rw [fresh_node K n i,W,weight]
  push_cast
  ring

theorem moment_value (n : ℕ) :
    HasSum (fun i : Copies K => (W (q K i)*q K i ^ n).re) (difference K n) := by
  simp_rw [fresh_W K n]
  exact fresh_coefficient K n

theorem difference_bound (n : ℕ) :
    |difference K n| ≤ ∑' i, ‖W (q K i)‖ := by
  have ha (i : Copies K) : |(W (q K i)*q K i ^ n).re| ≤ ‖W (q K i)‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      ((disk_facts K i).1.trans (by norm_num)))
  exact abs_le.mpr ⟨hasSum_le (fun v => (abs_le.mp (ha v)).1)
    (weighted_sum K).hasSum.neg (moment_value K n),
    hasSum_le (fun v => (abs_le.mp (ha v)).2) (moment_value K n) (weighted_sum K).hasSum⟩

end FieldTarget.CylinderThesis.PairGap
