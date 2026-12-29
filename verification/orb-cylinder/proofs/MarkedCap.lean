import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Quaternion
import SuperZeta.Dottie
import QuaternionPaint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
/-! The genuine (1,1) cap on the lower centerline, including the unit-multiplier tip. -/
noncomputable section
namespace Cap
open Real Filter Topology SuperZeta.Reciprocal SuperZeta.Dottie
open scoped ComplexConjugate

private theorem radial {r : ℝ} (hr : 0 ≤ r) :
    (1 - exp (-r)) * (1+r/2) ≤ r := by
  let f (x : ℝ) := (1-x/2)*exp x-x/2
  have hd (x : ℝ) : HasDerivAt f (((1-x)*exp x-1)/2) x := by
    unfold f
    convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).div_const 2)).mul
      (Real.hasDerivAt_exp x)).sub ((hasDerivAt_id' x).div_const 2) using 1
    simp only [Pi.sub_apply]
    ring
  have h : Antitone f := antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) (by
    intro x
    rw [(hd x).deriv]
    have aux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at aux
    linarith)
  have hu := h hr
  simp only [f, exp_zero] at hu
  have hh := mul_le_mul_of_nonneg_right hu (exp_pos (-r)).le
  rw [sub_mul, mul_assoc, ← exp_add,add_neg_cancel,exp_zero] at hh
  linarith

theorem angular {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    ((1-exp (-r))^2 + 2*exp (-r)*(1-cos b)) * (1+r/2)^2 ≤ r^2 + b^2 := by
  have he : exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have h1 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr he) (by linarith : 0 ≤ 1+r/2))
    (radial hr) 2
  rw [mul_pow] at h1
  have hs : exp (-r) * (1+r/2)^2 ≤ 1 := by
    have hb : 1+r/2 ≤ exp (r/2) := by linarith [Real.add_one_le_exp (r/2)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1+r/2) hb 2)
      (exp_pos (-r)).le
    rw [sq (exp _), ← exp_add, ← exp_add, show -r+(r/2+r/2)=0 by ring,exp_zero] at hh
    exact hh
  have h2 := mul_le_mul_of_nonneg_left
    (show 2*(1-cos b) ≤ b^2 by linarith [Real.one_sub_sq_div_two_le_cos (x:=b)])
    (mul_nonneg (exp_pos (-r)).le (sq_nonneg (1+r/2)))
  have h3 := mul_le_mul_of_nonneg_left hs (sq_nonneg b)
  linarith only [h1,h2,h3]

def tick (u : ℝ) (z : ℂ) : ℂ :=
  ⟨eccentricity u * exp (z.re-amplitude u) * sin z.im,
   eccentricity u * exp (z.re-amplitude u) * cos z.im⟩

def sector (u : ℝ) (z : ℂ) : Prop :=
  0 ≤ z.im ∧ z.im ≤ u ∧ 0 ≤ z.re ∧ cos u * z.re ≤ sin u * z.im

variable {u : ℝ} {z : ℂ}

theorem sector_step (hu : 0 < u) (hp : u < π/2) (hz : sector u z) :
    sector u (tick u z) := by
  obtain ⟨hb,hle,hx,hcone⟩ := hz
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hcb := Real.cos_pos_of_mem_Ioo (x:=z.im) ⟨by linarith,by linarith⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hsb := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have hq : 0 < eccentricity u := div_pos hu hc
  have hqc : eccentricity u * cos u = u := div_mul_cancel₀ u hc.ne'
  have hca : cos u * amplitude u = sin u * u := by
    unfold amplitude
    linear_combination sin u * hqc
  have eq : cos z.im = cos u * cos (u-z.im) + sin u * sin (u-z.im) := by
    rw [← cos_sub,sub_sub_cancel]
  have hbnd : cos z.im ≤ cos u * exp (amplitude u-z.re) := by
    calc
      _ ≤ cos u + sin u * (u-z.im) := by
        linarith only [eq, mul_le_mul_of_nonneg_left (cos_le_one (u-z.im)) hc.le,
          mul_le_mul_of_nonneg_left (sin_le (sub_nonneg.mpr hle)) hs.le]
      _ ≤ cos u * (amplitude u - z.re + 1) := by linarith only [hca,hcone]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hc.le
  have htrig := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith)
  rw [sin_sub] at htrig
  unfold sector tick
  simp only
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · calc
      _ ≤ eccentricity u * exp (z.re-amplitude u) * (cos u * exp (amplitude u-z.re)) :=
        mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = u := by
        rw [mul_mul_mul_comm, hqc, ← exp_add,sub_add_sub_cancel,sub_self,exp_zero,mul_one]
  · linarith only [mul_nonneg
      (show 0 ≤ eccentricity u * exp (z.re-amplitude u) by positivity) htrig]

def point (u : ℝ) : ℂ := ⟨amplitude u,u⟩

theorem loss (hu : 0 < u) (hp : u < π/2) (hz : sector u z) :
    sin u * ‖z-point u‖ ≤ amplitude u-z.re := by
  obtain ⟨hb,hle,hx,hcone⟩ := hz
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hqc : eccentricity u * cos u = u := div_mul_cancel₀ u hc.ne'
  have hca : cos u * amplitude u = sin u * u := by
    unfold amplitude
    linear_combination sin u * hqc
  have h0 : 0 ≤ sin u * (u-z.im) := mul_nonneg hs.le (sub_nonneg.mpr hle)
  have h1 : sin u * (u-z.im) ≤ cos u * (amplitude u-z.re) := by linarith only [hca,hcone]
  have h2 : 0 ≤ amplitude u-z.re := nonneg_of_mul_nonneg_right (h0.trans h1) hc
  apply le_of_sq_le_sq _ h2
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply, Complex.sub_re,Complex.sub_im]
  simp only [point]
  have hsq := pow_le_pow_left₀ h0 h1 2
  linarith only [hsq, congrArg (fun b => b*(amplitude u-z.re)^2) (sin_sq_add_cos_sq u)]

theorem stepIdentity (hc : cos u ≠ 0) (z : ℂ) :
    ‖tick u z - point u‖^2 = eccentricity u^2 *
    ((1-exp (-(amplitude u-z.re)))^2+2*exp (-(amplitude u-z.re))*(1-cos (u-z.im))) := by
  have hqc : eccentricity u * cos u = u := div_mul_cancel₀ u hc
  rw [Complex.sq_norm,Complex.normSq_apply, Complex.sub_re,Complex.sub_im]
  simp only [tick,point,neg_sub,cos_sub]
  rw [show eccentricity u * exp (z.re-amplitude u) * cos z.im - u =
      eccentricity u * exp (z.re-amplitude u) * cos z.im - eccentricity u * cos u by rw [hqc]]
  simp only [amplitude]
  linear_combination
    eccentricity u ^ 2 * exp (z.re - eccentricity u * sin u) ^ 2 * sin_sq_add_cos_sq z.im +
    eccentricity u ^ 2 * sin_sq_add_cos_sq u

/-- A parabolic gain at q=1, improving to a strict contraction below the fold. -/
theorem gain (hu : 0 < u) (hp : u < π/2) (hz : sector u z) :
    ‖tick u z - point u‖ * (1+sin u * ‖z-point u‖/2) ≤ eccentricity u * ‖z-point u‖ := by
  have h := loss hu hp hz
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hq : 0 < eccentricity u := div_pos hu hc
  have hr : 0 ≤ amplitude u-z.re := le_trans (by positivity) h
  apply le_trans (mul_le_mul_of_nonneg_left (show 1+sin u * ‖z-point u‖/2 ≤
       1+(amplitude u-z.re)/2 by linarith) (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,stepIdentity hc.ne',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [point]
  linarith only [angular hr (u-z.im)]

def track (u : ℝ) : ℕ → ℂ
  | 0 => 0
  | n+1 => tick u (track u n)

theorem in_sector (hu : 0 < u) (hp : u < π/2) (n : ℕ) : sector u (track u n) := by
  induction n with
  | zero => simp [sector,track,hu.le]
  | succ n ih => exact sector_step hu hp ih

theorem tick_exact (u : ℝ) (z : ℂ) :
    tick u z = parameter u * star (Complex.exp z) := by
  apply Complex.ext <;>
    simp only [tick,parameter,Complex.mul_re,Complex.mul_im, Complex.I_re,Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.exp_re,Complex.exp_im,height, Real.exp_sub,Real.exp_neg,div_eq_mul_inv] <;> ring

theorem physical (u : ℝ) (n : ℕ) : capOrbit (parameter u) n =
    (Complex.exp (track u n), star (Complex.exp (track u n))) := by
  induction n with
  | zero => simp [capOrbit, track]
  | succ n ih =>
    rw [capOrbit,ih,track,tick_exact]
    simp [step,parameter,← Complex.exp_conj]

theorem start (hc : cos u ≠ 0) (hq : 0 < eccentricity u) :
    ‖track u 0 - point u‖ = eccentricity u := by
  apply (sq_eq_sq₀ (norm_nonneg _) hq.le).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [point,track,amplitude]
  have hqc : eccentricity u * cos u = u := div_mul_cancel₀ u hc
  linear_combination eccentricity u ^2 * sin_sq_add_cos_sq u -
    (eccentricity u * cos u + u) * hqc

def denom (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => denom u n + sin u * eccentricity u ^ (n+1) / 2

theorem finite_bound (hu : 0 < u) (hp : u < π/2) (n : ℕ) :
    ‖track u n - point u‖ * denom u n ≤ eccentricity u ^ (n+1) := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hq : 0 < eccentricity u := div_pos hu hc
  induction n with
  | zero => simp [denom,start hc.ne' hq]
  | succ n ih =>
    have hd : 0 < denom u (n+1) := by
      suffices ∀ k, 0 < denom u k from this _
      intro k
      induction k with
      | zero => simp [denom]
      | succ k ihk => rw [denom]; positivity
    have hg := gain hu hp (in_sector hu hp n)
    rw [← track] at hg
    rw [pow_succ _ (n+1)]
    apply le_of_mul_le_mul_right _ (show 0 < 1+sin u * ‖track u n - point u‖/2 by positivity)
    have hi := mul_le_mul_of_nonneg_right hg hd.le
    rw [denom] at hi ⊢
    linarith only [hi, mul_le_mul_of_nonneg_left ih hq.le]

theorem algebraic_bound (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    ‖track u n - point u‖ ≤ 1/(1+sin u/2*n) := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hq : 0 < eccentricity u := div_pos hu hc
  have hq1 : eccentricity u ≤ 1 := (div_le_one hc).mpr hl
  have hden : (1+sin u/2*n)*eccentricity u^(n+1) ≤ denom u n := by
    induction n with
    | zero => simpa [denom] using hq1
    | succ n ih =>
      have hh := mul_le_mul_of_nonneg_left hq1 (show 0 ≤
          (1+sin u/2*n)*eccentricity u^(n+1) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hq1 (show 0 ≤
          sin u/2*eccentricity u^(n+1) by positivity)
      rw [denom, Nat.cast_succ,pow_succ _ (n+1)]
      linarith only [hh,h2,ih]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hq (n+1))
  rw [mul_assoc,one_mul]
  exact le_trans (mul_le_mul_of_nonneg_left hden (norm_nonneg _)) (finite_bound hu hp n)

theorem track_limit (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) :
    Tendsto (track u) atTop (𝓝 (point u)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have ht : Tendsto (fun n : ℕ => (1:ℝ)+sin u/2*n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (algebraic_bound hu hp hl)
      (by simp only [one_div]; exact ht.inv_tendsto_atTop)

theorem actual_cap (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) :
    Tendsto (capOrbit (parameter u)) atTop (𝓝 (phasePair u)) := by
  have he := (Complex.continuous_exp.tendsto _).comp (track_limit hu hp hl)
  have hh := he.prodMk_nhds he.star
  have heq : point u = upperLog u := by apply Complex.ext <;> simp [point,upperLog]
  have hcon : star (Complex.exp (point u)) = Complex.exp (lowerLog u) := by
    rw [Complex.star_def,← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp [point,lowerLog]
  rw [hcon,heq] at hh
  rw [show capOrbit (parameter u) = fun n => (Complex.exp (track u n),
    star (Complex.exp (track u n))) from funext (physical u)]
  exact hh

theorem cap_tip {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) :
    Tendsto (capOrbit (Complex.I * ↑(Real.exp (-sin d)))) atTop
      (𝓝 (phasePair d)) := by
  have h := actual_cap hd.1 hd.2 he.le
  rwa [parameter,(dottie_fixed_multiplier hd he).2.2] at h

#print axioms actual_cap
#print axioms finite_bound
#print axioms algebraic_bound
#print axioms cap_tip

open scoped Quaternion

/-! An ordered reading from the actual simultaneous paint, with its normalization. -/
def axisDir (b : ℝ) : ℍ := ⟨0,cos (2*b),0,-sin (2*b)⟩
def rot (b : ℝ) : ℍ := (√2/2 : ℝ) • (1+axisDir b)
def S (x y : ℂ) : ℝ := Complex.normSq x + Complex.normSq y

theorem cap_axis (l x b : ℝ) (p : ℂ) (hp : p = Complex.exp ⟨x,b⟩) :
    let U := Dottie.Paint.u (Complex.I * l) p (star p)
    let V := Dottie.Paint.v (Complex.I * l) p (star p)
    S U V = (l * exp x)^2 ∧
    Dottie.Paint.axis (Dottie.Paint.color U V) = S U V • axisDir b := by
  subst p
  have hu : Dottie.Paint.u (Complex.I * l) (Complex.exp ⟨x,b⟩) (star (Complex.exp ⟨x,b⟩)) =
      (↑(l * exp x * cos b) : ℂ) := by
    unfold Dottie.Paint.u
    rw [div_eq_iff (by simp)]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,-Complex.ofReal_mul]
    ring
  have hv : Dottie.Paint.v (Complex.I * l) (Complex.exp ⟨x,b⟩) (star (Complex.exp ⟨x,b⟩)) =
      (↑(l * exp x * sin b) : ℂ) := by
    unfold Dottie.Paint.v
    rw [div_eq_iff (by norm_num)]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,-Complex.ofReal_mul]
    ring
  dsimp only
  rw [hu,hv,Dottie.Paint.axis_coords]
  have hs : S (↑(l*exp x*cos b)) (↑(l*exp x*sin b)) = (l * exp x)^2 := by
    simp only [S,Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im]
    linear_combination (l*exp x)^2 * sin_sq_add_cos_sq b
  refine ⟨hs, ?_⟩
  rw [hs]
  apply Quaternion.ext <;>
    simp [axisDir,Complex.normSq_apply,cos_two_mul',sin_two_mul,-Complex.ofReal_mul,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem actual_paint (u : ℝ) (n : ℕ) :
    let p := capOrbit (parameter u) n
    let U := Dottie.Paint.u (parameter u) p.1 p.2
    let V := Dottie.Paint.v (parameter u) p.1 p.2
    S U V = (height u * exp (track u n).re)^2 ∧
    Dottie.Paint.axis (Dottie.Paint.color U V) = S U V • axisDir (track u n).im := by
  rw [physical]
  exact cap_axis (height u) (track u n).re (track u n).im (Complex.exp (track u n)) rfl

theorem unit_rot (b : ℝ) : ‖rot b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [rot,axisDir,Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,
    Quaternion.imK_smul]
  simp
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have ht := sin_sq_add_cos_sq (2*b)
  nlinarith [congrArg (fun t => t * (√2)^2) ht]

theorem trace_pair (b c : ℝ) : (rot b * rot c).re = sin (b-c)^2 := by
  rw [Quaternion.re_mul, Real.sin_sq_eq_half_sub, mul_sub, cos_sub]
  simp [rot,axisDir]
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (1-cos (2*b)*cos (2*c)-sin (2*b)*sin (2*c))/4 * h2

theorem rot_distance (b c : ℝ) : ‖rot b - rot c‖^2 = 2*sin (b-c)^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    Real.sin_sq_eq_half_sub,mul_sub 2 b c,cos_sub]
  simp [rot,axisDir]
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (√2)^2/4 * sin_sq_add_cos_sq (2*b) +
    (√2)^2/4 * sin_sq_add_cos_sq (2*c) +
    (1 - cos (2*b)*cos (2*c) - sin (2*b)*sin (2*c))/2 * h2

theorem repeat_error (b c : ℝ) : ‖rot b * rot c * (rot b * rot c) + 1‖ =
    2*sin (b-c)^2 := by
  let W := rot b * rot c
  have hW : ‖W‖ = 1 := by simp [W,norm_mul,unit_rot]
  have hi : W*star W = 1 := by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,hW]
    simp
  have hr : W * W + 1 = W * ↑(2 * W.re : ℝ) := by
    have ht : ((↑(2:ℝ)) : ℍ) = 2 := by norm_num
    rw [Quaternion.coe_mul,ht,← Quaternion.star_add_self,mul_add,hi,add_comm]
  change ‖W*W+1‖ = _
  rw [hr,norm_mul,hW,one_mul,Quaternion.norm_coe, Real.norm_eq_abs]
  simp only [W, trace_pair]
  exact abs_of_nonneg (by positivity)

theorem rot_lip (b c : ℝ) : ‖rot b-rot c‖ ≤ 2*|b-c| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [rot_distance]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=b-c)) 2
  rw [sq_abs] at h
  nlinarith [sq_nonneg |b-c|]

def block (a b c d : ℝ) : ℍ := (rot a * rot b) * (rot c * rot d)

/-- In a nearly alternating word the mismatch enters linearly and the oscillation quadratically. -/
theorem four (a b c d : ℝ) : ‖block a b c d + 1‖ ≤
    2*|c-a| + 2*|d-b| + 2*|a-b|^2 := by
  have h1 : ‖rot c * rot d - rot a * rot b‖ ≤ 2*|c-a|+2*|d-b| := by
    have hh := norm_add_le ((rot c-rot a)*rot d) (rot a*(rot d-rot b))
    rw [sub_mul, mul_sub,sub_add_sub_cancel] at hh
    have h3 : ‖rot c * rot d - rot a * rot d‖ = ‖rot c-rot a‖ := by
      rw [← sub_mul,norm_mul,unit_rot,mul_one]
    have h4 : ‖rot a * rot d - rot a * rot b‖ = ‖rot d-rot b‖ := by
      rw [← mul_sub,norm_mul,unit_rot,one_mul]
    rw [h3,h4] at hh
    exact hh.trans (add_le_add (rot_lip c a) (rot_lip d b))
  have he := norm_add_le (rot a * rot b * (rot c * rot d - rot a * rot b))
    (rot a * rot b * (rot a * rot b) + 1)
  rw [norm_mul, norm_mul (rot a), unit_rot,unit_rot,one_mul,one_mul, repeat_error,
    mul_sub,← add_assoc,sub_add_cancel] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=a-b)) 2
  rw [sq_abs] at hh
  exact he.trans (add_le_add h1 (mul_le_mul_of_nonneg_left hh (by norm_num)))

def D (u : ℝ) (n : ℕ) := ‖track u n - point u‖

theorem dstep (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    D u (n+1) ≤ eccentricity u * D u n ∧ D u (n+1) ≤ D u n ∧ D u n ≤ 1 := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hq1 : eccentricity u ≤ 1 := (div_le_one hc).mpr hl
  have hg : D u (n+1) * (1+sin u * D u n/2) ≤ eccentricity u * D u n :=
    gain hu hp (in_sector hu hp n)
  have h0 : 0 ≤ D u n := norm_nonneg _
  have h1 : 0 ≤ D u (n+1) := norm_nonneg _
  have h2 : D u (n+1) ≤ eccentricity u * D u n :=
    le_trans (le_mul_of_one_le_right h1 (by linarith [mul_nonneg hs.le h0])) hg
  refine ⟨h2,h2.trans (mul_le_of_le_one_left h0 hq1), (algebraic_bound hu hp hl n).trans ?_⟩
  exact div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))

theorem tick_point (u : ℝ) (hc : cos u ≠ 0) : tick u (point u) = point u := by
  have hqc : eccentricity u * cos u = u := div_mul_cancel₀ u hc
  apply Complex.ext <;> simp [tick,point,hqc,amplitude]

theorem norm_point (u : ℝ) (hc : cos u ≠ 0) (hq : 0 < eccentricity u) :
    ‖point u‖ = eccentricity u := by simpa [track] using start hc hq

theorem linear_error (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    ‖track u (n+1)-point u - point u * conj (track u n-point u)‖ ≤ D u n ^ 2 := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hq : 0 < eccentricity u := div_pos hu hc
  have hq1 : eccentricity u ≤ 1 := (div_le_one hc).mpr hl
  have hu0 := tick_exact u (point u)
  rw [tick_point u hc.ne'] at hu0
  have he : track u (n+1) = point u * Complex.exp (conj (track u n-point u)) := by
    rw [track,tick_exact,Complex.exp_conj, Complex.exp_sub, map_div₀]
    conv_rhs => lhs; rw [hu0]
    simp only [Complex.star_def]
    rw [mul_assoc,mul_div_cancel₀ _ (by simp)]
  have hh : ‖conj (track u n-point u)‖ ≤ 1 := by
    rw [Complex.norm_conj]
    exact (dstep hu hp hl n).2.2
  rw [he]
  have h := Complex.norm_exp_sub_one_sub_id_le hh
  rw [Complex.norm_conj] at h
  have h' := mul_le_mul_of_nonneg_left h (norm_nonneg (point u))
  rw [← norm_mul, mul_sub,mul_sub,mul_one] at h'
  exact h'.trans (mul_le_of_le_one_left (sq_nonneg _) ((norm_point u hc.ne' hq).le.trans hq1))

theorem two_step (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    ‖track u (n+2) - track u n‖ ≤ 2*(D u n)^2 + (1-eccentricity u^2)*D u n := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hq : 0 < eccentricity u := div_pos hu hc
  have hq1 : eccentricity u ≤ 1 := (div_le_one hc).mpr hl
  have pm := norm_point u hc.ne' hq
  have a := linear_error hu hp hl (n+1)
  have b := linear_error hu hp hl n
  have hdn := (dstep hu hp hl n).2.1
  have he : point u * conj (point u) = ↑(eccentricity u ^ 2) := by
    rw [Complex.mul_conj,← Complex.sq_norm, pm]
  let r := track u (n+1) - point u - point u * conj (track u n-point u)
  have hB : ‖point u * conj r‖ ≤ D u n ^ 2 := by
    rw [norm_mul,Complex.norm_conj,pm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq1).trans b
  have hE := norm_add_le (track u (n+2) - point u - point u * conj (track u (n+1)-point u))
      (point u * conj r)
  have hE' := hE.trans (add_le_add (a.trans (pow_le_pow_left₀ (norm_nonneg _) hdn 2)) hB)
  dsimp only [r] at hE'
  rw [map_sub _ (track u (n+1)-point u) _, map_mul, starRingEnd_self_apply,
    mul_sub (point u) (conj (track u (n+1)-point u)), ← mul_assoc, he,
    sub_add_sub_cancel] at hE'
  have hF : ‖(↑(eccentricity u ^ 2) - 1 : ℂ) * (track u n-point u)‖ =
      (1-eccentricity u^2)*D u n := by
    rw [norm_mul,← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (by nlinarith)]
    simp [D]
  have hG := norm_add_le (track u (n+2) - point u - ↑(eccentricity u ^ 2) * (track u n-point u))
    ((↑(eccentricity u ^ 2) - 1 : ℂ) * (track u n-point u))
  have hG' := hG.trans (add_le_add hE' hF.le)
  rw [sub_mul, one_mul,sub_add_sub_cancel, sub_sub_sub_cancel_right, ← two_mul] at hG'
  exact hG'

def dir (u : ℝ) (n : ℕ) := (track u n).im
def quad (u : ℝ) (n : ℕ) := block (dir u n) (dir u (n+1)) (dir u (n+2)) (dir u (n+3))

theorem quad_bound (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    ‖quad u n + 1‖ ≤ 16 * (D u n)^2 + 4 * (1-eccentricity u^2)*D u n := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hq : 0 < eccentricity u := div_pos hu hc
  have hq1 : eccentricity u ≤ 1 := (div_le_one hc).mpr hl
  have hdn := (dstep hu hp hl n).2.1
  have ha (m : ℕ) : |dir u (m+2) - dir u m| ≤
      2*(D u m)^2 + (1-eccentricity u^2)*D u m :=
    (Complex.abs_im_le_norm (track u (m+2) - track u m)).trans (two_step hu hp hl m)
  have hb : |dir u n - dir u (n+1)| ≤ 2 * D u n := by
    refine (Complex.abs_im_le_norm (track u n - track u (n+1))).trans ?_
    have ht := norm_sub_le (track u n - point u) (track u (n+1) - point u)
    rw [sub_sub_sub_cancel_right] at ht
    exact ht.trans (by rw [two_mul]; exact add_le_add le_rfl hdn)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h2 := pow_le_pow_left₀ (show 0 ≤ D u (n+1) from norm_nonneg _) hdn 2
  have h3 := mul_le_mul_of_nonneg_left hdn (show 0 ≤ 1-eccentricity u^2 by nlinarith)
  unfold quad
  apply (four _ _ _ _).trans
  linarith only [ha n, ha (n+1), h1,h2,h3]

def cost (u : ℝ) := 24 + 32/sin u

theorem paid (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    ‖quad u n + 1‖ ≤ cost u * (D u n-D u (n+1)) := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hq : 0 < eccentricity u := div_pos hu hc
  have hq1 : eccentricity u ≤ 1 := (div_le_one hc).mpr hl
  have hg : D u (n+1) * (1+sin u * D u n/2) ≤ eccentricity u * D u n :=
    gain hu hp (in_sector hu hp n)
  obtain ⟨h1,h2,h3⟩ := dstep hu hp hl n
  have h0 : 0 ≤ D u n := norm_nonneg _
  have h4 : D u n ^ 2 ≤ (1+2/sin u) * (D u n - D u (n+1)) := by
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hs.ne']
    have hh := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (sub_nonneg.mpr h2) h3) hs.le
    linarith only [hh,hg,mul_le_of_le_one_left h0 hq1]
  have h5 : (1-eccentricity u^2)*D u n ≤ 2*(D u n - D u (n+1)) := by
    linarith only [h1, mul_nonneg (sq_nonneg (1-eccentricity u)) h0]
  apply (quad_bound hu hp hl n).trans
  unfold cost
  rw [show (32:ℝ)/sin u = 16 * (2/sin u) by ring]
  linarith only [h4,h5]

/-- Left-to-right product, renormalized by one central minus per four rotations. -/
def integrate (u : ℝ) : ℕ → ℍ
  | 0 => 1
  | k+1 => integrate u k * (-quad u (4*k))

theorem unit_integral (u : ℝ) (k : ℕ) : ‖integrate u k‖ = 1 := by
  induction k with
  | zero => simp [integrate]
  | succ k ih => simp [integrate,quad,block,norm_mul,unit_rot,ih]

theorem path_bound (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n m : ℕ) (h : n ≤ m) :
    dist (integrate u n) (integrate u m) ≤ cost u * (D u (4*n)-D u (4*m)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hc : 0 ≤ cost u := by unfold cost; positivity
  have hm : Antitone (D u) := antitone_nat_of_succ_le (fun k => (dstep hu hp hl k).2.1)
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    apply (dist_triangle _ (integrate u m) _).trans
    have he : dist (integrate u m) (integrate u (m+1)) = ‖quad u (4*m)+1‖ := by
      rw [dist_eq_norm, integrate,mul_neg,sub_neg_eq_add,add_comm,
          ← mul_add_one, norm_mul,unit_integral,one_mul]
    rw [he]
    have ha := mul_le_mul_of_nonneg_left (hm (show 4*m+1 ≤ 4*(m+1) by omega)) hc
    linarith only [ih, paid hu hp hl (4*m),ha]

theorem integrated_cap (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) :
    ∃ W : ℍ, ‖W‖ = 1 ∧ Tendsto (integrate u) atTop (𝓝 W) ∧
       ∀ k : ℕ, dist (integrate u k) W ≤ cost u * D u (4*k) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hc : 0 ≤ cost u := by unfold cost; positivity
  have hb (n m : ℕ) (h : n ≤ m) : dist (integrate u n) (integrate u m) ≤ cost u * D u (4*n) :=
    (path_bound hu hp hl n m h).trans (mul_le_mul_of_nonneg_left
       (sub_le_self _ (show 0 ≤ D u (4*m) from norm_nonneg _)) hc)
  have ht : Tendsto (D u) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (track_limit hu hp hl)
  have hf : Tendsto (fun n : ℕ => 4*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun k => by change k ≤ 4*k; omega) tendsto_id
  have h0 : Tendsto (fun n : ℕ => cost u * D u (4*n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (ht.comp hf).const_mul (cost u)
  obtain ⟨W,hW⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ hb h0)
  have hw1 : ‖W‖ = 1 := tendsto_nhds_unique hW.norm
    (by simp only [unit_integral]; exact tendsto_const_nhds)
  refine ⟨W,hw1,hW,fun k => ?_⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hW) (eventually_atTop.2 ⟨k,hb k⟩)

#print axioms actual_paint
#print axioms trace_pair
#print axioms four
#print axioms repeat_error
#print axioms two_step
#print axioms quad_bound
#print axioms integrated_cap

def raw (u : ℝ) : ℕ → ℍ
  | 0 => 1
  | n+1 => raw u n * rot (dir u n)

theorem unit_raw (u : ℝ) (n : ℕ) : ‖raw u n‖ = 1 := by
  induction n with
  | zero => simp [raw]
  | succ k ih => simp [raw,norm_mul,unit_rot,ih]

theorem prefix_word (u : ℝ) (k : ℕ) : integrate u k = (-1:ℍ)^k * raw u (4*k) := by
  induction k with
  | zero => simp [integrate,raw]
  | succ k ih =>
    rw [integrate,ih,Nat.mul_succ, pow_succ]
    simp only [raw,quad,block,mul_neg,neg_mul,mul_one,mul_assoc]

theorem increment_recovers (u : ℝ) (n : ℕ) :
    star (raw u n) * raw u (n+1) = rot (dir u n) := by
  rw [raw,← mul_assoc,Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,
      unit_raw]
  simp

theorem tip_block {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    ‖quad d n + 1‖ ≤ 16 * (1/(1+sin d/2*n))^2 := by
  have hq : eccentricity d = 1 := by unfold eccentricity; rw [← he, div_self hd.1.ne']
  have ha := quad_bound hd.1 hd.2 he.le n
  rw [hq] at ha
  have h2 := pow_le_pow_left₀ (show 0 ≤ D d n from norm_nonneg _)
    (algebraic_bound hd.1 hd.2 he.le n) 2
  linarith only [ha,h2]

#print axioms prefix_word
#print axioms increment_recovers
#print axioms tip_block
end Cap

end

noncomputable section
namespace CaptureDisk
open Real Filter Topology SuperZeta.Reciprocal

variable {L L₀ : ℂ} {B r R q : ℝ}

theorem exp_lip {w z : ℂ} (hw : ‖Complex.exp w‖ ≤ R) (hz : ‖Complex.exp z‖ ≤ R) :
    ‖Complex.exp w-Complex.exp z‖ ≤ R*‖w-z‖ := by
  rw [Complex.norm_exp] at hw hz
  have hb : exp (max w.re z.re) ≤ R := by
    rcases le_total w.re z.re with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  apply (convex_halfSpace_re_le (max w.re z.re)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (Complex.hasDerivAt_exp t).differentiableAt) _
    (show z.re ≤ max w.re z.re from le_max_right _ _)
    (show w.re ≤ max w.re z.re from le_max_left _ _)
  intro t ht
  rw [Complex.deriv_exp,Complex.norm_exp]
  exact (Real.exp_le_exp.mpr ht).trans hb

theorem within {p b : ℂ × ℂ} (hp : ‖step L p‖ ≤ R) (hb : ‖step L b‖ ≤ R) :
    ‖step L p - step L b‖ ≤ R * ‖L‖ * ‖p-b‖ := by
  rw [Prod.norm_def, max_le_iff] at hp hb
  simp only [step] at hp hb
  rw [Prod.norm_def,max_le_iff,mul_assoc,Prod.norm_def (p-b)]
  simp only [step,Prod.fst_sub,Prod.snd_sub]
  have hr : 0 ≤ R := le_trans (norm_nonneg _) hp.1
  constructor
  · apply (exp_lip hp.1 hb.1).trans
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_max_right _ _) (norm_nonneg L)) hr
  · apply (exp_lip hp.2 hb.2).trans
    rw [← mul_sub,norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_max_left _ _) (norm_nonneg L)) hr

def Captured (L : ℂ) (R : ℝ) : Prop :=
  ∃ p : ℂ × ℂ, step L p = p ∧ ‖p‖ ≤ R ∧
    Tendsto (capOrbit L) atTop (𝓝 p) ∧
    ‖deriv (scalarReturn L) p.1‖ ≤ (R * ‖L‖)^2 ∧
    (∀ n : ℕ, dist (capOrbit L n) p ≤
       dist (capOrbit L 0) (capOrbit L 1) * (R * ‖L‖)^n / (1-R*‖L‖)) ∧
    ∀ b, step L b = b → ‖b‖ ≤ R → b = p

theorem bounded_cap (h : ∀ n, ‖capOrbit L n‖ ≤ R) (hk : R*‖L‖ < 1) :
    Captured L R := by
  have hr := le_trans (norm_nonneg _) (h 0)
  have ht (n : ℕ) : dist (capOrbit L n) (capOrbit L (n+1)) ≤
      dist (capOrbit L 0) (capOrbit L 1) * (R*‖L‖)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [dist_eq_norm]
      refine (within (p:=capOrbit L n) (b:=capOrbit L (n+1)) (L:=L) (R:=R) (h (n+1)) (h (n+2))).trans ?_
      rw [← dist_eq_norm,pow_succ,← mul_assoc,mul_comm (R*‖L‖)]
      exact mul_le_mul_of_nonneg_right ih (by positivity)
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hk ht)
  have hf : step L p = p := by
    have hc : Continuous (step L) := by unfold step; fun_prop
    have h1 := (hc.tendsto p).comp hp
    have h2 := hp.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hn : ‖p‖ ≤ R := le_of_tendsto hp.norm (Eventually.of_forall h)
  refine ⟨p,hf,hn,hp,?_,dist_le_of_le_geometric_of_tendsto _ _ hk ht hp,?_⟩
  · rw [(fixed_return_multiplier (L:=L) (P:=p.1) (M:=p.2) hf).2]
    simp only [lifts,norm_mul,norm_neg]
    rw [Prod.norm_def, max_le_iff] at hn
    rw [sq,mul_comm R]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn.2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hn.1 (norm_nonneg _)) (by positivity) (by positivity)
  · intro b hb hbr
    have hh := within (L:=L) (p:=b) (b:=p) (hb.symm ▸ hbr : ‖step L b‖ ≤ R)
      (hf.symm ▸ hn : ‖step L p‖ ≤ R)
    rw [hb,hf] at hh
    by_contra hne
    exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hne) hk).not_ge hh

theorem displace {z w : ℂ} (hw : ‖Complex.exp w‖ ≤ B) (hzw : ‖z-w‖ ≤ r) :
    ‖Complex.exp z - Complex.exp w‖ ≤ B*(exp r-1) := by
  have h0 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (z-w) 1
  simp only [Finset.range_one,Finset.sum_singleton, pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one] at h0
  have h1 := mul_le_mul hw (h0.trans (sub_le_sub_right (exp_le_exp.mpr hzw) 1))
      (norm_nonneg _) ((norm_nonneg _).trans hw)
  rw [← norm_mul,mul_sub,mul_one, ← Complex.exp_add,add_sub_cancel] at h1
  exact h1

theorem shift_coord {x z : ℂ} (hz : ‖z‖ ≤ B) (hd : ‖x-z‖ ≤ B*(exp r-1))
    (hg : ‖L‖*(B*(exp r-1))+‖L-L₀‖*B ≤ r) : ‖L*x-L₀*z‖ ≤ r := by
  have hh := norm_add_le (L*(x-z)) ((L-L₀)*z)
  rw [norm_mul, norm_mul, mul_sub, sub_mul,sub_add_sub_cancel] at hh
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))).trans hg)

theorem shadow (h : ∀ n, ‖capOrbit L₀ n‖ ≤ B) (hr : 0 ≤ r)
    (hg : ‖L‖*(B*(exp r-1))+‖L-L₀‖*B ≤ r) (n : ℕ) :
    ‖capOrbit L n - capOrbit L₀ n‖ ≤ B*(exp r-1) := by
  induction n with
  | zero =>
    have hb := le_trans (norm_nonneg _) (h 0)
    simp only [capOrbit,sub_self,norm_zero]
    exact mul_nonneg hb (sub_nonneg.mpr (one_le_exp_iff.mpr hr))
  | succ n ih =>
    have ha := h n
    have hh := h (n+1)
    rw [Prod.norm_def,max_le_iff] at ha ih hh ⊢
    rw [capOrbit,capOrbit]
    refine ⟨displace (w:=L₀*(capOrbit L₀ n).2) (z:=L*(capOrbit L n).2)
      hh.1 (shift_coord ha.2 ih.2 hg), ?_⟩
    apply displace (w:= -L₀*(capOrbit L₀ n).1) (z:= -L*(capOrbit L n).1) hh.2
    have h1 := shift_coord ha.1 (x:=(capOrbit L n).1) ih.1 hg
    rw [neg_mul,neg_mul,neg_sub_neg,norm_sub_rev]
    exact h1

/-- A single test using an already certified reference cap. -/
theorem transfer (h : ∀ n, ‖capOrbit L₀ n‖ ≤ B) (hr : 0 ≤ r)
    (hg : ‖L‖*(B*(exp r-1))+‖L-L₀‖*B ≤ r)
    (hk : B*exp r*‖L‖ < 1) : Captured L (B*exp r) := by
  apply bounded_cap _ hk
  intro n
  linarith only [norm_sub_norm_le (capOrbit L n) (capOrbit L₀ n),shadow h hr hg n,h n]

theorem disk_bounds (h : ∀ n, ‖capOrbit L₀ n‖ ≤ B) (he : B*‖L₀‖ = q)
    (hq : q < 1) (hd : B*‖L-L₀‖ < exp (q-1)-q) :
    (∀ n, ‖capOrbit L n‖ ≤ B*exp (1-q)) ∧ B*exp (1-q)*‖L‖ < 1 := by
  have hb := le_trans (norm_nonneg _) (h 0)
  have hh : B*(‖L₀‖+‖L-L₀‖)*exp (1-q) < 1 := by
    have ht := mul_lt_mul_of_pos_right
      (show B*(‖L₀‖+‖L-L₀‖) < exp (q-1) by linarith only [he,hd]) (exp_pos (1-q))
    rwa [← exp_add,sub_add_sub_cancel,sub_self,exp_zero] at ht
  have ht := norm_sub_norm_le L L₀
  have hn : ‖L‖ ≤ ‖L₀‖+‖L-L₀‖ := by linarith
  have hr : 0 ≤ 1-q := by linarith
  have h1 := sub_nonneg.mpr (one_le_exp_iff.mpr hr)
  constructor
  · intro n
    have h2 := mul_le_mul_of_nonneg_right hn (mul_nonneg hb h1)
    have hg : ‖L‖*(B*(exp (1-q)-1))+‖L-L₀‖*B ≤ 1-q := by linarith only [hh,he,h2]
    linarith only [norm_sub_norm_le (capOrbit L n) (capOrbit L₀ n),shadow h hr hg n,h n]
  · have h2 := mul_le_mul_of_nonneg_left hn (mul_nonneg hb (exp_pos (1-q)).le)
    linarith only [hh,h2]

theorem disk (h : ∀ n, ‖capOrbit L₀ n‖ ≤ B) (he : B*‖L₀‖ = q)
    (hq : q < 1) (hd : B*‖L-L₀‖ < exp (q-1)-q) : Captured L (B*exp (1-q)) := by
  obtain ⟨ha,hb⟩ := disk_bounds h he hq hd
  exact bounded_cap ha hb

theorem positive_width (hq : q < 1) : 0 < exp (q-1)-q := by
  linarith [Real.add_one_lt_exp (x:=q-1) (by linarith)]

#print axioms bounded_cap
#print axioms transfer
#print axioms disk

open scoped Quaternion
open Dottie.Paint

def light (p : ℂ × ℂ) : ℝ := Complex.normSq p.1 + Complex.normSq p.2
def stokes (p : ℂ × ℂ) : ℍ :=
  ⟨0, 2*(p.1*star p.2).re, Complex.normSq p.1 - Complex.normSq p.2, -2*(p.1*star p.2).im⟩
def shade (p : ℂ × ℂ) : ℍ := (light p)⁻¹ • stokes p
def ray (p : ℂ × ℂ) : ℍ := (√2/2:ℝ) • (1+shade p)
def read (N : ℍ) : ℂ := ((N.imI:ℂ) - Complex.I * (N.imK:ℂ)) / (1 - (N.imJ:ℂ))

theorem link (L : ℂ) (p : ℂ × ℂ) :
    let U := u L p.1 p.2
    let V := v L p.1 p.2
    axis (color U V) = (Complex.normSq L/2) • stokes p ∧
    Complex.normSq U + Complex.normSq V = Complex.normSq L/2 * light p := by
  dsimp only
  rw [axis_coords]
  constructor
  · apply Quaternion.ext <;> simp [stokes,u,v,Complex.normSq_apply,Complex.mul_re,
      Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  · simp [u,v,light,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring

theorem light_pos {p : ℂ × ℂ} (hp : p.2 ≠ 0) : 0 < light p :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hp)

theorem state_ratio {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    read (shade p) = p.1/p.2 := by
  have hs := light_pos hp
  have hq := Complex.normSq_pos.mpr hp
  have hx : (1:ℂ) - ↑(shade p).imJ ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
    simp only [shade,Quaternion.imJ_smul,stokes,smul_eq_mul]
    rw [← div_eq_inv_mul,sub_ne_zero]
    intro h
    have he := (eq_div_iff hs.ne').mp h
    unfold light at he
    linarith
  unfold read
  rw [div_eq_div_iff hx hp]
  apply Complex.ext <;>
    simp only [shade, stokes,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
      smul_eq_mul, Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] <;>
    field_simp [hs.ne'] <;> simp only [light,Complex.normSq_apply] <;> ring

theorem next_ratio (L : ℂ) (p : ℂ × ℂ) :
    read (shade (step L p)) = Complex.exp (L*(p.1+p.2)) := by
  rw [state_ratio (show (step L p).2 ≠ 0 from Complex.exp_ne_zero _)]
  simp only [step,← Complex.exp_sub]
  congr 1
  ring

theorem unwrapped {p : ℂ × ℂ} (h : ‖L‖ * ‖p‖ ≤ 1) :
    Complex.log (read (shade (step L p))) = L*(p.1+p.2) := by
  have hh := mul_le_mul_of_nonneg_left
    ((norm_add_le p.1 p.2).trans (add_le_add (norm_fst_le p) (norm_snd_le p))) (norm_nonneg L)
  have hb := Complex.abs_im_le_norm (L*(p.1+p.2))
  rw [norm_mul] at hb
  rw [next_ratio]
  apply Complex.log_exp <;> linarith [Real.pi_gt_three,(abs_le.mp (hb.trans hh)).1,
    (abs_le.mp (hb.trans hh)).2]

theorem next_not_opposite {p : ℂ × ℂ} (h : ‖L‖ * ‖p‖ ≤ 1) :
    (step L p).1 + (step L p).2 ≠ 0 := by
  have ha := unwrapped h
  rw [state_ratio (show (step L p).2 ≠ 0 from Complex.exp_ne_zero _)] at ha
  intro he
  have ht : (step L p).1 = -(step L p).2 := eq_neg_of_add_eq_zero_left he
  rw [ht,neg_div,div_self (show (step L p).2 ≠ 0 from Complex.exp_ne_zero _),Complex.log_neg_one] at ha
  have hn := congrArg norm ha
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hn
  have hh := mul_le_mul_of_nonneg_left
    ((norm_add_le p.1 p.2).trans (add_le_add (norm_fst_le p) (norm_snd_le p))) (norm_nonneg L)
  linarith [Real.pi_gt_three]

def decode (L : ℂ) (A B : ℍ) : ℂ × ℂ :=
  let y := Complex.log (read B) / (L*(1+read A))
  (read A * y,y)

theorem decode_two {p : ℂ × ℂ} (hl : L ≠ 0) (hp : p.2 ≠ 0)
    (hs : p.1+p.2 ≠ 0) (h : ‖L‖ * ‖p‖ ≤ 1) :
    decode L (shade p) (shade (step L p)) = p := by
  unfold decode
  rw [unwrapped h, state_ratio hp]
  have h1 : 1+p.1/p.2 ≠ 0 := by
    rw [← div_self hp,← add_div,add_comm]
    exact div_ne_zero hs hp
  have hc : L*(p.1+p.2)/(L*(1+p.1/p.2)) = p.2 := by
    rw [div_eq_iff (mul_ne_zero hl h1)]
    field_simp
    ring
  rw [hc]
  exact Prod.ext (div_mul_cancel₀ _ hp) rfl

theorem powered {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    (shade p).imI^2 + (shade p).imJ^2 + (shade p).imK^2 = 1 := by
  have h := light_pos hp
  simp only [shade,stokes,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
    smul_eq_mul]
  field_simp [h.ne']
  simp only [light,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem unit_ray {p : ℂ × ℂ} (hp : p.2 ≠ 0) : ‖ray p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h0 : (shade p).re = 0 := by simp [shade,stokes]
  simp [ray,h0]
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h := powered hp
  linear_combination (√2)^2/4*h + 1/2*h2

def word (L : ℂ) : ℕ → ℍ
  | 0 => 1
  | n+1 => word L n * ray (capOrbit L n)

theorem cap_nonzero (L : ℂ) (n : ℕ) : (capOrbit L n).2 ≠ 0 := by
  cases n with
  | zero => simp [capOrbit]
  | succ n => exact Complex.exp_ne_zero _

theorem word_unit (L : ℂ) (n : ℕ) : ‖word L n‖ = 1 := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word,norm_mul,ih,one_mul,unit_ray (cap_nonzero _ _)]

def expose (A B : ℍ) := √2 • (star A * B) - 1

theorem expose_axis (L : ℂ) (n : ℕ) :
    expose (word L n) (word L (n+1)) = shade (capOrbit L n) := by
  unfold expose
  rw [word, ← mul_assoc,Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,word_unit]
  have ht : √2 * (√2/2) = 1 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [mul_one,Quaternion.coe_one,one_mul,ray,smul_smul,ht,one_smul,add_sub_cancel_left]

theorem from_product (hl : L ≠ 0) (hn : ∀ k, ‖L‖ * ‖capOrbit L k‖ ≤ 1) (n : ℕ) :
    decode L (expose (word L n) (word L (n+1)))
      (expose (word L (n+1)) (word L (n+2))) = capOrbit L n := by
  rw [expose_axis, expose_axis L (n+1)]
  have hs : (capOrbit L n).1 + (capOrbit L n).2 ≠ 0 := by
    cases n with
    | zero => norm_num [capOrbit]
    | succ k => exact next_not_opposite (hn k)
  exact decode_two hl (cap_nonzero _ _) hs (hn n)

#print axioms link
#print axioms unwrapped
#print axioms from_product

end CaptureDisk
namespace Cap
open Real Filter Topology SuperZeta.Dottie SuperZeta.Reciprocal CaptureDisk
open scoped Quaternion ComplexConjugate
variable {u : ℝ} {L : ℂ}

theorem cap_envelope (hu : 0 < u) (hp : u < π/2) (n : ℕ) :
    ‖capOrbit (parameter u) n‖ ≤ exp (amplitude u) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hh := loss hu hp (in_sector hu hp n)
  have hz := mul_nonneg hs.le (norm_nonneg (track u n - point u))
  rw [physical, Prod.norm_mk, norm_star, max_self,Complex.norm_exp]
  exact exp_le_exp.mpr (by linarith)

theorem cap_scale (hu : 0 < u) (hp : u < π/2) :
    exp (amplitude u) * ‖parameter u‖ = eccentricity u := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hq : 0 < eccentricity u := div_pos hu hc
  rw [parameter,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    height,abs_of_pos (by positivity),mul_left_comm, ← exp_add,add_neg_cancel,exp_zero,mul_one]

/-- A nonzero open disk of actual cap selection at every subcritical u. -/
theorem complex_disk (hu : 0 < u) (hp : u < π/2) (hl : u < cos u)
    (hd : exp (amplitude u) * ‖L-parameter u‖ < exp (eccentricity u-1)-eccentricity u) :
    Captured L (exp (amplitude u) * exp (1-eccentricity u)) := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  exact disk (cap_envelope hu hp) (cap_scale hu hp) ((div_lt_one hc).mpr hl) hd

theorem center_reconstruction (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    let L := parameter u
    decode L (expose (word L n) (word L (n+1)))
      (expose (word L (n+1)) (word L (n+2))) = capOrbit L n := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have he := cap_scale hu hp
  have hq : 0 < eccentricity u := div_pos hu hc
  have hn : parameter u ≠ 0 := by
    intro h
    rw [h,norm_zero,mul_zero] at he
    exact hq.ne he
  apply from_product hn
  intro k
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right (cap_envelope hu hp k) (norm_nonneg _)).trans
  rw [he]
  exact (div_le_one hc).mpr hl

theorem shade_center (x b : ℝ) : shade (Complex.exp ⟨x,b⟩,star (Complex.exp ⟨x,b⟩)) = axisDir b := by
  let p : ℂ × ℂ := (Complex.exp ⟨x,b⟩,star (Complex.exp ⟨x,b⟩))
  have h1 := cap_axis 1 x b _ rfl
  have h2 := link (Complex.I * (1:ℝ)) p
  dsimp only [p] at h2
  have h3 := h1.2.symm.trans h2.1
  have h4 := h2.2
  change S _ _ • axisDir b = _ at h3
  change S _ _ = _ at h4
  rw [h4, mul_smul] at h3
  have h5 : light p • axisDir b = stokes p := by
    apply smul_right_injective ℍ (show Complex.normSq (Complex.I * (1:ℝ))/2 ≠ 0 by simp)
    exact h3
  have h0 := light_pos (p:=p) (show p.2 ≠ 0 by simp [p])
  change (light p)⁻¹ • stokes p = _
  rw [← h5,inv_smul_smul₀ h0.ne']

theorem word_is_raw (u : ℝ) (n : ℕ) : word (parameter u) n = raw u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,raw,ih,physical]
    have he : shade (Complex.exp (track u n),star (Complex.exp (track u n))) =
        axisDir (track u n).im := shade_center _ _
    unfold ray
    rw [he]
    rfl

/-- The inverse logarithm recovers the other direction of the error bound. -/
theorem exp_lower {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w‖ ≤ ‖Complex.exp w - 1‖ * (1+‖w‖) := by
  rcases lt_or_ge ‖Complex.exp w-1‖ 1 with h | h
  · have hl := Complex.norm_log_sub_logTaylor_le 0 h
    have hb := (Complex.abs_im_le_norm w).trans hw
    have hh : Complex.log (Complex.exp w) = w :=
      Complex.log_exp (by linarith [(abs_le.mp hb).1,Real.pi_gt_three])
        (by linarith [(abs_le.mp hb).2,Real.pi_gt_three])
    simp only [Complex.logTaylor, zero_add,Finset.range_one,Finset.sum_singleton,
      Nat.cast_zero,div_zero,sub_zero,add_sub_cancel,hh,pow_one,div_one,
      ← div_eq_mul_inv] at hl
    have h1 := (le_div_iff₀ (sub_pos.mpr h)).mp hl
    linarith only [h1]
  · exact le_trans (by linarith : ‖w‖ ≤ 1+‖w‖)
      (le_mul_of_one_le_left (by positivity) h)

theorem reverse_gain (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    eccentricity u * D u n ≤ D u (n+1) * (1+D u n) := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hq : 0 < eccentricity u := div_pos hu hc
  have hu0 := tick_exact u (point u)
  rw [tick_point u hc.ne'] at hu0
  have he : track u (n+1) = point u * Complex.exp (conj (track u n-point u)) := by
    rw [track,tick_exact,Complex.exp_conj, Complex.exp_sub, map_div₀]
    conv_rhs => lhs; rw [hu0]
    simp only [Complex.star_def]
    rw [mul_assoc,mul_div_cancel₀ _ (by simp)]
  have hh : ‖conj (track u n-point u)‖ ≤ 1 := by
    rw [Complex.norm_conj]
    exact (dstep hu hp hl n).2.2
  have h := mul_le_mul_of_nonneg_left (exp_lower hh) hq.le
  rw [Complex.norm_conj,← mul_assoc, ← norm_point u hc.ne' hq, ← norm_mul (point u) (Complex.exp (conj (track u n-point u)) - 1), mul_sub, mul_one,
    ← he, norm_point u hc.ne' hq] at h
  exact h

def lowerDen (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => lowerDen u n + eccentricity u ^ (n+1)

theorem lower_bound (hu : 0 < u) (hp : u < π/2) (hl : u ≤ cos u) (n : ℕ) :
    eccentricity u^(n+1) ≤ D u n * lowerDen u n := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  have hq : 0 < eccentricity u := div_pos hu hc
  have hb (k : ℕ) : 0 < lowerDen u k := by
    induction k with
    | zero => simp [lowerDen]
    | succ k ih => rw [lowerDen]; positivity
  induction n with
  | zero => simp [D,lowerDen,start hc.ne' hq]
  | succ n ih =>
    have hg := reverse_gain hu hp hl n
    have ht := mul_le_mul_of_nonneg_right hg (hb (n+1)).le
    apply le_of_mul_le_mul_right _ (show 0 < 1+D u n from
      add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))
    rw [lowerDen] at ht ⊢
    rw [pow_succ _ (n+1)]
    linarith only [ht,mul_le_mul_of_nonneg_left ih hq.le]

theorem tip_match {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    1/(1+(n:ℝ)) ≤ D d n ∧ D d n ≤ 1/(1+sin d/2*n) := by
  have hq : eccentricity d = 1 := by unfold eccentricity; rw [← he, div_self hd.1.ne']
  have ht : lowerDen d n = 1+n := by
    induction n with
    | zero => simp [lowerDen]
    | succ n ih => rw [lowerDen,ih,hq,one_pow,Nat.cast_succ]; ring
  have h := lower_bound hd.1 hd.2 he.le n
  rw [ht,hq,one_pow] at h
  exact ⟨(div_le_iff₀ (by positivity)).mpr h,algebraic_bound hd.1 hd.2 he.le n⟩

#print axioms complex_disk
#print axioms center_reconstruction
#print axioms word_is_raw
#print axioms reverse_gain
#print axioms lower_bound
#print axioms tip_match

end Cap
end

noncomputable section
namespace Cap
open Real Filter Topology SuperZeta.Dottie SuperZeta.Reciprocal CaptureDisk
open scoped Quaternion ComplexConjugate

theorem physical_distance {u : ℝ} (hc : cos u ≠ 0) (n : ℕ) :
    D u (n+1) = ‖parameter u‖ * ‖capOrbit (parameter u) n - phasePair u‖ := by
  have heq : point u = upperLog u := by apply Complex.ext <;> simp [point,upperLog]
  have hcon : star (Complex.exp (point u)) = Complex.exp (lowerLog u) := by
    rw [Complex.star_def,← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp [point,lowerLog]
  have ht : phasePair u = (Complex.exp (point u), star (Complex.exp (point u))) := by
    rw [hcon,heq]; rfl
  have hu0 := tick_exact u (point u)
  rw [tick_point u hc] at hu0
  unfold D
  rw [track, tick_exact,physical,ht, Prod.norm_def]
  conv_lhs => arg 1; rhs; rw [hu0]
  simp only [Prod.fst_sub,Prod.snd_sub,← star_sub,← mul_sub, norm_mul,norm_star,max_self]

theorem actual_tip_bounds {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    let L := Complex.I * ↑(Real.exp (-sin d))
    exp (sin d)/(n+2) ≤ ‖capOrbit L n-phasePair d‖ ∧
    ‖capOrbit L n-phasePair d‖ ≤ exp (sin d)/(1+sin d/2*(n+1)) := by
  have hq : eccentricity d = 1 := by unfold eccentricity; rw [← he, div_self hd.1.ne']
  have heq : exp (sin d) * D d (n+1) = ‖capOrbit (parameter d) n-phasePair d‖ := by
    have hh := cap_scale hd.1 hd.2
    rw [amplitude,hq,one_mul] at hh
    rw [physical_distance (show cos d ≠ 0 from he ▸ hd.1.ne'),← mul_assoc,hh,one_mul]
  have hh := tip_match hd he (n+1)
  have h1 := mul_le_mul_of_nonneg_left hh.1 (exp_pos (sin d)).le
  have h2 := mul_le_mul_of_nonneg_left hh.2 (exp_pos (sin d)).le
  rw [heq,Nat.cast_succ, show (1:ℝ)+(n+1)=n+2 by ring, ← mul_div_assoc,mul_one] at h1
  rw [heq,Nat.cast_succ, ← mul_div_assoc,mul_one] at h2
  have hr := And.intro h1 h2
  rw [parameter,(dottie_fixed_multiplier hd he).2.2] at hr
  exact hr
#print axioms actual_tip_bounds
end Cap
end

/-! Finite sufficient test on the actual marked trajectory. The two errors cross at
    each step, just as in the paired map. -/
noncomputable section
namespace PaintedReturn
open Real Filter Topology SuperZeta.Reciprocal CaptureDisk
open scoped NNReal
abbrev State := ℂ × ℂ
def side (p : State) (i : Bool) : ℂ := if i then p.1 else p.2
def speed (L : ℂ) (i : Bool) : ℂ := if i then L else -L

theorem side_step (L : ℂ) (p : State) (i : Bool) :
    side (step L p) i = Complex.exp (speed L i * side p (!i)) := by cases i <;> rfl

theorem speed_abs (L : ℂ) (i : Bool) : ‖speed L i‖ = ‖L‖ := by
  cases i <;> simp [speed]

theorem side_le (x y : State) (i : Bool) : ‖side x i - side y i‖ ≤ dist x y := by
  rw [dist_eq_norm]
  cases i
  · exact norm_snd_le (x-y)
  · exact norm_fst_le (x-y)

theorem combine {x y : State} {c : ℝ} (h : ∀ i, ‖side x i - side y i‖ ≤ c) :
    dist x y ≤ c := by
  rw [dist_eq_norm,Prod.norm_def]
  exact max_le (h true) (h false)

/-- Each squared amplitude in the derivative is a signed component of unnormalized paint. -/
theorem paint_speed (L : ℂ) (p : State) (i : Bool) :
    let U := Dottie.Paint.u L p.1 p.2
    let V := Dottie.Paint.v L p.1 p.2
    let J := (Dottie.Paint.axis (Dottie.Paint.color U V)).imJ
    (‖L‖*‖side p i‖)^2 =
      Complex.normSq U + Complex.normSq V + (if i then J else -J) := by
  dsimp only
  rw [(link L p).1,(link L p).2,mul_pow,Complex.sq_norm,Complex.sq_norm]
  cases i <;> simp [stokes,light,side] <;> ring

/-- The old linear inflation bound is strictly improved, and the exponential bound has no cutoff. -/
theorem inflation {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) : exp t < 1 + 2*t := by
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (x:=-t) (by linarith))
    (show 0 < 1+2*t by linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv] at h
  have ht2 : 1 < (1+2*t)/exp t := by
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1-2*t by linarith)]
  simpa using (lt_div_iff₀ (exp_pos t)).mp ht2


theorem step_radius {z w L : ℂ} {r : ℝ} (h : ‖z-w‖ ≤ r) :
    ‖Complex.exp (L*z) - Complex.exp (L*w)‖ ≤
      ‖Complex.exp (L*w)‖*(exp (‖L‖*r)-1) :=
  displace le_rfl (by rw [← mul_sub,norm_mul]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem step_lip {x y w L : ℂ} {r : ℝ} (hx : ‖x-w‖ ≤ r) (hy : ‖y-w‖ ≤ r) :
    ‖Complex.exp (L*x) - Complex.exp (L*y)‖ ≤
       ‖Complex.exp (L*w)‖ * exp (‖L‖*r)*‖L‖*‖x-y‖ := by
  have hup (z : ℂ) (hz : ‖z-w‖ ≤ r) : ‖Complex.exp (L*z)‖ ≤
      ‖Complex.exp (L*w)‖*exp (‖L‖*r) := by
    linarith only [norm_sub_norm_le (Complex.exp (L*z)) (Complex.exp (L*w)),step_radius (L:=L) hz]
  have hh := exp_lip (hup x hx) (hup y hy)
  rwa [← mul_sub, norm_mul,← mul_assoc] at hh

variable (L : ℂ) (N : ℕ) (R : ℝ)
def center (n : ℕ) := capOrbit L (N+n)
def radii : ℕ → Bool → ℝ
  | 0, _ => R
  | n+1, i => ‖side (center L N (n+1)) i‖ *
      (exp (‖L‖ * radii n (!i)) - 1)
def gains : ℕ → Bool → ℝ
  | 0, _ => 1
  | n+1, i => ‖side (center L N (n+1)) i‖ *
      exp (‖L‖ * radii L N R n (!i)) * ‖L‖ * gains n (!i)

theorem center_succ (n : ℕ) : center L N (n+1) = step L (center L N n) := rfl

theorem enclose {x : State} (hx : dist x (center L N 0) ≤ R) (n : ℕ) (i : Bool) :
    ‖side ((step L)^[n] x) i - side (center L N n) i‖ ≤ radii L N R n i := by
  induction n generalizing i with
  | zero => exact (side_le x _ i).trans hx
  | succ n ih =>
    rw [radii,Function.iterate_succ_apply',center_succ,side_step,side_step,
        ← speed_abs L i]
    exact step_radius (ih (!i))

theorem separate {x y : State} (hx : dist x (center L N 0) ≤ R)
    (hy : dist y (center L N 0) ≤ R) (n : ℕ) (i : Bool) :
    ‖side ((step L)^[n] x) i - side ((step L)^[n] y) i‖ ≤ gains L N R n i * dist x y := by
  induction n generalizing i with
  | zero => rw [gains,one_mul]; exact side_le _ _ i
  | succ n ih =>
    rw [gains, Function.iterate_succ_apply', Function.iterate_succ_apply',center_succ,
      side_step,side_step,side_step,← speed_abs L i, mul_assoc _ (gains _ _ _ _ _)]
    exact (step_lip (L:=speed L i) (enclose L N R hx n (!i))
      (enclose L N R hy n (!i))).trans
      (mul_le_mul_of_nonneg_left (ih (!i)) (by positivity))

theorem finite_capture {p : ℕ} (hr : 0 ≤ R) (hp : 0 < p)
    (close : ∀ i, radii L N R p i + ‖side (center L N p) i - side (center L N 0) i‖ ≤ R)
    {K : ℝ≥0} (hk : K < 1) (contract : ∀ i, gains L N R p i ≤ (K : ℝ))
    (proper : ∀ j, j ∣ p → 0 < j → j < p → ∃ i,
      R + radii L N R j i < ‖side (center L N j) i - side (center L N 0) i‖) :
    ∃ z ∈ Metric.closedBall (capOrbit L N) R, Function.minimalPeriod (step L) z = p ∧
      Tendsto (fun k : ℕ => ((step L)^[p])^[k] (capOrbit L N)) atTop (𝓝 z) := by
  let B := Metric.closedBall (center L N 0) R
  have hm : Set.MapsTo ((step L)^[p]) B B := by
    intro x hx
    apply combine
    intro i
    have h := norm_add_le (side ((step L)^[p] x) i - side (center L N p) i)
       (side (center L N p) i - side (center L N 0) i)
    rw [sub_add_sub_cancel] at h
    exact h.trans ((add_le_add (enclose L N R hx p i) le_rfl).trans (close i))
  have hc : LipschitzOnWith K ((step L)^[p]) B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact combine fun i => (separate L N R hx hy p i).trans
      (mul_le_mul_of_nonneg_right (contract i) dist_nonneg)
  have hh : ContractingWith K (hm.restrict _ _ _) :=
    ⟨hk,fun x y => hc x.property y.property⟩
  apply cap_capture hp Metric.isClosed_closedBall hm hh (Metric.mem_closedBall_self hr)
  intro z hz j hd hj hjp hfix
  obtain ⟨i,hi⟩ := proper j hd hj hjp
  have hn := enclose L N R hz j i
  rw [hfix.eq] at hn
  have hmz := (side_le z (center L N 0) i).trans hz
  have ht := norm_add_le (side (center L N j) i-side z i) (side z i-side (center L N 0) i)
  rw [sub_add_sub_cancel,norm_sub_rev (side (center L N j) i) (side z i)] at ht
  linarith

#print axioms paint_speed
#print axioms inflation
#print axioms enclose
#print axioms separate
#print axioms finite_capture
end PaintedReturn
end

noncomputable section
namespace Cap
open Real Filter Topology SuperZeta.Dottie SuperZeta.Reciprocal CaptureDisk
open scoped Quaternion ComplexConjugate

theorem disk_reconstruction {u : ℝ} {L : ℂ} (hu : 0 < u) (hp : u < π/2)
    (hl : u < cos u) (hL : L ≠ 0)
    (hd : exp (amplitude u) * ‖L-parameter u‖ < exp (eccentricity u-1)-eccentricity u)
    (n : ℕ) : decode L (expose (word L n) (word L (n+1)))
      (expose (word L (n+1)) (word L (n+2))) = capOrbit L n := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith,hp⟩
  obtain ⟨ha,hb⟩ := disk_bounds (cap_envelope hu hp) (cap_scale hu hp) ((div_lt_one hc).mpr hl) hd
  apply from_product hL
  intro k
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)).trans hb.le

theorem center_segment {d y : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : 0 < y) (hle : y ≤ exp (-sin d)) :
    ∃! u, u ∈ Set.Ioc 0 d ∧ height u = y ∧
      Tendsto (capOrbit (Complex.I * y)) atTop (𝓝 (phasePair u)) := by
  have hcos (x : ℝ) (hx : x ∈ Set.Icc 0 d) : 0 < cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2.trans_lt hd.2⟩
  have hcont : ContinuousOn height (Set.Icc 0 d) :=
    fun x hx => (height_hasDerivAt (hcos x hx).ne').continuousAt.continuousWithinAt
  have hleq (x : ℝ) (h : 0 ≤ x) (hl : x ≤ d) : d ≤ cos x := by
    have h' := Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith [hd.2, Real.pi_pos]) hl
    exact he.le.trans h'
  have hm : StrictMonoOn height (Set.Icc 0 d) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro x hx
    have hc := hcos x ⟨hx.1.le,hx.2.le⟩
    have hl := hx.2.trans_le (hleq x hx.1.le hx.2.le)
    have hx2 : 0 < cos x ^ 2 - x ^ 2 := by nlinarith [hx.1]
    rw [(height_hasDerivAt hc.ne').deriv]
    positivity
  have h0 : height 0 = 0 := by simp [height,eccentricity]
  have hd1 := (dottie_fixed_multiplier hd he).2.2
  obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc hd.1.le hcont
    (show y ∈ Set.Icc (height 0) (height d) by rw [h0,hd1]; exact ⟨hy.le,hle⟩)
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 (by intro hh; subst x; linarith)
  have ht := actual_cap hx0 (hx.2.trans_lt hd.2) (hx.2.trans (hleq x hx0.le hx.2))
  rw [parameter,hxy] at ht
  refine ⟨x, ⟨⟨hx0,hx.2⟩,hxy,ht⟩, ?_⟩
  rintro z ⟨hz,hz',_⟩
  exact hm.injOn ⟨hz.1.le,hz.2⟩ hx (hz'.trans hxy.symm)

theorem unit_trace_error {W : ℍ} (hw : ‖W‖ = 1) :
    ‖W+1‖^2 = 2*(1+W.re) := by
  have h : Quaternion.normSq W = 1 := by rw [Quaternion.normSq_eq_norm_mul_self,hw,one_mul]
  rw [Quaternion.normSq_def'] at h
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp
  linarith only [h]

theorem tip_trace {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    0 ≤ 1 + (quad d n).re ∧
    1+(quad d n).re ≤ 128 * (1/(1+sin d/2*n))^4 := by
  have hu : ‖quad d n‖ = 1 := by simp [quad,block,norm_mul,unit_rot]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (tip_block hd he n) 2
  constructor
  · linarith only [unit_trace_error hu,sq_nonneg ‖quad d n+1‖]
  · linarith only [unit_trace_error hu,hh]

#print axioms CaptureDisk.positive_width
#print axioms disk_reconstruction
#print axioms center_segment
#print axioms tip_trace
end Cap
end

/-! First crossing of the tip's paint above the fold. This is a finite-time statement. -/
noncomputable section
namespace Cap
open Real Filter Topology SuperZeta.Dottie SuperZeta.Reciprocal
open scoped ComplexConjugate Quaternion

variable {d y : ℝ} {z : ℂ}

def up (y : ℝ) (z : ℂ) : ℂ :=
  ⟨y*exp z.re*sin z.im,y*exp z.re*cos z.im⟩

def above (y : ℝ) : ℕ → ℂ
  | 0 => 0
  | n+1 => up y (above y n)

def deficit (d : ℝ) (z : ℂ) := 1 - (z.re + ((1-sin d)/d)*z.im)
def beta (d : ℝ) := (sin d - 1/2)/(1+sin d/2)
def extra (d y : ℝ) := (1-sin d)*(y-exp (-sin d))

theorem up_exact (y : ℝ) (w : ℂ) : up y w = Complex.I * y * star (Complex.exp w) := by
  apply Complex.ext <;>
    simp only [up,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.exp_re,Complex.exp_im] <;> ring

theorem above_pair (y : ℝ) (n : ℕ) : capOrbit (Complex.I * y) n =
    (Complex.exp (above y n), star (Complex.exp (above y n))) := by
  induction n with
  | zero => simp [capOrbit,above]
  | succ n ih =>
    rw [capOrbit,ih,above,up_exact]
    simp [step,← Complex.exp_conj]

theorem tip_trig (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) :
    1/2 < sin d ∧ sin d < 1 := by
  have ht := sin_sq_add_cos_sq d
  rw [← he] at ht
  have hs := Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
  have h1 : d < 5/6 := by
    by_contra! h
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 5/6)
      (by linarith [hd.2,pi_pos]) h
    have h2 := (abs_le.mp (cos_bound (x:=(5:ℝ)/6) (by norm_num))).2
    norm_num at h2
    linarith
  constructor <;> nlinarith [hd.1]

theorem cone_data (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (hz : sector d z) :
    0 ≤ z.im ∧ z.im ≤ d ∧ 0 ≤ z.re ∧ z.re ≤ sin d ∧
    0 ≤ deficit d z ∧ (d-z.im)/d ≤ deficit d z := by
  obtain ⟨hb,hbd,hx,hc⟩ := hz
  have hs := (tip_trig hd he).1
  rw [← he] at hc
  have ha : z.re ≤ sin d := by
    apply le_of_mul_le_mul_left _ hd.1
    linarith only [hc,mul_le_mul_of_nonneg_left hbd (by linarith : 0 ≤ sin d)]
  have h1 : (d-z.im)/d ≤ deficit d z := by
    unfold deficit
    have hpos := hd.1
    field_simp
    linarith only [hc]
  exact ⟨hb,hbd,hx,ha,(div_nonneg (sub_nonneg.mpr hbd) hd.1.le).trans h1,h1⟩

theorem cone_next (hd : d ∈ Set.Ioo 0 (π/2)) (hy : 0 < y) (hz : sector d z)
    (hb : (up y z).im ≤ d) : sector d (up y z) := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=z.im)
    ⟨by linarith [hz.1,pi_pos], hz.2.1.trans_lt hd.2⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hz.1 (by linarith [hz.2.1,hd.2,pi_pos])
  have ht := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hz.2.1)
    (by linarith [hz.1,hd.2,pi_pos])
  rw [sin_sub] at ht
  refine ⟨?_,hb,?_,?_⟩ <;> simp only [up]
  · positivity
  · positivity
  · linarith only [mul_nonneg (show 0 ≤ y*exp z.re by positivity) ht]

/-- Quantitative loss of the weighted distance from the supporting line. -/
private theorem drift_core {s a t : ℝ} (hs : 1/2 < s) (h1 : s < 1)
    (ha : 0 ≤ a) (has : a ≤ s) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : t ≤ a+(1-s)*t) :
    let U := a+(1-s)*t
    1 - U + (s-1/2)/(1+s/2)*U^2 ≤
      exp (-a) * (1-(1-s)*t - (1-s^2)*t^2/2) := by
  let U := a+(1-s)*t
  let W := 1-(1-s)*t - (1-s^2)*t^2/2
  have hw : 0 ≤ W := by
    have h2 := mul_le_of_le_one_right (by linarith : 0 ≤ 1-s) ht1
    have h3 := mul_le_of_le_one_right (by nlinarith : 0 ≤ 1-s^2) (pow_le_one₀ ht ht1 (n:=2))
    unfold W
    nlinarith
  have hq : (1-a/2)*W - (1+a/2)*(1-U) ≥ (s-1/2)*U^2 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu 2) (by linarith : 0 ≤ 1-s)
    have hn := mul_nonneg (mul_nonneg ha (by nlinarith : 0 ≤ 1-s^2)) (sq_nonneg t)
    unfold U W
    linarith only [hm,hn]
  have hx : (s-1/2)/(1+s/2)*(1+a/2) ≤ s-1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith
  change 1-U+(s-1/2)/(1+s/2)*U^2 ≤ exp (-a)*W
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+a/2)
  linarith only [hq,mul_le_mul_of_nonneg_right hx (sq_nonneg U),
    mul_le_mul_of_nonneg_right (radial ha) hw]

theorem drift (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (hy : exp (-sin d) ≤ y)
    (hz : sector d z) :
    deficit d (up y z) + beta d*(deficit d z)^2 + extra d y ≤ deficit d z := by
  obtain ⟨hs,h1⟩ := tip_trig hd he
  obtain ⟨hb,hbd,hx,hxs,_,hu⟩ := cone_data hd he hz
  let k := (1-sin d)/d
  let t := (d-z.im)/d
  let w := sin z.im + k*cos z.im
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbd) hd.1.le
  have ht1 : t ≤ 1 := (div_le_one hd.1).mpr (by linarith)
  have hk : 0 ≤ k := div_nonneg (by linarith) hd.1.le
  have hkd : k*d = 1-sin d := div_mul_cancel₀ _ hd.1.ne'
  have htd : t*d = d-z.im := div_mul_cancel₀ _ hd.1.ne'
  have htrig := sin_sq_add_cos_sq d
  rw [← he] at htrig
  have hka : d - k*sin d = k := by
    apply mul_right_cancel₀ hd.1.ne'
    linarith only [htrig,hkd,congrArg (fun x => x * sin d) hkd]
  have hu' : deficit d z = (sin d - z.re)+(1-sin d)*t := by
    unfold deficit t
    have hp := hd.1
    field_simp
    ring
  have hc := drift_core hs h1 (sub_nonneg.mpr hxs) (sub_le_self _ hx) ht ht1
    (show t ≤ sin d - z.re + (1-sin d)*t by rw [← hu']; exact hu)
  dsimp only at hc
  rw [← hu'] at hc
  have hw : w = cos (d-z.im) - k*sin (d-z.im) := by
    unfold w
    rw [cos_sub,sin_sub,← he]
    linear_combination -cos z.im * hka - sin z.im * hkd
  have hg : 1-(1-sin d)*t - (1-sin d^2)*t^2/2 ≤ w := by
    rw [hw]
    have hh : (d-z.im)^2=(1-sin d^2)*t^2 := by
      rw [← htd,mul_pow,show d^2 = 1-sin d^2 by linarith]; ring
    have hkt : k*(d-z.im) = (1-sin d)*t := by rw [← htd, mul_left_comm,hkd,mul_comm]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=d-z.im),hh,hkt,
      mul_le_mul_of_nonneg_left (sin_le (sub_nonneg.mpr hbd)) hk]
  have h0 : 1-sin d ≤ w := by
    have hcb := Real.cos_le_cos_of_nonneg_of_le_pi hb (by linarith [hd.2,pi_pos]) hbd
    rw [← he] at hcb
    unfold w
    linarith only [hkd,mul_le_mul_of_nonneg_left hcb hk,
      Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith [hd.2,pi_pos])]
  have hpos : 1-sin d ≤ exp z.re * w :=
    h0.trans (le_mul_of_one_le_left (by linarith : 0 ≤ w) (one_le_exp_iff.mpr hx))
  have hb1 := hc.trans (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [neg_sub,sub_eq_add_neg z.re,exp_add] at hb1
  have hsum := mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr hy)
  change 1-(y*exp z.re*sin z.im + k*(y*exp z.re*cos z.im)) +
     (sin d-1/2)/(1+sin d/2)*(deficit d z)^2 + (1-sin d)*(y-exp (-sin d)) ≤ deficit d z
  rw [show y*exp z.re*sin z.im + k*(y*exp z.re*cos z.im) = y*exp z.re*w by unfold w; ring]
  linarith only [hsum,hb1]

open CaptureDisk

def reading (y : ℝ) (n : ℕ) :=
  (expose (word (Complex.I*y) n) (word (Complex.I*y) (n+1))).imI

theorem reading_eq (y : ℝ) (n : ℕ) : reading y n = cos (2*(above y n).im) := by
  unfold reading
  rw [expose_axis,above_pair]
  have h : shade (Complex.exp (above y n), star (Complex.exp (above y n))) =
      axisDir (above y n).im := shade_center _ _
  rw [h]
  rfl

theorem trapped {m : ℕ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : exp (-sin d) ≤ y) (hy' : y * exp (sin d) ≤ π/2)
    (stay : ∀ k ≤ m, cos (2*d) ≤ reading y k) :
    ∀ j ≤ m, sector d (above y j) := by
  have hpos := (exp_pos _).trans_le hy
  intro j
  induction j with
  | zero => intro _; simp [sector,above,hd.1.le]
  | succ j ih =>
    intro hj
    have hs := ih (by omega)
    have h := (cone_data hd he hs).2.2.2.1
    apply cone_next hd hpos hs
    have ht : (above y (j+1)).im ≤ π/2 := by
      rw [above]
      dsimp only [up]
      apply le_trans _ hy'
      exact (mul_le_of_le_one_right (by positivity) (cos_le_one _)).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hpos.le)
    have hr := stay (j+1) hj
    rw [reading_eq] at hr
    change (above y (j+1)).im ≤ d
    by_contra! hlt
    exact (cos_lt_cos_of_nonneg_of_le_pi (x:=2*d) (y:=2*(above y (j+1)).im)
      (by linarith [hd.1]) (by linarith) (by linarith)).not_ge hr

private theorem sequence_budget {a b : ℝ} {N M : ℕ} {U : ℕ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : U 0 = 1) (hn : ∀ j ≤ N+M, 0 ≤ U j)
    (hd : ∀ j < N+M, U (j+1) + a * U j ^ 2 + b ≤ U j) :
    M * b * (1 + N*a) ≤ 1 := by
  have hh (j : ℕ) (hj : j ≤ N) : U j * (1+j*a) ≤ 1 := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have hf := hd j (by omega)
      have h1 := ih (by omega)
      have hu := hn j (by omega)
      have hu1 : U (j+1) ≤ U j := by linarith [mul_nonneg ha (sq_nonneg (U j))]
      have h2 : U (j+1)*(1+a*U j) ≤ U j := by
        linarith only [hf,hb,mul_le_mul_of_nonneg_right hu1 (mul_nonneg ha hu)]
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_right _ (show 0 < 1+a*U j by positivity)
      linarith only [h1,mul_le_mul_of_nonneg_right h2
        (show 0 ≤ 1+((j:ℝ)+1)*a by positivity)]
  have hl (j : ℕ) (hj : j ≤ M) : U (N+j)+j*b ≤ U N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hd (N+j) (by omega)
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [h1,h2,mul_nonneg ha (sq_nonneg (U (N+j)))]
  have h3 : M*b ≤ U N := by linarith only [hl M le_rfl,hn (N+M) le_rfl]
  exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (hh N le_rfl)

/-- A deadline for seeing the opposite side of the tip in a quaternion increment.
    N and M may be optimized separately. -/
theorem above_crossing {N M : ℕ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : exp (-sin d) < y) (hy' : y * exp (sin d) ≤ π/2)
    (budget : 1 < M * extra d y * (1 + N * beta d)) :
    ∃ n ≤ N+M, reading y n < cos (2*d) := by
  by_contra! hh
  have hs := trapped hd he hy.le hy' hh
  obtain ⟨h1,h2⟩ := tip_trig hd he
  apply budget.not_ge
  apply sequence_budget (U:=fun j => deficit d (above y j))
  · exact div_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (by linarith : 0 ≤ 1-sin d) (sub_nonneg.mpr hy.le)
  · simp [above,deficit]
  · exact fun j hj => (cone_data hd he (hs j hj)).2.2.2.2.1
  · exact fun j hj => drift hd he hy.le (hs j hj.le)

theorem below_threshold {u : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (hu : 0 < u) (hl : u ≤ d)
    (n : ℕ) : cos (2*d) ≤ reading (height u) n := by
  unfold reading
  rw [expose_axis]
  change cos (2*d) ≤ (shade (capOrbit (parameter u) n)).imI
  rw [physical]
  have h : shade (Complex.exp (track u n), star (Complex.exp (track u n))) =
      axisDir (track u n).im := shade_center _ _
  rw [h]
  have hz := in_sector hu (hl.trans_lt hd.2) n
  exact cos_le_cos_of_nonneg_of_le_pi (x:=2*(track u n).im) (y:=2*d) (by linarith [hz.1])
    (by linarith [hd.2]) (by linarith [hz.2.1])

#print axioms above_pair
#print axioms drift
#print axioms reading_eq
#print axioms above_crossing
#print axioms below_threshold
end Cap
end

noncomputable section
namespace Cap
open Real Filter Topology SuperZeta.Dottie SuperZeta.Reciprocal CaptureDisk
open scoped ComplexConjugate

variable {d y : ℝ}

/-- The distance to the angular wall and the signed slack of the other wall. -/
def gap (d : ℝ) (n : ℕ) := d-(track d n).im
def slack (d : ℝ) (n : ℕ) := sin d * (track d n).im - d * (track d n).re

private theorem gap_step (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    let A := sin d - (track d n).re
    slack d (n+1) = exp (-A) * sin (gap d n) ∧
    exp (-A) * (slack d n + 5/16 * (D d n)^2) ≤ gap d (n+1) := by
  have hq : eccentricity d = 1 := by unfold eccentricity; rw [← he,div_self hd.1.ne']
  have hs := in_sector hd.1 hd.2 n
  have ha := (cone_data hd he hs).2.2.2.1
  let A := sin d - (track d n).re
  have h0 : 0 ≤ A := sub_nonneg.mpr ha
  have h1 := (tip_trig hd he).1
  have hd1 : 7/10 ≤ d := by
    by_contra! ht
    nlinarith [one_sub_sq_div_two_le_cos (x:=d),hd.1]
  have hg : 0 ≤ gap d n := sub_nonneg.mpr hs.2.1
  have hgu : gap d n ≤ 1 := by unfold gap; linarith [hs.1,cos_le_one d]
  have hc : cos (gap d n) ≤ 1-43/96 * (gap d n)^2 := by
    have ht := (abs_le.mp (Real.cos_bound (x:=gap d n)
      (by rw [abs_of_nonneg hg]; exact hgu))).2
    rw [abs_of_nonneg hg] at ht
    have hh := pow_le_pow_left₀ hg hgu 2
    linarith only [ht,mul_le_mul_of_nonneg_right hh (sq_nonneg (gap d n))]
  have htrig : cos (track d n).im ≤ d * (1-43/96 * (gap d n)^2) + sin d * gap d n := by
    have hh : cos (track d n).im = cos d * cos (gap d n) + sin d * sin (gap d n) := by
      rw [← cos_sub, gap,sub_sub_cancel]
    rw [← he] at hh
    rw [hh]
    exact add_le_add (mul_le_mul_of_nonneg_left hc hd.1.le)
      (mul_le_mul_of_nonneg_left (Real.sin_le hg) (by linarith))
  change slack d (n+1) = exp (-A) * sin (gap d n) ∧ _
  constructor
  · simp only [slack,track,tick,amplitude,hq,one_mul,gap,sin_sub,← he,A,neg_sub]
    ring
  · have ht : d*(1+A) - sin d * gap d n = d+slack d n := by
      unfold slack A gap
      ring
    have hsq : (D d n)^2 = A^2 + (gap d n)^2 := by
      rw [D,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      simp only [point,amplitude,hq,one_mul,A,gap]
      ring
    have hh : slack d n + 5/16 * (D d n)^2 + cos (track d n).im ≤ d * exp A := by
      linarith only [ht,htrig,hsq,mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg h0) hd.1.le,
        mul_le_mul_of_nonneg_right hd1 (sq_nonneg A),
        mul_le_mul_of_nonneg_right hd1 (sq_nonneg (gap d n)),sq_nonneg A,sq_nonneg (gap d n)]
    have hl := mul_le_mul_of_nonneg_right hh (exp_pos (-A)).le
    rw [mul_assoc d (exp A) (exp (-A)), ← exp_add,add_neg_cancel,exp_zero] at hl
    change exp (-A) * (slack d n + 5/16 * (D d n)^2) ≤ d - (tick d (track d n)).im
    simp only [tick,amplitude,hq,one_mul,show (track d n).re-sin d = -A by unfold A; ring]
    linarith only [hl]


/-- The reverse increment at the tip, keeping the radial factor. -/
private theorem clip (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    D d (n+1) ≤ exp (-(sin d-(track d n).re))*D d n*(1+D d n) := by
  have hc : cos d ≠ 0 := by rw [← he]; exact hd.1.ne'
  have hq : eccentricity d = 1 := by unfold eccentricity; rw [← he,div_self hd.1.ne']
  have ht : track d (n+1) * Complex.exp (conj (point d-track d n)) = point d := by
    rw [track,tick_exact,Complex.exp_conj,Complex.exp_sub,map_div₀,Complex.star_def,
      mul_assoc,mul_div_cancel₀ _ (by simp)]
    simpa only [Complex.star_def] using ((tick_exact d (point d)).symm.trans (tick_point d hc))
  have hu : ‖track d (n+1)‖ = exp (-(sin d-(track d n).re)) := by
    rw [track,tick_exact,parameter,norm_mul,norm_star,Complex.norm_exp,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,(dottie_fixed_multiplier hd he).2.2,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),← Real.exp_add]
    congr 1
    ring
  let w := conj (point d-track d n)
  have hw : ‖w‖ = D d n := by unfold w D; rw [Complex.norm_conj,norm_sub_rev]
  have hb : ‖Complex.exp w-1‖ ≤ D d n*(1+D d n) := by
    have h1 := Complex.norm_exp_sub_one_sub_id_le (hw.le.trans (dstep hd.1 hd.2 he.le n).2.2)
    have h2 := norm_sub_le (Complex.exp w-1-w) (-w)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h2
    rw [hw] at h1 h2
    linarith
  have hh := mul_le_mul_of_nonneg_left hb (norm_nonneg (track d (n+1)))
  rw [← norm_mul,mul_sub,mul_one,show track d (n+1)*Complex.exp w = point d from ht,
      norm_sub_rev,hu,← mul_assoc] at hh
  exact hh

private theorem barrier_step {D E A B C B' C' : ℝ}
    (hD : 0 ≤ D) (hD1 : D ≤ 1) (hE : 0 ≤ E) (hE2 : D ≤ E*(1+D))
    (hc : E ≤ exp (-A)*D*(1+D)) (hB : B ≤ 1)
    (h1 : D ≤ 8*B) (h2 : D-3/2*D^2 ≤ 8*C)
    (h3 : exp (-A)*(C + 5/16 * D^2) ≤ B')
    (h4 : C' = exp (-A)*sin B) :
    E ≤ 8*B' ∧ E-3/2*E^2 ≤ 8*C' := by
  have hp := (exp_pos (-A)).le
  constructor
  · linarith only [hc,h3,mul_le_mul_of_nonneg_left h2 hp]
  · have hsi := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ D/8 by linarith [Real.pi_pos])
      (hB.trans Real.one_le_pi_div_two) (by linarith : D/8 ≤ B)
    have hsin : D*(1-D/2) ≤ 8*sin B := by
      have h7 := mul_le_mul_of_nonneg_right hD1 (sq_nonneg D)
      linarith only [h7,sq_nonneg D,hsi,Real.sin_ge_sub_cube (x:=D/8) (by positivity)]
    rw [h4]
    have he1 := mul_le_mul_of_nonneg_left hsin hp
    rcases le_total 0 (1-3/2*E) with hh|hh
    · linarith only [he1,mul_le_mul_of_nonneg_right hc hh,
        mul_le_mul_of_nonneg_left hE2 (mul_nonneg hp hD)]
    · linarith only [he1,mul_nonpos_of_nonneg_of_nonpos hE hh,
        mul_nonneg (mul_nonneg hp hD) (by linarith : 0 ≤ 1-D/2)]

theorem barrier (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    D d n ≤ 8 * gap d n ∧ D d n-3/2*(D d n)^2 ≤ 8 * slack d n := by
  have hq : eccentricity d = 1 := by unfold eccentricity; rw [← he,div_self hd.1.ne']
  have hd1 : 1/2 ≤ d := by
    by_contra! ht
    nlinarith [one_sub_sq_div_two_le_cos (x:=d),hd.1]
  have hdu : d ≤ 1 := he.le.trans (cos_le_one d)
  induction n with
  | zero =>
    have ez : D d 0 = 1 := by
      have hc : cos d ≠ 0 := by rw [← he]; exact hd.1.ne'
      unfold D
      rw [start hc (by rw [hq]; exact zero_lt_one),hq]
    rw [ez]
    constructor <;> simp [slack,gap,track] <;> linarith
  | succ n ih =>
    have hs := in_sector hd.1 hd.2 n
    have hb := dstep hd.1 hd.2 he.le n
    have hg := reverse_gain hd.1 hd.2 he.le n
    rw [hq,one_mul] at hg
    exact barrier_step (norm_nonneg _) hb.2.2 (norm_nonneg _) hg (clip hd he n)
      (show gap d n ≤ 1 by unfold gap; linarith [hs.1])
      ih.1 ih.2 (gap_step hd he n).2 (gap_step hd he n).1


private theorem compare_step (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : exp (-sin d) ≤ y) {w : ℂ} (hw : sector d w) (n : ℕ) :
    ‖up y w-track d (n+1)‖ ≤ (y-exp (-sin d))*exp (sin d) + ‖w-track d n‖ := by
  have hb (v : ℂ) (hv : sector d v) : ‖Complex.exp v‖ ≤ exp (sin d) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    exact (cone_data hd he hv).2.2.2.1
  have ht := exp_lip (hb w hw) (hb _ (in_sector hd.1 hd.2 n))
  rw [up_exact,track,tick_exact,parameter,(dottie_fixed_multiplier hd he).2.2]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (Complex.I * ↑(exp (-sin d)) * star (Complex.exp w)) _).trans
  apply add_le_add
  · rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_I,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy),norm_star,one_mul]
    exact mul_le_mul_of_nonneg_left (hb w hw) (sub_nonneg.mpr hy)
  · rw [← mul_sub,← star_sub,norm_mul,norm_star,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

/-- Finite shadowing up to the protected time. -/
theorem shadow (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (hy : exp (-sin d) ≤ y)
    (n : ℕ) (ht : 8*(n:ℝ)*(n+1)*((y-exp (-sin d))*exp (sin d)) ≤ 1) :
    sector d (above y n) ∧ ‖above y n-track d n‖ ≤ n*((y-exp (-sin d))*exp (sin d)) := by
  have hpos : 0 ≤ (y-exp (-sin d))*exp (sin d) :=
    mul_nonneg (sub_nonneg.mpr hy) (exp_pos _).le
  induction n with
  | zero => simp [above,track,sector,hd.1.le]
  | succ n ih =>
    rw [Nat.cast_succ] at ht
    have hs := ih ((mul_le_mul_of_nonneg_right
      (show 8*(n:ℝ)*(n+1) ≤ 8*(n+1)*(n+1+1) by nlinarith) hpos).trans ht)
    have hdist : ‖above y (n+1)-track d (n+1)‖ ≤ ((n:ℝ)+1)*((y-exp (-sin d))*exp (sin d)) := by
      rw [above]
      linarith only [compare_step hd he hy hs.1 n,hs.2]
    have hp : 8*((n:ℝ)+1)*((y-exp (-sin d))*exp (sin d)) ≤ 1/(1+(↑n+1:ℝ)) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < 1+(↑n+1:ℝ))).mpr
      linarith only [ht]
    have hg := (tip_match hd he (n+1)).1.trans (barrier hd he (n+1)).1
    rw [Nat.cast_succ,gap] at hg
    have hi := Complex.im_le_norm (above y (n+1)-track d (n+1))
    rw [Complex.sub_im] at hi
    have wall : (above y (n+1)).im ≤ d := by linarith only [hp,hg,hi,hdist]
    exact ⟨cone_next hd ((exp_pos _).trans_le hy) hs.1 wall, by rw [Nat.cast_succ]; exact hdist⟩

theorem no_early_crossing (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : exp (-sin d) ≤ y) (n : ℕ)
    (ht : 8*(n:ℝ)*(n+1)*((y-exp (-sin d))*exp (sin d)) ≤ 1) :
    cos (2*d) ≤ reading y n := by
  have hz := (shadow hd he hy n ht).1
  rw [reading_eq]
  exact cos_le_cos_of_nonneg_of_le_pi (x:=2*(above y n).im) (y:=2*d) (by linarith [hz.1])
    (by linarith [hd.2]) (by linarith [hz.2.1])

/-- The critical height from the marked word, without observing either complex amplitude. -/
theorem paint_threshold (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : 0 < y) (hmax : y*exp (sin d) ≤ π/2) :
    y ≤ exp (-sin d) ↔ ∀ n, cos (2*d) ≤ reading y n := by
  constructor
  · intro h
    obtain ⟨u,⟨hu,heq,_⟩,_⟩ := center_segment hd he hy h
    rw [← heq]
    exact below_threshold hd hu.1 hu.2
  · intro h
    by_contra! ht
    have hp : 0 < extra d y := mul_pos (sub_pos.mpr (tip_trig hd he).2) (sub_pos.mpr ht)
    obtain ⟨m,hm⟩ := exists_nat_gt (1 / extra d y)
    have hb := (div_lt_iff₀ hp).mp hm
    obtain ⟨n,_,hn⟩ := above_crossing (N:=0) (M:=m) hd he ht hmax (by simpa using hb)
    exact hn.not_ge (h n)


/-- The first crossing occurs on the inverse square root time scale.
    The constants require no a priori convergence or period hypothesis. -/
theorem first_crossing (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : exp (-sin d) < y) (hmax : y*exp (sin d) ≤ π/2) :
    ∃ T : ℕ, reading y T < cos (2*d) ∧ (∀ j < T, cos (2*d) ≤ reading y j) ∧
      1 < 16*(T:ℝ)^2*((y-exp (-sin d))*exp (sin d)) ∧
      (T:ℝ)^2 * beta d * extra d y ≤ 4 := by
  classical
  have hp : 0 < y := (exp_pos _).trans hy
  have hex : ∃ n, reading y n < cos (2*d) := by
    by_contra! h
    exact hy.not_ge ((paint_threshold hd he hp hmax).mpr h)
  let T := Nat.find hex
  have hT : reading y T < cos (2*d) := Nat.find_spec hex
  have hprev : ∀ j < T, cos (2*d) ≤ reading y j :=
    fun j hj => le_of_not_gt (Nat.find_min hex hj)
  have ht : 1 < 8*(T:ℝ)*(T+1)*((y-exp (-sin d))*exp (sin d)) :=
    lt_of_not_ge fun h => hT.not_ge (no_early_crossing hd he hy.le T h)
  have h1 : 1 ≤ T := by
    by_contra! h
    rw [show T = 0 by omega] at ht
    norm_num at ht
  have h1r : 1 ≤ (T:ℝ) := by exact_mod_cast h1
  have hdel : 0 < (y-exp (-sin d))*exp (sin d) :=
    mul_pos (sub_pos.mpr hy) (exp_pos _)
  refine ⟨T,hT,hprev,ht.trans_le (mul_le_mul_of_nonneg_right ?_ hdel.le),?_⟩
  · nlinarith
  have hs := tip_trig hd he
  have hb : 0 < beta d ∧ beta d ≤ 1/2 := by
    unfold beta
    exact ⟨div_pos (by linarith [hs.1]) (by linarith [hs.1]),
        (div_le_iff₀ (by linarith [hs.1] : 0 < 1+sin d/2)).mpr (by linarith [hs.2])⟩
  have hext : 0 < extra d y := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hy)
  rcases eq_or_lt_of_le h1 with hone|htwo
  · have hsmall : extra d y ≤ 2 := by
      have hle : 1 ≤ exp (sin d) := Real.one_le_exp_iff.mpr (by linarith [hs.1])
      exact (mul_le_of_le_one_left (sub_pos.mpr hy).le (by linarith [hs.1] : 1-sin d ≤ 1)).trans
        (by linarith [le_mul_of_one_le_right hp.le hle,pi_lt_four,exp_pos (-sin d)])
    rw [← hone,Nat.cast_one,one_pow,one_mul]
    linarith [mul_le_mul hb.2 hsmall hext.le (by norm_num)]
  · let N := (T-1)/2
    let M := T/2
    have hnm : N+M < T := by unfold N M; omega
    have ht2 : (2:ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by omega)
    have hn : (T:ℝ) ≤ 2*N+2 := by exact_mod_cast (show T ≤ 2*N+2 by unfold N; omega)
    have hm : (T:ℝ) ≤ 2*M+1 := by exact_mod_cast (show T ≤ 2*M+1 by unfold M; omega)
    have hc : (M:ℝ)*extra d y*(1+N*beta d) ≤ 1 := by
      by_contra! h
      obtain ⟨j,hj,hx⟩ := above_crossing (N:=N) (M:=M) hd he hy hmax h
      exact hx.not_ge (hprev j (hj.trans_lt hnm))
    have h2 : beta d*(T+2) ≤ 2*(1+N*beta d) := by
      linarith only [mul_le_mul_of_nonneg_left hn hb.1.le,hb.2]
    have h3 : (T:ℝ)^2 * beta d ≤ 4*M*(1+N*beta d) := by
      linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2*M),
        mul_le_mul_of_nonneg_right hm (mul_nonneg hb.1.le (by positivity : (0:ℝ) ≤ T+2)),
        mul_le_mul_of_nonneg_left ht2 hb.1.le]
    linarith only [hc,mul_le_mul_of_nonneg_right h3 hext.le]

#print axioms first_crossing

#print axioms barrier
#print axioms shadow
#print axioms no_early_crossing
#print axioms paint_threshold
end Cap
end

/-! Above the tip, ordinary convergence forces an exact landing. -/
noncomputable section
namespace Cap
open Real Filter Topology SuperZeta.Dottie SuperZeta.Reciprocal
open scoped ComplexConjugate
variable {d y : ℝ} {w : ℂ}

/-- Every lifted centerline fixed point above the tip is expanding. -/
theorem expanding (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : exp (-sin d) < y) (hw : up y w = w) : 1 < ‖w‖ := by
  have hp := (exp_pos _).trans hy
  have hn : ‖w‖ = y*exp w.re := by
    calc
      _ = ‖up y w‖ := congrArg norm hw.symm
      _ = _ := by
        rw [up_exact,norm_mul,norm_star,Complex.norm_exp,norm_mul,Complex.norm_I,
          one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  by_contra! h
  have hi := (Complex.abs_im_le_norm w).trans h
  have hc : 0 < cos w.im := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hi).1,Real.pi_gt_three],
      by linarith [(abs_le.mp hi).2,Real.pi_gt_three]⟩
  have hi' : w.im = y*exp w.re*cos w.im := congrArg Complex.im hw.symm
  have hr : w.re = y*exp w.re*sin w.im := congrArg Complex.re hw.symm
  have hb : 0 < w.im := (show 0 < y*exp w.re*cos w.im by positivity).trans_eq hi'.symm
  have ht : w.im ≤ cos w.im := hi'.le.trans (mul_le_of_le_one_left hc.le (hn.ge.trans h))
  have hl : w.im ≤ d := by
    by_contra! hlt
    have hh := cos_le_cos_of_nonneg_of_le_pi hd.1.le
      (by linarith [(abs_le.mp hi).2,Real.pi_gt_three] : w.im ≤ π) hlt.le
    linarith
  have hs : sector d w := by
    have htr := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hl)
      (by linarith [hd.2,pi_pos])
    rw [sin_sub] at htr
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hb.le (by linarith [hd.2,pi_pos])
    refine ⟨hb.le,hl,(by positivity : 0 ≤ y*exp w.re*sin w.im).trans hr.ge,?_⟩
    linarith only [mul_nonneg (by positivity : 0 ≤ y*exp w.re) htr,
      congrArg (fun t => cos d*t) hr,congrArg (fun t => sin d*t) hi']
  have hh := drift hd he hy.le hs
  rw [hw] at hh
  have hsi := tip_trig hd he
  have h1 : 0 < beta d := div_pos (by linarith [hsi.1]) (by linarith [hsi.1])
  have h2 : 0 < extra d y := mul_pos (sub_pos.mpr hsi.2) (sub_pos.mpr hy)
  linarith only [hh,h2,mul_nonneg h1.le (sq_nonneg (deficit d w))]

private theorem local_growth (hw : up y w = w) {z : ℂ}
    (h1 : ‖z-w‖ ≤ 1) (h2 : ‖z-w‖ ≤ ‖w‖-1) :
    ‖z-w‖ ≤ ‖up y z-w‖ := by
  have hid : up y z = w * Complex.exp (conj (z-w)) := by
    conv_rhs => lhs; rw [← hw]
    rw [up_exact,up_exact,Complex.exp_conj,Complex.exp_sub,map_div₀]
    simp only [Complex.star_def]
    rw [mul_assoc (Complex.I * ↑y) (conj (Complex.exp w)),mul_div_cancel₀ _ (by simp)]
  rw [hid,← mul_sub_one, norm_mul]
  have hh := exp_lower (show ‖conj (z-w)‖ ≤ 1 by rw [Complex.norm_conj]; exact h1)
  rw [Complex.norm_conj,mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem convergence_forces_landing (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : exp (-sin d) < y) {p : ℂ × ℂ}
    (hp : Tendsto (capOrbit (Complex.I*y)) atTop (𝓝 p)) :
    1 < ‖Complex.I*y*p.2‖ ∧
    ∃ N, ∀ n ≥ N, capOrbit (Complex.I*y) n = p := by
  let w := Complex.I*y*p.2
  have hz : Tendsto (above y) atTop (𝓝 w) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hh := (tendsto_const_nhds (x:=Complex.I*y)).mul hp.snd_nhds
    exact hh.congr' (Eventually.of_forall fun n => by
      change Complex.I * ↑y * (capOrbit (Complex.I*y) n).2 = above y (n+1)
      rw [above,up_exact,above_pair])
  have hc : Continuous (up y) := by
    rw [show up y = fun v => Complex.I*y*star (Complex.exp v) from funext (up_exact y)]
    fun_prop
  have hw : up y w = w := tendsto_nhds_unique ((hc.tendsto w).comp hz)
    (show Tendsto (up y ∘ above y) atTop (𝓝 w) from (tendsto_add_atTop_iff_nat 1).mpr hz)
  have h := expanding hd he hy hw
  refine ⟨h,?_⟩
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp hz (min 1 (‖w‖-1))
    (lt_min zero_lt_one (sub_pos.mpr h)))
  have hh (n : ℕ) (hn : N ≤ n) : above y n = w := by
    by_contra hne
    obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp hz (dist (above y n) w) (dist_pos.mpr hne)
    have hlow (j : ℕ) (hj : n ≤ j) : dist (above y n) w ≤ dist (above y j) w := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        have hi := hN k (hn.trans hk)
        rw [dist_eq_norm] at hi
        apply ih.trans
        rw [dist_eq_norm,dist_eq_norm]
        change ‖above y k-w‖ ≤ ‖up y (above y k)-w‖
        exact local_growth hw (le_min_iff.mp hi.le).1 (le_min_iff.mp hi.le).2
    exact (hm (max n m) (le_max_right _ _)).not_ge (hlow _ (le_max_left _ _))
  have ha : ∀ n ≥ N, capOrbit (Complex.I*y) n = (Complex.exp w,star (Complex.exp w)) := by
    intro n hn
    rw [above_pair,hh n hn]
  have heq : p = (Complex.exp w,star (Complex.exp w)) :=
    tendsto_nhds_unique hp ((tendsto_const_nhds (x:=(Complex.exp w, star (Complex.exp w)))).congr' (eventually_atTop.2
      ⟨N,fun n hn => (ha n hn).symm⟩))
  exact ⟨N,fun n hn => (ha n hn).trans heq.symm⟩

#print axioms expanding
#print axioms convergence_forces_landing
end Cap
end

/-! The exact recurrence question at all complex parameters. -/
noncomputable section
namespace Cap
open Real Filter Topology SuperZeta.Dottie SuperZeta.Reciprocal CaptureDisk

private theorem distinct_of_limit {L : ℂ} {p : ℂ × ℂ}
    (hp : Tendsto (capOrbit L) atTop (𝓝 p)) (hn : ∀ n, capOrbit L n ≠ p) :
    Function.Injective (capOrbit L) := by
  have nodup {n m : ℕ} (hlt : n < m) : capOrbit L n ≠ capOrbit L m := by
    intro hr
    let a := m-n
    have ha : 1 ≤ a := by unfold a; omega
    have hs (k : ℕ) : capOrbit L (n+k) = capOrbit L (m+k) := by
      induction k with
      | zero => exact hr
      | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc,capOrbit,capOrbit,ih]
    have hh (j : ℕ) : capOrbit L (n+a*j) = capOrbit L n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ,show n+(a*j+a) = m+a*j by unfold a; omega,← hs,ih]
    have ht : Tendsto (fun j : ℕ => n+a*j) atTop atTop := by
      exact tendsto_atTop_mono (f:=fun i : ℕ => i)
        (fun j => (Nat.le_mul_of_pos_left j ha).trans (Nat.le_add_left _ _)) tendsto_id
    have hx : p = capOrbit L n :=
      tendsto_nhds_unique (hp.comp ht)
        ((tendsto_const_nhds (x:=capOrbit L n)).congr (fun j => (hh j).symm))
    exact hn n hx.symm
  intro j k hjk
  rcases lt_trichotomy j k with h|h|h
  · exact (nodup h hjk).elim
  · exact h
  · exact (nodup h hjk.symm).elim

theorem center_injective {y d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : 0 < y) (hle : y ≤ exp (-sin d)) : Function.Injective (capOrbit (Complex.I*y)) := by
  obtain ⟨u,⟨hu,hu',hp⟩,_⟩ := center_segment hd he hy hle
  have hpi := hu.2.trans_lt hd.2
  have hc := Real.cos_pos_of_mem_Ioo (x:=u) ⟨by linarith [hu.1,pi_pos],hpi⟩
  have hq : 0 < eccentricity u := div_pos hu.1 hc
  have hx : u ≤ cos u := hu.2.trans (he.le.trans
    (cos_le_cos_of_nonneg_of_le_pi hu.1.le (by linarith [hd.2,pi_pos]) hu.2))
  apply distinct_of_limit hp
  intro n h
  have hl := lower_bound hu.1 hpi hx (n+1)
  rw [physical_distance hc.ne',parameter,hu',h,sub_self,norm_zero,mul_zero,zero_mul] at hl
  exact (pow_pos hq _).not_ge hl

/-- No two finite cap states agree at the critical parameter. -/
theorem tip_injective {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) :
    Function.Injective (capOrbit (Complex.I*↑(exp (-sin d)))) :=
  center_injective hd he (exp_pos _) le_rfl

theorem entire_cap (n : ℕ) :
    AnalyticOnNhd ℂ (fun L => capOrbit L n) Set.univ := by
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    have hL : Differentiable ℂ (fun L : ℂ => L) := differentiable_id
    exact (hL.mul ih.snd).cexp.prodMk (hL.neg.mul ih.fst).cexp

/-- One injective trajectory makes the exceptional set countable for an entire family. -/
theorem collision_set {f : ℂ → ℕ → ℂ × ℂ} {L₀ : ℂ}
    (hf : ∀ n, AnalyticOnNhd ℂ (fun L => f L n) Set.univ) (h₀ : Function.Injective (f L₀)) :
    Set.Countable {L : ℂ | ∃ n m, n ≠ m ∧ f L n = f L m} := by
  let s (n m : ℕ) := {L : ℂ | n ≠ m ∧ f L n = f L m}
  have hc (n m : ℕ) : (s n m).Countable := by
    by_cases h : n = m
    · simp [s,h]
    rcases (hf n).eqOn_or_eventually_ne_of_preconnected (hf m)
      isPreconnected_univ with hz|hz
    · exact (h (h₀ (hz (Set.mem_univ _)))).elim
    · have hh : (s n m)ᶜ ∈ codiscreteWithin (Set.univ : Set ℂ) :=
        hz.mono (fun _ hne hm => hne hm.2)
      have hdisc := isDiscrete_of_codiscreteWithin hh
      rw [Set.inter_univ] at hdisc
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
  have hall : (⋃ n, ⋃ m, s n m).Countable := Set.countable_iUnion fun n =>
    Set.countable_iUnion (hc n)
  refine hall.mono ?_
  rintro L ⟨n,m,hnm,hc'⟩
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨m,show L ∈ s n m from ⟨hnm,hc'⟩⟩⟩

theorem repeated_parameters :
    Set.Countable {L : ℂ | ∃ n m, n ≠ m ∧ capOrbit L n = capOrbit L m} := by
  obtain ⟨d,⟨hd,he⟩,_⟩ := existsUnique_dottie
  exact collision_set (f:=capOrbit) entire_cap (tip_injective hd he)

/-- A countable upper bound on the exceptional heights, valid on the entire upper ray. -/
theorem above_countable {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) :
    Set.Countable {y : ℝ | exp (-sin d) < y ∧
      ∃ p, Tendsto (capOrbit (Complex.I*y)) atTop (𝓝 p)} := by
  refine (repeated_parameters.image Complex.im).mono ?_
  rintro y ⟨hy,p,hp⟩
  obtain ⟨_,N,h⟩ := convergence_forces_landing hd he hy hp
  exact ⟨Complex.I*y,⟨N,N+1,Nat.ne_of_lt (Nat.lt_succ_self N),
    (h N le_rfl).trans (h (N+1) (Nat.le_succ _)).symm⟩,by simp⟩


/-- Two successive real i-coordinate readings suffice on the lower branch.
    The second gives the scale that the first normalization discarded. -/
def two_reads (y X X' : ℝ) : ℂ × ℂ :=
  let b := arccos X/2
  let P := ((arccos X'/2 / (y*cos b) : ℝ) : ℂ) * Complex.exp (Complex.I*b)
  (P,star P)

theorem read_state {y d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : 0 < y) (hle : y ≤ exp (-sin d)) (n : ℕ) :
    two_reads y (reading y n) (reading y (n+1)) = capOrbit (Complex.I*y) n := by
  obtain ⟨u,⟨hu,hu',_⟩,_⟩ := center_segment hd he hy hle
  have hh (i : ℕ) : above y i = track u i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [above,up_exact,ih,track,tick_exact,parameter,hu']
  have ha (j : ℕ) : arccos (reading y j)/2 = (above y j).im := by
    have hz := in_sector hu.1 (hu.2.trans_lt hd.2) j
    rw [reading_eq,hh,Real.arccos_cos (by linarith [hz.1]) (by linarith [hz.2.1,hu.2,hd.2])]
    ring
  have hc : 0 < cos (above y n).im := by
    rw [hh]
    have hz := in_sector hu.1 (hu.2.trans_lt hd.2) n
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1,pi_pos],hz.2.1.trans_lt (hu.2.trans_lt hd.2)⟩
  have hv : (above y (n+1)).im / (y*cos (above y n).im) = exp (above y n).re := by
    rw [div_eq_iff (mul_pos hy hc).ne',above]
    simp only [up]
    ring
  simp only [two_reads,ha,hv,above_pair]
  have hp : (↑(exp (above y n).re) : ℂ) * Complex.exp (Complex.I * ↑(above y n).im)
      = Complex.exp (above y n) := by
    rw [Complex.ofReal_exp,← Complex.exp_add,mul_comm Complex.I,Complex.re_add_im]
  rw [hp]

theorem two_reads_injective {y d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d)
    (hy : 0 < y) (hle : y ≤ exp (-sin d)) :
    Function.Injective (fun n => (reading y n,reading y (n+1))) := by
  intro n m h
  apply center_injective hd he hy hle
  rw [← read_state hd he hy hle n, ← read_state hd he hy hle m,
    show reading y n = reading y m from congrArg Prod.fst h,
    show reading y (n+1) = reading y (m+1) from congrArg Prod.snd h]

theorem tip_two_reads_injective {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) :
    Function.Injective (fun n => (reading (exp (-sin d)) n, reading (exp (-sin d)) (n+1))) :=
  two_reads_injective hd he (exp_pos _) le_rfl

/-- Global version using both convergence and the ordered paint. -/
theorem selection {d y : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (hy : 0 < y) :
    y ≤ exp (-sin d) ↔
      (∃ p, Tendsto (capOrbit (Complex.I*y)) atTop (𝓝 p)) ∧
      Function.Injective (fun n => (reading y n,reading y (n+1))) := by
  constructor
  · intro h
    obtain ⟨u,⟨_,_,ht⟩,_⟩ := center_segment hd he hy h
    exact ⟨⟨phasePair u,ht⟩,two_reads_injective hd he hy h⟩
  · rintro ⟨⟨p,hp⟩,hi⟩
    by_contra! h
    obtain ⟨_,N,hN⟩ := convergence_forces_landing hd he h hp
    have hh (j : ℕ) (hj : N ≤ j) : reading y j = (shade p).imI := by
      rw [reading,expose_axis,hN j hj]
    exact (Nat.ne_of_lt (Nat.lt_succ_self N)) (hi (by
      change (reading y N, reading y (N+1)) = (reading y (N+1),reading y (N+1+1))
      rw [hh N le_rfl,hh (N+1) (by omega),hh (N+1+1) (by omega)]))


/-- Entire extension in L of a single exposed i-coordinate on L=iy.
    Away from this axis it is an auxiliary complex function. -/
def extended (L : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => Complex.cos (-Complex.I*L*((capOrbit L n).1+(capOrbit L n).2))

theorem extension_eq (y : ℝ) (n : ℕ) :
    extended (Complex.I*y) n = ↑(reading y n) := by
  rw [reading_eq]
  cases n with
  | zero => simp [extended,above]
  | succ n =>
    rw [extended,above_pair,Complex.ofReal_cos]
    congr 1
    rw [above]
    apply Complex.ext <;>
      simp only [up,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
        Complex.exp_re,Complex.exp_im,Complex.add_re,Complex.add_im,Complex.neg_im,
        Complex.neg_re] <;> ring

def readPair (L : ℂ) (n : ℕ) := (extended L n,extended L (n+1))

theorem readPair_entire (n : ℕ) :
    AnalyticOnNhd ℂ (fun L => readPair L n) Set.univ := by
  have h (k : ℕ) : Differentiable ℂ (fun L => extended L k) := by
    cases k with
    | zero => exact differentiable_const _
    | succ k =>
      have hp := Complex.analyticOnNhd_univ_iff_differentiable.mp (entire_cap k)
      have hL : Differentiable ℂ (fun L : ℂ => L) := differentiable_id
      exact (((differentiable_const (-Complex.I)).mul hL).mul (hp.fst.add hp.snd)).ccos
  exact Complex.analyticOnNhd_univ_iff_differentiable.mpr ((h n).prodMk (h (n+1)))

/-- Simultaneous separation at every pair of times on the real height axis,
    with at most countably many exceptional heights. -/
theorem two_reads_countable :
    Set.Countable {y : ℝ | ¬Function.Injective
      (fun n => (reading y n,reading y (n+1)))} := by
  obtain ⟨d,⟨hd,he⟩,_⟩ := existsUnique_dottie
  have hpair (y : ℝ) (n m : ℕ) :
      readPair (Complex.I*y) n = readPair (Complex.I*y) m ↔
      (reading y n,reading y (n+1)) = (reading y m,reading y (m+1)) := by
    simp [readPair,extension_eq]
  have ht : Function.Injective (readPair (Complex.I*↑(exp (-sin d)))) :=
    fun n m heq => tip_two_reads_injective hd he ((hpair _ n m).mp heq)
  refine ((collision_set (f:=readPair) readPair_entire ht).image Complex.im).mono ?_
  intro y hy
  change ¬Function.Injective (fun n => (reading y n,reading y (n+1))) at hy
  unfold Function.Injective at hy
  push Not at hy
  obtain ⟨n,m,h1,h2⟩ := hy
  exact ⟨Complex.I*y,⟨n,m,h2,(hpair y n m).mpr h1⟩,by simp⟩

#print axioms extension_eq
#print axioms readPair_entire
#print axioms two_reads_countable

/-- A single exposed component bounds the physical distance at the neutral tip.
    No input time or limit quaternion occurs in the constants. -/
theorem calibrate {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    let y := exp (-sin d)
    let h := reading y n - cos (2*d)
    let E := y * ‖capOrbit (Complex.I*y) n - phasePair d‖
    h/4 ≤ E ∧ E ≤ 8*h := by
  have hc : cos d ≠ 0 := by rw [← he]; exact hd.1.ne'
  have hq : eccentricity d = 1 := by unfold eccentricity; rw [← he,div_self hd.1.ne']
  have hd' : d ≤ 3/4 := by
    by_contra! h
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 3/4)
      (by linarith [hd.2,pi_pos]) h.le
    have h2 := (abs_le.mp (cos_bound (x:=(3:ℝ)/4) (by norm_num))).2
    norm_num at h2
    linarith
  have hsin : 3/5 ≤ sin d := by
    have hh := sin_sq_add_cos_sq d
    rw [← he] at hh
    nlinarith [hd.1,(tip_trig hd he).1]
  let b := (track d n).im
  have hb : 0 ≤ b := (in_sector hd.1 hd.2 n).1
  have hbd : b ≤ d := (in_sector hd.1 hd.2 n).2.1
  have ht : d-b ≤ cos (2*b)-cos (2*d) := by
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=d) (y:=b+d)
      (by linarith [hd.1,pi_pos]) (by linarith [pi_gt_three]) (by linarith)
    have h2 : 5/6*(d-b) ≤ sin (d-b) := by
      have hg : (d-b)^2 ≤ 1 := by nlinarith
      linarith only [Real.sin_ge_sub_cube (x:=d-b) (by linarith),
        mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hbd)]
    rw [Real.cos_sub_cos,show (2*b+2*d)/2=b+d by ring,
        show (2*b-2*d)/2=-(d-b) by ring,Real.sin_neg]
    linarith only [mul_le_mul (hsin.trans h1) h2 (by linarith : 0 ≤ 5/6*(d-b))
      (by linarith : 0 ≤ sin (b+d))]
  have hhi : cos (2*b)-cos (2*d) ≤ 2 * D d n := by
    have hu := (abs_le.mp (abs_cos_sub_cos_le (2*b) (2*d))).2
    rw [abs_of_nonpos (by linarith : 2*b-2*d ≤ 0)] at hu
    have hh := Complex.im_le_norm (point d-track d n)
    rw [norm_sub_rev,Complex.sub_im] at hh
    have h3 : d-b ≤ D d n := hh
    linarith
  have hphys := physical_distance (u:=d) hc n
  rw [parameter,(dottie_fixed_multiplier hd he).2.2,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hphys
  have hr : reading (exp (-sin d)) n = cos (2*b) := by
    rw [← (dottie_fixed_multiplier hd he).2.2,reading,expose_axis]
    change (shade (capOrbit (parameter d) n)).imI = _
    rw [physical]
    have h : shade (Complex.exp (track d n), star (Complex.exp (track d n))) = axisDir b :=
      shade_center _ _
    rw [h]
    rfl
  dsimp only
  rw [hr,← hphys]
  have hg := reverse_gain hd.1 hd.2 he.le n
  rw [hq,one_mul] at hg
  have hw := dstep hd.1 hd.2 he.le n
  constructor
  · linarith only [hhi,hg,mul_le_mul_of_nonneg_left hw.2.2
      (show 0 ≤ D d (n+1) from norm_nonneg _)]
  · have hl : D d n ≤ 8*(d-b) := (barrier hd he n).1
    linarith only [hw.2.1,hl,ht]

#print axioms calibrate

#print axioms collision_set
#print axioms center_injective
#print axioms two_reads_injective
#print axioms selection
#print axioms read_state
#print axioms tip_two_reads_injective

#print axioms tip_injective
#print axioms entire_cap
#print axioms repeated_parameters
#print axioms above_countable
end Cap
end
