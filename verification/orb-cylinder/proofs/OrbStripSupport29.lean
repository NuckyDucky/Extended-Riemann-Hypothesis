import OrbStripConstants29
import OrbStripEdge29
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Sharp bounds for real linear functionals of exp z on the circle.
A minimum occurs at one angle. Two signs bracket this angle without
any inverse trigonometric evaluation. -/

noncomputable section
namespace OrbStrip
open Set Metric Real Filter
open scoped ComplexConjugate

def project (P Q : ℝ) (z : ℂ) : ℝ := P * (Complex.exp z).re - Q * (Complex.exp z).im
def projVal (P Q R t : ℝ) := exp (0.25 + R * cos t) *
  (P * cos (R * sin t) - Q * sin (R * sin t))
def phi (R t : ℝ) := t + R * sin t
def projSign (P Q R t : ℝ) := P * sin (phi R t) + Q * cos (phi R t)

theorem projVal_deriv (P Q R t : ℝ) :
    HasDerivAt (projVal P Q R)
      (-R * exp (0.25 + R * cos t) * projSign P Q R t) t := by
  have hn := ((Real.hasDerivAt_sin t).const_mul R)
  have hm := (((Real.hasDerivAt_cos t).const_mul R).const_add 0.25).exp
  have h := hm.mul ((hn.cos.const_mul P).sub (hn.sin.const_mul Q))
  convert h using 1
  · rfl
  unfold projSign phi
  simp only [Pi.sub_apply]
  rw [Real.sin_add,Real.cos_add]
  ring

variable {R P Q l h m : ℝ}

theorem phi_strict (hr : 0 < R) (hR : R < 1) : StrictMono (phi R) := by
  intro a b hab
  have h := (abs_le.mp (Real.abs_sin_sub_sin_le b a)).1
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  unfold phi
  linarith [mul_le_mul_of_nonneg_left h hr.le,
    mul_pos (sub_pos.mpr hR) (sub_pos.mpr hab)]

theorem sign_bracket (hr : 0 < R) (hR : R < 1) (hq : 0 < Q)
    (hl : 0 ≤ l) (hlh : l ≤ h) (hu : h ≤ π)
    (ha : 0 < projSign P Q R l) (hb : projSign P Q R h < 0)
    {t : ℝ} (ht : t ∈ Icc 0 π) (hz : projSign P Q R t = 0) :
    l ≤ t ∧ t ≤ h := by
  have hf := phi_strict hr hR
  have h0 : phi R 0 = 0 := by simp [phi]
  have hp : phi R π = π := by simp [phi]
  have ht0 : 0 < phi R t := by
    have : 0 ≤ phi R t := h0.symm.trans_le (hf.monotone ht.1)
    exact this.lt_of_ne (by intro e; simp [projSign,← e,hq.ne'] at hz)
  have htp : phi R t < π := by
    have : phi R t ≤ π := (hf.monotone ht.2).trans_eq hp
    exact this.lt_of_ne (by intro e; simp [projSign,e,hq.ne'] at hz)
  have hs := Real.sin_pos_of_pos_of_lt_pi ht0 htp
  have he (u : ℝ) : projSign P Q R u * sin (phi R t) = Q * sin (phi R t - phi R u) := by
    rw [Real.sin_sub]
    unfold projSign at hz ⊢
    linear_combination sin (phi R u) * hz
  constructor
  · by_contra! e
    have hneg := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (sub_nonpos.mpr (hf e).le)
      (show -π ≤ phi R t - phi R l by
        have hlp := (hf.monotone (hlh.trans hu)).trans_eq hp
        linarith)
    exact (not_le.mpr (mul_pos ha hs)) ((he l).trans_le
      (mul_nonpos_of_nonneg_of_nonpos hq.le hneg))
  · by_contra! e
    have hv := Real.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (hf e).le)
      (show phi R t - phi R h ≤ π by
        have hh0 := h0.symm.trans_le (hf.monotone (hl.trans hlh))
        linarith)
    exact (not_le.mpr (mul_neg_of_neg_of_pos hb hs)) ((mul_nonneg hq.le hv).trans_eq (he h).symm)

theorem projVal_eq (P Q R t : ℝ) :
    project P Q (centerPoint + (R:ℂ) * Complex.exp ((t:ℂ) * Complex.I)) =
      projVal P Q R t := by
  simp only [project, centerPoint, Complex.exp_re, Complex.exp_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    mul_one, Real.exp_zero, one_mul, projVal, show (1:ℝ)/4 = 0.25 by norm_num]
  ring

theorem projection_bound (hr : 0 < R) (hR : R < 1) (hq : 0 < Q)
    (hl : 0 ≤ l) (hlh : l ≤ h) (hu : h ≤ π)
    (ha : 0 < projSign P Q R l) (hb : projSign P Q R h < 0)
    (hv : ∀ t : ℝ, l ≤ t → t ≤ h → m ≤ projVal P Q R t)
    {z : ℂ} (hz : z ∈ sphere centerPoint R) : m ≤ project P Q z := by
  have hc : Continuous (project P Q) := by unfold project; fun_prop
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere centerPoint R).exists_isMinOn
    ⟨z,hz⟩ hc.continuousOn
  have him : 0 ≤ w.im := by
    by_contra! e
    have h1 : conj w ∈ sphere centerPoint R := by
      rw [mem_sphere,Complex.dist_conj_comm]
      simpa only [mem_sphere,centerPoint,Complex.conj_ofReal] using hw
    have h2 : project P Q w ≤ project P Q (conj w) := hmin h1
    simp only [project,Complex.exp_conj,Complex.conj_re, Complex.conj_im] at h2
    have h3 := (Complex.abs_im_le_norm (w-centerPoint))
    simp only [centerPoint,Complex.sub_im,Complex.ofReal_im,sub_zero] at h3
    rw [mem_sphere,dist_eq_norm_sub,centerPoint] at hw
    have h4 := Real.sin_neg_of_neg_of_neg_pi_lt e (by
      linarith [Real.pi_gt_three, (abs_le.mp (h3.trans_eq hw)).1])
    have h5 : (Complex.exp w).im < 0 := by
      rw [Complex.exp_im]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) h4
    linarith [mul_neg_of_pos_of_neg hq h5]
  let t := Complex.arg (w-centerPoint)
  have ht : t ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.mpr
    (by simpa only [centerPoint,Complex.sub_im,Complex.ofReal_im,sub_zero] using him),
    Complex.arg_le_pi _⟩
  have he : centerPoint + (R:ℂ) * Complex.exp ((t:ℂ) * Complex.I) = w := by
    rw [mem_sphere,dist_eq_norm_sub] at hw
    rw [← hw]
    unfold t
    rw [Complex.norm_mul_exp_arg_mul_I]
    ring
  have hmin' : IsLocalMin (projVal P Q R) t := by
    apply Eventually.of_forall
    intro u
    change projVal P Q R t ≤ projVal P Q R u
    rw [← projVal_eq,he,← projVal_eq]
    apply hmin
    rw [mem_sphere,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,
      Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hzero := hmin'.hasDerivAt_eq_zero (projVal_deriv P Q R t)
  have hh := (mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr hr.ne') (Real.exp_ne_zero _))
  obtain ⟨ha',hb'⟩ := sign_bracket hr hR hq hl hlh hu ha hb ht hh
  have hwt := hv t ha' hb'
  rw [← projVal_eq,he] at hwt
  exact hwt.trans (hmin hz)

end OrbStrip

#print axioms OrbStrip.projection_bound

/-! A support criterion for the return disk. The angular dependence
costs at most the norm times the angular displacement. The radial
margin more than compensates at slope 31/100. -/

noncomputable section
namespace OrbStrip
open Real Set

def radial (C n t : ℝ) := 2 * (C * exp t - n^2 * exp (-t))
def angular (L : ℂ) (t : ℝ) := L.re * cos t + L.im * sin t
def margin (C : ℝ) (L : ℂ) (A B : ℝ) := radial C ‖L‖ A + angular L B
def depth (d : ℝ) := 1 - Real.sin d / 2

theorem margin_eq {d : ℝ} (he : d = Real.cos d) (L z : ℂ) :
    margin (depth d) L (L * Complex.exp z).re (L * Complex.exp z).im =
      2 * exp (L * Complex.exp z).re * (diskRadius d ^ 2 - traceDist L z ^ 2) := by
  have hr : diskRadius d ^ 2 = depth d + 1/16 := by
    rw [diskRadius,shifted_sq]
    have h := Real.sin_sq_add_cos_sq d
    rw [← he] at h
    change (Real.sin d - 1 / 4)^2 + d^2 = _
    unfold depth
    linarith
  have hn (w : ℂ) : dist w centerPoint ^ 2 = ‖w‖^2 - w.re/2 + 1/16 := by
    rw [dist_eq_norm_sub, shifted_sq, plane_sq]
    ring
  have hre : (ret L z).re = exp (-(L * Complex.exp z).re) *
      angular L (L * Complex.exp z).im := by
    rw [ret,neg_mul,Complex.mul_re L,Complex.exp_re,Complex.exp_im,
      Complex.neg_re, Complex.neg_im, Real.cos_neg,Real.sin_neg,angular]
    ring
  rw [hr,traceDist,hn,hre,ret_norm,margin,radial,Real.exp_neg]
  field_simp
  ring

theorem margin_lt {d : ℝ} (he : d = Real.cos d) (L z : ℂ)
    (hm : 0 < margin (depth d) L (L * Complex.exp z).re (L * Complex.exp z).im) :
    traceDist L z < diskRadius d := by
  rw [margin_eq he] at hm
  have hh := pos_of_mul_pos_right hm (by positivity)
  have hn : 0 ≤ diskRadius d := norm_nonneg _
  nlinarith

theorem margin_le {d : ℝ} (he : d = Real.cos d) (L z : ℂ)
    (hm : 0 ≤ margin (depth d) L (L * Complex.exp z).re (L * Complex.exp z).im) :
    traceDist L z ≤ diskRadius d := by
  rw [margin_eq he] at hm
  have hh := nonneg_of_mul_nonneg_right hm (by positivity)
  have hn : 0 ≤ diskRadius d := norm_nonneg _
  nlinarith

theorem angular_eq (L : ℂ) (t : ℝ) :
    angular L t = ‖L‖ * cos (t - Complex.arg L) := by
  rw [Real.cos_sub, angular, mul_add]
  linear_combination -cos t * Complex.norm_mul_cos_arg L -
    sin t * Complex.norm_mul_sin_arg L

theorem angular_lip (L : ℂ) (t u : ℝ) :
    angular L u - angular L t ≤ ‖L‖ * |u-t| := by
  rw [angular_eq,angular_eq,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((le_abs_self _).trans (Real.abs_cos_sub_cos_le _ _)).trans_eq
    (by rw [sub_sub_sub_cancel_right])

theorem angular_mid {L : ℂ} {a b t v : ℝ} (hy : 0 ≤ L.im) (ha : 0 ≤ a)
    (hb : b ≤ π) (ht : a ≤ t) (ht' : t ≤ b)
    (h1 : v ≤ angular L a) (h2 : v ≤ angular L b) : v ≤ angular L t := by
  have hp := Complex.arg_nonneg_iff.mpr hy
  have hq := Complex.arg_le_pi L
  rcases le_total t (Complex.arg L) with h | h
  · refine h1.trans ?_
    rw [angular_eq,angular_eq,← cos_neg (a - _),← cos_neg (t - _)]
    exact mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
      (norm_nonneg _)
  · refine h2.trans ?_
    rw [angular_eq,angular_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
      (norm_nonneg _)

theorem radial_rise {C n t A : ℝ} (hC : 0.663 ≤ C) (hA : t ≤ A) :
    3.24*n*(A-t) ≤ radial C n A - radial C n t := by
  have hd (x : ℝ) : HasDerivAt (radial C n) (2*(C*exp x + n^2*exp (-x))) x := by
    have h := (((Real.hasDerivAt_exp x).const_mul C).sub
      (((hasDerivAt_id' x).neg.exp).const_mul (n^2))).const_mul 2
    simpa only [radial,mul_neg_one,mul_neg,sub_neg_eq_add,mul_one] using! h
  refine mul_sub_le_image_sub_of_le_deriv (fun x => (hd x).differentiableAt) ?_ hA
  intro x
  rw [(hd x).deriv, Real.exp_neg]
  apply le_of_mul_le_mul_right _ (Real.exp_pos x)
  have h : exp x ≠ 0 := Real.exp_ne_zero _
  rw [mul_assoc 2,add_mul, mul_assoc (n^2), inv_mul_cancel₀ h]
  nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (exp x)),
    sq_nonneg (n - 0.81*exp x)]

theorem radial_positive {C n N M k t : ℝ} (hC : 0.663 ≤ C) (hn : 0 ≤ n)
    (hnN : n ≤ N) (hN : 0 < N) (hM : 0 < M) (hsize : N ≤ M * exp t)
    (hk : 0 < 2*0.663 - 2*M^2 + k*M) :
    0 < radial C n t + k*N := by
  have hc := mul_le_mul_of_nonneg_left hsize (show 0 ≤ C by linarith)
  have hsq : n^2 * exp (-t) ≤ N * M := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left hsize hN.le]
  apply pos_of_mul_pos_left _ hM.le
  unfold radial
  linarith [mul_lt_mul_of_pos_right hk hN, mul_le_mul_of_nonneg_left hsq hM.le,
    mul_le_mul_of_nonneg_right hC hN.le]

theorem margin_band {C A B t a b N M k : ℝ} {L : ℂ}
    (hC : 0.663 ≤ C) (hy : 0 ≤ L.im) (ha : 0 ≤ a) (hb : b ≤ π)
    (hM : 0 < M) (hk : 0 < 2*0.663 - 2*M^2 + k*M)
    (hn : ‖L‖ ≤ N) (hN : 0 < N) (hsize : N ≤ M * exp t)
    (h1 : k*N ≤ angular L a) (h2 : k*N ≤ angular L b)
    (hA : t ≤ A) (hl : t + 0.31*a ≤ A + 0.31*B)
    (hu : t - 0.31*b ≤ A - 0.31*B) : 0 < margin C L A B := by
  have hr := radial_rise (n:=‖L‖) hC hA
  have hp := radial_positive hC (norm_nonneg L) hn hN hM hsize hk
  have hc (q : ℝ) (hq : k*N ≤ angular L q) (hd : 0.31*|q-B| ≤ A-t) :
      0 < margin C L A B := by
    have hdl := mul_le_mul_of_nonneg_left hd (norm_nonneg L)
    unfold margin
    linarith [angular_lip L B q, mul_nonneg (norm_nonneg L) (abs_nonneg (q-B))]
  rcases le_total a B with h | h
  · rcases le_total B b with h' | h'
    · unfold margin
      linarith [angular_mid hy ha hb h h' h1 h2,
        mul_nonneg (norm_nonneg L) (sub_nonneg.mpr hA)]
    · apply hc b h2
      rw [abs_of_nonpos (sub_nonpos.mpr h')]
      linarith
  · apply hc a h1
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

end OrbStrip

#print axioms OrbStrip.margin_eq
#print axioms OrbStrip.margin_band


/-! Interpolate support certificates between consecutive horizontal
parameters. The exponential is bounded below by one tangent line.
All other inequalities at a fixed input reduce to affine interpolation. -/

noncomputable section
namespace OrbStrip
open Set Metric Real
open scoped ComplexConjugate

def horiz (y x : ℝ) : ℂ := ⟨x,y⟩

structure Window where
  a : ℝ
  b : ℝ
  M : ℝ
  k : ℝ
  T : ℝ

def Window.ok (w : Window) : Prop :=
  0 ≤ w.a ∧ w.b ≤ π ∧ 0 < w.M ∧ 0 < 2*0.663 - 2*w.M^2 + w.k*w.M

def Row (w : Window) (y x t N : ℝ) (z : ℂ) : Prop :=
  ‖horiz y x‖ ≤ N ∧ N ≤ w.M * (exp w.T * (t - w.T + 1)) ∧
  w.k*N ≤ angular (horiz y x) w.a ∧ w.k*N ≤ angular (horiz y x) w.b ∧
  t ≤ project x y z ∧
  t + 0.31*w.a ≤ project (x + 0.31*y) (y - 0.31*x) z ∧
  t - 0.31*w.b ≤ project (x - 0.31*y) (y + 0.31*x) z

variable {w : Window} {x t N y x' t' N' r R : ℝ} {z : ℂ}

theorem Row.interpolate (h0 : Row w y x t N z) (h1 : Row w y x' t' N' z)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Row w y ((1-r)*x+r*x') ((1-r)*t+r*t') ((1-r)*N+r*N') z := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h0
  obtain ⟨ha',hb',hc',hd',he',hf',hg'⟩ := h1
  have hi {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') :
      (1-r)*a + r*a' ≤ (1-r)*b + r*b' :=
    add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr'))
      (mul_le_mul_of_nonneg_left h' hr)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ (hi ha ha')
    have eq : horiz y ((1-r)*x + r*x') =
        (((1-r:ℝ):ℂ) * horiz y x + (r:ℂ) * horiz y x') := by
      apply Complex.ext <;> simp only [horiz, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im,Complex.ofReal_im, Complex.ofReal_re] <;> ring
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hr')]
  · linarith only [hi hb hb']
  · unfold angular horiz at hc hc' ⊢
    linarith only [hi hc hc']
  · unfold angular horiz at hd hd' ⊢
    linarith only [hi hd hd']
  · unfold project at he he' ⊢
    linarith only [hi he he']
  · unfold project at hf hf' ⊢
    linarith only [hi hf hf']
  · unfold project at hg hg' ⊢
    linarith only [hi hg hg']

theorem Row.within {d : ℝ} (he : d = Real.cos d) (hd : 0.663 ≤ depth d)
    (hy : 0 < y) (hw : w.ok) (h : Row w y x t N z) :
    traceDist (horiz y x) z < diskRadius d := by
  obtain ⟨ha,hb,hM,hk⟩ := hw
  obtain ⟨hn,hs,h1,h2,hA,hl,hu⟩ := h
  have hN : 0 < N := by
    have hh := Complex.im_le_norm (horiz y x)
    exact lt_of_lt_of_le hy (hh.trans hn)
  have hs' : N ≤ w.M * exp t := by
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-w.T)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  apply margin_lt he
  refine margin_band hd hy.le ha hb hM hk hn hN hs' h1 h2 ?_ ?_ ?_
  · exact hA
  · simp only [horiz,Complex.mul_re,Complex.mul_im]
    unfold project at hl
    linarith only [hl]
  · simp only [horiz,Complex.mul_re,Complex.mul_im]
    unfold project at hu
    linarith only [hu]

theorem between_rows {d : ℝ} (he : d = Real.cos d) (hd : 0.663 ≤ depth d)
    (hy : 0 < y) (hw : w.ok) (h0 : Row w y x t N z) (h1 : Row w y x' t' N' z)
    (hx : x < x') {u : ℝ} (hu : x ≤ u) (hu' : u ≤ x') :
    traceDist (horiz y u) z < diskRadius d := by
  let q := (u-x)/(x'-x)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx.le)
  have hq' : q ≤ 1 := by
    unfold q
    rw [div_le_iff₀ (sub_pos.mpr hx)]
    linarith
  have h := h0.interpolate h1 hq hq'
  have hu'' : (1-q)*x + q*x' = u := by
    have hdq : q*(x'-x) = u-x := div_mul_cancel₀ _ (sub_pos.mpr hx).ne'
    linarith
  rw [hu''] at h
  exact h.within he hd hy hw

theorem strip_ranges {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = Real.cos d) :
    0.509863 ≤ radius d ∧ radius d ≤ 0.509864 ∧
    0.851876 ≤ diskRadius d ∧ diskRadius d ≤ 0.851877 ∧ 0.663 ≤ depth d := by
  obtain ⟨hl,hu,hl',hu'⟩ := strip_constants hd he
  have hh := Real.sin_sq_add_cos_sq d
  rw [← he] at hh
  have hs := shifted_sq (pole d)
  change diskRadius d ^ 2 = (Real.sin d - 1/4)^2 + d^2 at hs
  refine ⟨hl'.le,hu'.le,?_,?_,?_⟩
  · nlinarith [(disk_bounds hd he).1]
  · nlinarith
  · unfold depth
    linarith

theorem proj_cert {P Q m : ℝ} (l h : ℝ)
    (hz : z ∈ sphere centerPoint R)
    (hb : 0 < R ∧ R < 1 ∧ 0 < |Q| ∧ 0 ≤ l ∧ l ≤ h ∧ h ≤ 3.14159 ∧
      0 < projSign P |Q| R l ∧ projSign P |Q| R h < 0)
    (hv : ∀ u : ℝ, l ≤ u → u ≤ h → m ≤ projVal P |Q| R u) :
    m ≤ project P Q z := by
  obtain ⟨hr,hR,hq,hl,hlh,hu,ha,hb⟩ := hb
  have hp : (3.14159:ℝ) ≤ π := by linarith [Real.pi_gt_d6]
  have hm {u : ℂ} (hu' : u ∈ sphere centerPoint R) : m ≤ project P |Q| u :=
    projection_bound hr hR hq hl hlh (hu.trans hp) ha hb hv hu'
  rcases le_total 0 Q with hQ | hQ
  · simpa only [abs_of_nonneg hQ] using hm hz
  · have hz' : conj z ∈ sphere centerPoint R := by
      rw [mem_sphere,Complex.dist_conj_comm]
      simpa only [mem_sphere,centerPoint,Complex.conj_ofReal] using hz
    simpa only [abs_of_nonpos hQ,project,Complex.exp_conj,Complex.conj_re,Complex.conj_im,
      neg_mul_neg] using hm hz'

theorem row_cert
    (hs : 0 ≤ N ∧ x^2 + y^2 ≤ N^2 ∧ N ≤ w.M * (exp w.T * (t - w.T + 1)) ∧
      w.k*N ≤ x*cos w.a + y*sin w.a ∧ w.k*N ≤ x*cos w.b + y*sin w.b)
    (h0 : t ≤ project x y z)
    (hl : t + 0.31*w.a ≤ project (x + 0.31*y) (y - 0.31*x) z)
    (hu : t - 0.31*w.b ≤ project (x - 0.31*y) (y + 0.31*x) z) :
    Row w y x t N z := by
  refine ⟨?_,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2,h0,hl,hu⟩
  have hh : ‖horiz y x‖^2 = x^2 + y^2 := plane_sq _
  nlinarith [hs.1,hs.2.1]

end OrbStrip

#print axioms OrbStrip.between_rows
#print axioms OrbStrip.proj_cert
#print axioms OrbStrip.strip_ranges

set_option maxHeartbeats 1800000 in
theorem OrbStrip.verify00 {y R : ℝ} (h₁ : 0.509863 ≤ y) (h₂ : y ≤ 0.509864)
    (h₃ : 0.851876 ≤ R) (h₄ : R ≤ 0.851877)
    {z : ℂ} (hz : z ∈ Metric.sphere OrbStrip.centerPoint R) :
    OrbStrip.Row ⟨0.785, 1.095, 0.9832, 0.77, -0.341⟩ y 0.05 (-0.6076) 0.51231 z := by
  apply OrbStrip.row_cert
  · dsimp only
    dyadic_interval [prec := 30]
  · apply OrbStrip.proj_cert 0.96713 0.96726 hz
    · unfold OrbStrip.projSign OrbStrip.phi
      dyadic_interval [prec := 30]
    · intro u hu hu'
      unfold OrbStrip.projVal
      dyadic_interval [prec := 30]
  · apply OrbStrip.proj_cert 1.18107 1.1812 hz
    · unfold OrbStrip.projSign OrbStrip.phi
      dyadic_interval [prec := 30]
    · intro u hu hu'
      unfold OrbStrip.projVal
      dsimp only
      dyadic_interval [prec := 30]
  · apply OrbStrip.proj_cert 0.77299 0.77312 hz
    · unfold OrbStrip.projSign OrbStrip.phi
      dyadic_interval [prec := 30]
    · intro u hu hu'
      unfold OrbStrip.projVal
      dsimp only
      dyadic_interval [prec := 30]

#print axioms OrbStrip.verify00
