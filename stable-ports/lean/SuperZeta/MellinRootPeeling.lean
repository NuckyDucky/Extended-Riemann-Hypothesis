import SuperZeta.CorrectionHighBand
import SuperZeta.QuarterLine.QuartetShiftBoundsApplied
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Extracting the positive-quadrant cosine roots from the actual unit-coupling
relative Mellin function on Re(s)=1/4.  The index in this file is zero-based. -/
namespace SuperZeta.MellinRootPeeling
noncomputable section
open Complex Filter Set QuartetShiftContinuation
open scoped ComplexConjugate Topology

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

/-- Successive positive-quadrant roots have strictly decreasing arguments. -/
theorem angle_order : StrictAnti (fun n => (upper n).arg) := by
  intro n m h
  have yn := (UnitSpectrum.levelHeight_spec n).1
  have ym := (UnitSpectrum.levelHeight_spec m).1
  have hl : (9/5:ℝ) ≤ UnitSpectrum.levelHeight n := by
    linarith [QuartetLeading.height_interval.1, heights.monotone (Nat.zero_le n)]
  have hx := slope_order hl (heights h)
  have hn := upper_re_pos n
  have hm := upper_re_pos m
  change (upper m).arg < (upper n).arg
  rw [arg_formula hm, arg_formula hn]
  apply Real.arctan_strictMono
  apply (div_lt_div_iff₀ hm hn).mpr
  have := (div_lt_div_iff₀ yn ym).mp hx
  change UnitSpectrum.levelHeight m * RootBounds.x (UnitSpectrum.levelHeight n) <
    UnitSpectrum.levelHeight n * RootBounds.x (UnitSpectrum.levelHeight m)
  linarith only [this]

private lemma angle_pos (n : ℕ) : 0 < (upper n).arg := by
  rw [arg_formula (upper_re_pos n), ← Real.arctan_zero]
  exact Real.arctan_strictMono (div_pos (UnitSpectrum.levelHeight_spec n).1 (upper_re_pos n))

private lemma abs_arg {z : ℂ} (hz : 0 < z.re) :
    |z.arg| = Real.arctan (|z.im|/z.re) := by
  rw [arg_formula hz]
  by_cases h : 0 ≤ z.im
  · have ha : 0 ≤ Real.arctan (z.im/z.re) := by
      simpa using Real.arctan_strictMono.monotone (div_nonneg h hz.le)
    rw [abs_of_nonneg h,abs_of_nonneg ha]
  · have hi := lt_of_not_ge h
    rw [abs_of_neg hi,neg_div,Real.arctan_neg,abs_of_neg
      (by simpa using Real.arctan_strictMono (div_neg_of_neg_of_pos hi hz))]

private lemma sector_variation {s z : ℂ} {n : ℕ} (hn : 0 < n) (hs : 0 ≤ s.re)
    (hz : (n:ℝ) ≤ z.re) :
    ‖z^(-2*s) - ((Real.pi*n:ℝ):ℂ)^(-2*s)‖ ≤
      2*‖s‖ * (n:ℝ)^(-2*s.re-1) * Real.exp (2 * |z.arg| * |s.im|) *
        ‖z-((Real.pi*n:ℝ):ℂ)‖ := by
  let r : ℂ := ((Real.pi*n:ℝ):ℂ)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr : (n:ℝ) ≤ r.re := by
    change (n:ℝ) ≤ Real.pi*n
    nlinarith only [mul_nonneg (show 0≤Real.pi-1 by linarith [Real.pi_gt_three]) hn'.le]
  have geometry {w : ℂ} (hw : w ∈ segment ℝ r z) :
      (n:ℝ) ≤ w.re ∧ |w.arg| ≤ |z.arg| := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hw
    have hreal : (n:ℝ) ≤ a*r.re + b*z.re := by
      nlinarith only [mul_le_mul_of_nonneg_left hr ha, mul_le_mul_of_nonneg_left hz hb,
        congrArg (fun v : ℝ => v*n) hab]
    have hre : (a • r+b • z).re=a*r.re+b*z.re := by simp
    have hwpos : 0 < (a • r + b • z).re := by rw [hre]; linarith
    refine ⟨by rwa [hre], ?_⟩
    rw [abs_arg hwpos, abs_arg (hn'.trans_le hz)]
    apply Real.arctan_strictMono.monotone
    apply (div_le_div_iff₀ hwpos (hn'.trans_le hz)).mpr
    simp only [add_im, smul_im, r, ofReal_im, smul_eq_mul, mul_zero, zero_add,
      abs_mul, abs_of_nonneg hb, hre]
    change _ ≤ |z.im| * (a*(Real.pi*n)+b*z.re)
    nlinarith only [mul_nonneg (abs_nonneg z.im) (show 0 ≤ a*(Real.pi*n) by positivity)]
  have slit {w : ℂ} (hw : w ∈ segment ℝ r z) : w ∈ slitPlane :=
    Or.inl (hn'.trans_le (geometry hw).1)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ) (s:=segment ℝ r z)
    (fun w hw => (Complex.hasStrictDerivAt_cpow_const (c:=-2*s) (slit hw)).hasDerivAt.differentiableAt)
    _ (convex_segment _ _) (left_mem_segment ..) (right_mem_segment ..)
  intro w hw
  rw [Complex.deriv_cpow_const (slit hw), norm_mul, norm_mul, norm_neg]
  norm_num only [Complex.norm_ofNat]
  obtain ⟨hwre,hwarg⟩ := geometry hw
  have hw0 : w ≠ 0 := by intro e; simp [e] at hwre; linarith
  rw [Complex.norm_cpow_of_ne_zero hw0, div_eq_mul_inv, ← Real.exp_neg]
  have pre : (-2*s-1).re = -2*s.re-1 := by simp [mul_re]
  have pim : (-2*s-1).im = -2*s.im := by simp [mul_im]
  rw [pre,pim, mul_assoc (2*‖s‖)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hn' (hwre.trans (re_le_norm w)) (by linarith))
    _ (by positivity) (by positivity)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hwarg (abs_nonneg s.im)
  rw [← abs_mul] at h
  nlinarith only [le_abs_self (w.arg*s.im),h]

/-- One Fourier exponential contributed by an upper root. -/
def mode (n : ℕ) (T : ℝ) : ℂ := (upper n)^(-2*quarter T)

/-- The actual Mellin reading after removing exactly the first N upper roots. -/
def residual (N : ℕ) (T : ℝ) : ℂ :=
  Reference.entireCorrection 1 (quarter T) - ∑ n ∈ Finset.range N, mode n T

theorem peel (n : ℕ) (T : ℝ) : residual (n+1) T = residual n T - mode n T := by
  simp only [residual, Finset.sum_range_succ]; ring

/-- The conjugate of the removed root contributes its own mode. The paired reference has multiplicity two. -/
def conjugateAndReference (n : ℕ) (s : ℂ) : ℂ :=
  (conj (upper n))^(-2*s) - 2*(reference n)^(-2*s)

/-- The real fold root and the zeta reference terms left over from the paired series. -/
def realAndZetaTerms (s : ℂ) : ℂ :=
  (UnitSpectrum.dottie:ℂ)^(-2*s) + 2*(Real.pi:ℂ)^(-2*s)*riemannZeta (2*s)
    - Spectrum.riemannFactor s * riemannZeta (2*s)

theorem finite_decomposition (N : ℕ) (T : ℝ) (hT : 1 ≤ |T|) :
    residual N T = realAndZetaTerms (quarter T) + (∑ n ∈ Finset.range N, conjugateAndReference n (quarter T)) +
      ∑' n, levelDiff (n+N) (quarter T) := by
  let s := quarter T
  have hs : Summable (fun n => levelDiff n s) :=
    (summable_nat_add_iff 1).mp (levelDiff_summable_window (quarter_mem T))
  have hi := quarter_identity T hT
  change Reference.entireCorrection 1 s + Spectrum.riemannFactor s * riemannZeta (2*s) =
    (UnitSpectrum.dottie:ℂ)^(-2*s) + 2*(Real.pi:ℂ)^(-2*s)*riemannZeta (2*s) +
      ∑' n, levelDiff n s at hi
  rw [← hs.sum_add_tsum_nat_add N] at hi
  have hf : (∑ n ∈ Finset.range N, levelDiff n s) =
      (∑ n ∈ Finset.range N, mode n T) + ∑ n ∈ Finset.range N, conjugateAndReference n s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [levelDiff, mode, conjugateAndReference, s]; ring
  rw [hf] at hi
  change Reference.entireCorrection 1 s - _ = realAndZetaTerms s + _ + _
  unfold realAndZetaTerms
  linear_combination hi

private lemma weighted_tail (N : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ‖∑' n, levelDiff (n+(N+1)) (quarter T)‖ ≤
      48*‖quarter T‖*Real.exp (2*(upper (N+1)).arg*T) := by
  let s := quarter T
  let E := Real.exp (2*(upper (N+1)).arg*T)
  let B := 4*‖s‖*E
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let g (n : ℕ) : ℂ := if N ≤ n then levelDiff (n+1) s else 0
  have bound (n : ℕ) : ‖g n‖ ≤ B * QuartetShiftBounds.quarterWeight ((n:ℝ)+2) := by
    have hn0 : (0:ℝ) < (n:ℝ)+2 := by positivity
    have hlog := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+2)
    by_cases hn : N ≤ n
    · simp only [g, if_pos hn]
      let k := n+2
      let t := UnitSpectrum.levelHeight (n+1)
      let z := upper (n+1)
      have hk : 2 ≤ k := by dsimp [k]; omega
      have ht := (UnitSpectrum.levelHeight_spec (n+1)).1
      have he : QuartetRadius.level t = 2*Real.pi*(k:ℝ) := by
        simpa [t,k, Nat.cast_add,add_assoc, one_add_one_eq_two] using (UnitSpectrum.levelHeight_spec (n+1)).2
      have hz : (k:ℝ) ≤ z.re := RootBounds.x_lower (by omega) he
      have harg := angle_order.antitone (show N+1 ≤ n+1 by omega)
      have refEq : reference (n+1) = ((Real.pi*k:ℝ):ℂ) := by
        unfold reference k; push_cast; ring
      have each {v : ℂ} (vr : v.re = z.re) (vi : |v.im| = t) :
          ‖v^(-2*s) - reference (n+1)^(-2*s)‖ ≤
            2*‖s‖*(k:ℝ)^(-(3/2):ℝ)*E*(4+Real.log k) := by
        have av : |v.arg| = z.arg := by
          rw [abs_arg (vr ▸ upper_re_pos (n+1)),arg_formula (upper_re_pos (n+1)),vr,vi]
          rfl
        have hv := sector_variation (s:=s) (z:=v) (n:=k) (by omega)
          (by norm_num [s,quarter]) (vr ▸ hz)
        have hv' := QuartetShiftBounds.span hk ht he vr vi
        rw [refEq]
        apply hv.trans
        rw [av,show -2*s.re-1 = -(3/2:ℝ) by norm_num [s,quarter],
          show |s.im|=T from abs_of_nonneg hT]
        gcongr
        apply Real.exp_le_exp.mpr
        change 2*(upper (n+1)).arg*T ≤ 2*(upper (N+1)).arg*T
        nlinarith only [mul_le_mul_of_nonneg_right harg hT]
      have v := each (v:=z) rfl (abs_of_pos ht)
      have w := each (v:=conj z) (by simp) (by rw [Complex.conj_im,abs_neg]; exact abs_of_pos ht)
      have eqn : levelDiff (n+1) s =
          (z^(-2*s)-reference (n+1)^(-2*s))+(conj z^(-2*s)-reference (n+1)^(-2*s)) := by
        unfold levelDiff; dsimp [z]; ring
      rw [eqn]
      apply (norm_add_le _ _).trans ((add_le_add v w).trans_eq ?_)
      dsimp [B,k,QuartetShiftBounds.quarterWeight]
      push_cast
      ring
    · simp only [g,if_neg hn,norm_zero]
      unfold QuartetShiftBounds.quarterWeight
      positivity
  obtain ⟨hs,ht⟩ := QuartetShiftBounds.sum_high_quartets hB bound
  have hsplit := hs.sum_add_tsum_nat_add N
  have hpref : ∑ i ∈ Finset.range N, g i = 0 := Finset.sum_eq_zero
    (fun i hi => if_neg (Nat.not_le.mpr (Finset.mem_range.mp hi)))
  rw [hpref,zero_add] at hsplit
  have tailEq : (∑' n, g (n+N)) = ∑' n, levelDiff (n+(N+1)) s := by
    apply tsum_congr
    intro n
    simp only [g,if_pos (Nat.le_add_left N n),Nat.add_assoc]
  rw [← hsplit,tailEq] at ht
  exact ht.trans_eq (by dsimp [B,E,s]; ring)

private lemma mode_norm (n : ℕ) (T : ℝ) :
    ‖mode n T‖ = ‖upper n‖^(-(1/2):ℝ) * Real.exp (2*(upper n).arg*T) := by
  have hn : upper n ≠ 0 := by intro e; have h := upper_re_pos n; simp [e] at h
  rw [mode, show -2*quarter T = -(2*quarter T) by ring, Spectrum.quartet_mode_norm hn]
  change ‖upper n‖^(-(2*(1/4)):ℝ) * Real.exp (2*T*(upper n).arg) = _
  rw [show -(2*(1/4):ℝ) = -(1/2) by norm_num,
    show 2*T*(upper n).arg = 2*(upper n).arg*T by ring]

private lemma sibling_bound (n : ℕ) (T : ℝ) (hT : 0 ≤ T) : ‖conjugateAndReference n (quarter T)‖ ≤ 3 := by
  let s := quarter T
  have hn := upper_re_pos n
  have hnorm : 1 ≤ ‖upper n‖ := by
    have h := RootBounds.x_lower (Nat.succ_pos n) (by simpa using (UnitSpectrum.levelHeight_spec n).2)
    have hreal : ((n+1:ℕ):ℝ) ≤ (upper n).re := h
    exact (by exact_mod_cast (Nat.succ_pos n) : (1:ℝ) ≤ (n+1:ℕ)).trans (hreal.trans (re_le_norm _))
  have cn : conj (upper n) ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have angle := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hn)
  have ca : (conj (upper n)).arg = -(upper n).arg := by
    rw [Complex.arg_conj,if_neg (by linarith [Real.pi_pos] : (upper n).arg ≠ Real.pi)]
  have low : ‖conj (upper n)^(-2*s)‖ ≤ 1 := by
    rw [show -2*s=-(2*s) by ring, Spectrum.quartet_mode_norm cn,ca,Complex.norm_conj]
    apply mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hnorm (by norm_num [s,quarter]))
      (Real.exp_pos _).le
    apply Real.exp_le_one_iff.mpr
    change 2*T * -(upper n).arg ≤ 0
    nlinarith only [mul_nonneg hT (angle_pos n).le]
  have refGe : 1 ≤ Real.pi*((n:ℝ)+1) := by
    nlinarith only [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α:=ℝ) n)]
  have ref : ‖reference n ^ (-2*s)‖ ≤ 1 := by
    rw [reference,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos refGe (by norm_num [s,quarter,Complex.mul_re])
  unfold conjugateAndReference
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_ofNat]
  linarith

private lemma common_bound (T : ℝ) (hT : 100 ≤ T) : ‖realAndZetaTerms (quarter T)‖ ≤ 50*(T+2) := by
  let s := quarter T
  have hn : ‖s‖ ≤ T+1 := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    change ‖s‖ ≤ |(1/4:ℝ)| + |T| at h
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4), abs_of_nonneg (by linarith : 0 ≤ T)] at h
    linarith
  have hz := QuarterEuler.zeta_half_bound (w:=2*s) (by norm_num [s,quarter,Complex.mul_re])
    (by norm_num [s,quarter,Complex.mul_im]; linarith)
  rw [norm_mul,Complex.norm_ofNat] at hz
  have hp := QuartetLeading.pi_power_le T
  change ‖(Real.pi:ℂ)^(-2*s)‖ ≤ 1 at hp
  have hp' : ‖2*(Real.pi:ℂ)^(-2*s)‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_ofNat]; linarith
  have hz' := mul_le_mul hp' hz (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [← norm_mul] at hz'
  have hd := QuartetLeading.dottie_power_le T
  have href := CorrectionHighBand.reference_bound (s:=s) (by norm_num [s,quarter])
    (by norm_num [s,quarter]) hT
  change ‖(UnitSpectrum.dottie:ℂ)^(-2*s) + 2*(Real.pi:ℂ)^(-2*s)*riemannZeta (2*s) -
    Spectrum.riemannFactor s * riemannZeta (2*s)‖ ≤ _
  have hd' : ‖(UnitSpectrum.dottie:ℂ)^(-2*s)‖ ≤ 2 := hd
  change _ ≤ 36*T+48 at href
  apply (norm_sub_le _ _).trans
  linarith [norm_add_le ((UnitSpectrum.dottie:ℂ)^(-2*s)) (2*(Real.pi:ℂ)^(-2*s)*riemannZeta (2*s))]

private lemma residual_bound (n : ℕ) (T : ℝ) (hT : 100 ≤ T) :
    ‖residual (n+1) T‖ ≤ (100 + 3*((n:ℝ)+1))*(T+2)*Real.exp (2*(upper (n+1)).arg*T) := by
  let s := quarter T
  let E := Real.exp (2*(upper (n+1)).arg*T)
  have ht : 0 ≤ T := by linarith
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (angle_pos _).le) ht)
  have hq : ‖s‖ ≤ T+1 := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    change ‖s‖ ≤ |(1/4:ℝ)| + |T| at h
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4), abs_of_nonneg ht] at h
    linarith
  have hfinite : ‖∑ i ∈ Finset.range (n+1), conjugateAndReference i s‖ ≤ ((n:ℝ)+1)*3 := by
    apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (n+1)) => sibling_bound i T ht)).trans_eq (by simp)
  have htail := weighted_tail n T ht
  change _ ≤ 48*‖s‖*E at htail
  rw [finite_decomposition (n+1) T (by linarith [le_abs_self T])]
  apply (norm_add_le _ _).trans
  have hbase := (norm_add_le (realAndZetaTerms s) (∑ i ∈ Finset.range (n+1), conjugateAndReference i s)).trans
    (add_le_add (common_bound T hT) hfinite)
  calc
    _ ≤ (50*(T+2)+((n:ℝ)+1)*3) + 48*‖s‖*E := add_le_add hbase htail
    _ ≤ (50*(T+2)+((n:ℝ)+1)*3)*E + 48*(T+1)*E := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) hE
    _ ≤ _ := by
      change _ ≤ (100+3*((n:ℝ)+1))*(T+2)*E
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith only [Nat.cast_nonneg (α:=ℝ) n,ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht]

def angleGap (n : ℕ) : ℝ := 2*((upper n).arg - (upper (n+1)).arg)
def boundConstant (n : ℕ) : ℝ := (100+3*((n:ℝ)+1)) / ‖upper n‖^(-(1/2):ℝ)

theorem gap_pos (n : ℕ) : 0 < angleGap n := by
  have h := angle_order (Nat.lt_succ_self n)
  change (upper (n+1)).arg < (upper n).arg at h
  unfold angleGap; linarith

/-- At every finite rank the relative error has an exponential bound governed by
the angular gap to the next root. No external estimates enter as hypotheses. -/
theorem relative_error_bound (n : ℕ) {T : ℝ} (hT : 100 ≤ T) :
    ‖residual n T / mode n T - 1‖ ≤
      boundConstant n * ((T+2) * Real.exp (-(angleGap n)*T)) := by
  have hu : 0 < ‖upper n‖ := (upper_re_pos n).trans_le (re_le_norm _)
  have hc := Real.rpow_pos_of_pos hu (-(1/2):ℝ)
  have hn : mode n T ≠ 0 := norm_pos_iff.mp (by rw [mode_norm]; positivity)
  rw [show residual n T / mode n T - 1 = residual (n+1) T / mode n T by
    rw [peel]; field_simp, norm_div,mode_norm, div_le_iff₀ (mul_pos hc (Real.exp_pos _))]
  apply (residual_bound n T hT).trans_eq
  unfold boundConstant angleGap
  have e : Real.exp (-(2*((upper n).arg - (upper (n+1)).arg))*T) *
      Real.exp (2*(upper n).arg*T) = Real.exp (2*(upper (n+1)).arg*T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← e]
  generalize Real.exp (-(2*((upper n).arg - (upper (n+1)).arg))*T) = a
  generalize Real.exp (2*(upper n).arg*T) = b
  generalize hh : ‖upper n‖^(-(1/2):ℝ) = c at hc ⊢
  field_simp [hc.ne'] <;> ring

/-- The Mellin residual divided by the next individual upper-root power tends to one. -/
theorem recover_each_root (n : ℕ) :
    Tendsto (fun T : ℝ => residual n T / mode n T) atTop (𝓝 1) := by
  have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) _ (gap_pos n)
  have h₀ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) _ (gap_pos n)
  simp only [Real.rpow_one,Real.rpow_zero,one_mul] at h₁ h₀
  have h := (h₁.add (h₀.const_mul 2)).const_mul (boundConstant n)
  simp only [mul_zero,add_zero] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (100:ℝ), h.eventually_lt_const hε] with T hT hsmall
  rw [dist_eq_norm]
  apply (relative_error_bound n hT).trans_lt
  convert hsmall using 1
  ring

/-- The rate of change of the root mode with respect to the imaginary coordinate of s. -/
def shiftRate (n : ℕ) : ℂ := -2*Complex.I*Complex.log (upper n)

private lemma mode_ne (n : ℕ) (T : ℝ) : mode n T ≠ 0 := by
  apply norm_pos_iff.mp
  rw [mode_norm]
  exact mul_pos (Real.rpow_pos_of_pos ((upper_re_pos n).trans_le (re_le_norm _)) _) (Real.exp_pos _)

private lemma mode_shift (n : ℕ) (T h : ℝ) :
    mode n (T+h) = mode n T * Complex.exp (shiftRate n*(h:ℂ)) := by
  have hn : upper n ≠ 0 := by intro e; have hh := upper_re_pos n; simp [e] at hh
  have hs : quarter (T+h) = quarter T + (h:ℂ)*Complex.I := by apply Complex.ext <;> simp [quarter]
  rw [mode,mode,hs,Complex.cpow_def_of_ne_zero hn,Complex.cpow_def_of_ne_zero hn,← Complex.exp_add]
  congr 1
  unfold shiftRate
  ring

/-- Two residual readings a fixed height increment apart recover the next
root's complex exponential response, with no model root in the quotient. -/
theorem residual_shift_limit (n : ℕ) (h : ℝ) :
    Tendsto (fun T : ℝ => residual n (T+h) / residual n T) atTop
      (𝓝 (Complex.exp (shiftRate n*(h:ℂ)))) := by
  let k := Complex.exp (shiftRate n*(h:ℂ))
  have shifted := (recover_each_root n).comp (tendsto_atTop_add_const_right atTop h tendsto_id)
  have hc := (shifted.div (recover_each_root n) (by norm_num)).mul_const k
  simp only [div_one,one_mul] at hc
  apply hc.congr'
  filter_upwards [] with T
  change (residual n (T+h)/mode n (T+h))/(residual n T/mode n T)*k = _
  rw [mode_shift]
  change (residual n (T+h)/(mode n T*k))/(residual n T/mode n T)*k = _
  by_cases hr : residual n T = 0
  · simp [hr]
  · have hk : k ≠ 0 := Complex.exp_ne_zero _
    field_simp [hk,hr,mode_ne n T] <;> ring

/-- Read a root from a complex-valued signal using only its high-height ratios. -/
def readRoot (f : ℝ → ℂ) : ℂ :=
  Complex.exp (deriv (fun h : ℝ => limUnder atTop (fun T : ℝ => f (T+h)/f T)) 0 /
    (-2*Complex.I))

/-- Extract the actual classified root from the observed remainder. -/
theorem read_residual (n : ℕ) : readRoot (residual n) = upper n := by
  have E : (fun h : ℝ => limUnder atTop (fun T : ℝ => residual n (T+h)/residual n T)) =
      (fun h : ℝ => Complex.exp (shiftRate n*(h:ℂ))) := funext (fun h => (residual_shift_limit n h).limUnder_eq)
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (shiftRate n*z)) (shiftRate n) (0:ℂ) := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (shiftRate n)).cexp
  have hd' : HasDerivAt (fun h : ℝ => Complex.exp (shiftRate n*(h:ℂ))) (shiftRate n) 0 := by
    exact hd.comp_ofReal
  have hn : upper n ≠ 0 := by intro e; have hh := upper_re_pos n; simp [e] at hh
  rw [readRoot,E,hd'.deriv,shiftRate,mul_div_cancel_left₀ _ (show -2*Complex.I ≠ 0 by simp),Complex.exp_log hn]

/-- Start with the Mellin signal alone and repeat the same extraction operation. -/
def successiveReadings : ℕ → ℝ → ℂ
  | 0 => fun T => Reference.entireCorrection 1 (quarter T)
  | n+1 => fun T => successiveReadings n T - (readRoot (successiveReadings n))^(-2*quarter T)

theorem successive_eq_residual (n : ℕ) : successiveReadings n = residual n := by
  induction n with
  | zero => funext T; simp [successiveReadings,residual]
  | succ n ih =>
    funext T
    simp only [successiveReadings,ih,read_residual,peel,mode]

/-- The next root never has to be supplied to this recursion. -/
theorem recover_from_mellin_alone (n : ℕ) : readRoot (successiveReadings n) = upper n := by
  rw [successive_eq_residual,read_residual]

#print axioms angle_order
#print axioms peel
#print axioms finite_decomposition
#print axioms relative_error_bound
#print axioms recover_each_root
#print axioms residual_shift_limit
#print axioms read_residual
#print axioms recover_from_mellin_alone

end
end SuperZeta.MellinRootPeeling
