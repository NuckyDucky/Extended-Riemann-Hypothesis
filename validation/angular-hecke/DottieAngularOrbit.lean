import AngularHecke73
import SuperZeta.Dottie
import DedekindCofinalSignedRings
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
The fourth angular character at the Gaussian prime (8 + 3i) and the Dottie spire.
The first part uses the fixed phase pair of the reciprocal exponential map.
The second uses the spectral disk of the Dottie boundary theorem. Its test
function is an explicit argument, so all analyticity and sign hypotheses
appear in the statement. The power index counts powers of one prime ideal.
-/

namespace GaussianAngular73.DottieOrbit

open Complex Set
open SuperZeta SuperZeta.StirlingCorrection

noncomputable section

private theorem generator_ne : GaussianInt.toComplex generator ≠ 0 := by
  intro h
  have : generator = 0 := GaussianInt.toComplex_injective (by simpa only [map_zero] using h)
  exact (by decide : generator ≠ 0) this

/-- The actual infinite-order prime value, regarded as a point on the unit circle. -/
def primeMark : Circle :=
  ⟨angularFour (GaussianInt.toComplex generator), mem_sphere_zero_iff_norm.mpr (by
    simp [angularFour, norm_pow, Complex.norm_real,
      div_self (norm_ne_zero_iff.mpr generator_ne)])⟩

theorem prime_power_read (n : ℕ) :
    angularFour (GaussianInt.toComplex (generator ^ n)) = ((primeMark ^ n : Circle) : ℂ) := by
  induction n with
  | zero => simp [angularFour]
  | succ n ih =>
    rw [pow_succ, map_mul, angularFour_mul, ih, pow_succ, Circle.coe_mul]
    rfl

theorem primeMark_dense : DenseRange (fun n : ℕ => primeMark ^ n) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let a := e.symm primeMark
  have ha : AddCircle.toCircle a = primeMark := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact e.apply_symm_apply _
  have hinf : addOrderOf a = 0 := by
    by_contra h
    have he := congrArg (@AddCircle.toCircle 1) (addOrderOf_nsmul_eq_zero a)
    rw [AddCircle.toCircle_nsmul, AddCircle.toCircle_zero, ha] at he
    exact fourth_power_ne_one _ (Nat.pos_of_ne_zero h) (congrArg (fun z : Circle => (z : ℂ)) he)
  have hd := AddCircle.denseRange_zsmul_iff.mpr hinf
  have h := e.surjective.denseRange.comp hd e.continuous
  apply denseRange_zpow_iff_pow.mp
  simpa only [Function.comp_def, e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul, ha] using h

/-- Starting after any prescribed ideal power still gives dense directions. -/
theorem prime_tail_dense (N : ℕ) : DenseRange (fun n : ℕ => primeMark ^ (N + n)) := by
  let e := Homeomorph.mulLeft (primeMark ^ N)
  have h := e.surjective.denseRange.comp primeMark_dense e.continuous
  change DenseRange (fun n : ℕ => primeMark ^ N * primeMark ^ n) at h
  simpa only [pow_add] using h

private theorem angular_exp (z : ℂ) :
    angularFour (Complex.exp z) = (Circle.exp (4 * z.im) : ℂ) := by
  rw [angularFour, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub,
    ← Complex.exp_nat_mul, Circle.coe_exp]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The same angular observable applied to the actual two Dottie fixed phases. -/
theorem native_pair (u : ℝ) :
    angularFour (Dottie.phasePair u).1 = (Circle.exp (4 * u) : ℂ) ∧
    angularFour (Dottie.phasePair u).2 = (Circle.exp (-(4 * u)) : ℂ) := by
  change angularFour (Complex.exp (Dottie.upperLog u)) = _ ∧
    angularFour (Complex.exp (Dottie.lowerLog u)) = _
  simp [angular_exp, Dottie.upperLog, Dottie.lowerLog]

/-- Read the angle counterclockwise from 1 and divide out the fourth angular
power. This selects the original positive centerline branch. -/
def primePhase (n : ℕ) : ℝ := Circle.angleDiff 1 (primeMark ^ n) / 4

theorem primePhase_spec (n : ℕ) (hn : 0 < n) :
    primePhase n ∈ Ioo 0 (Real.pi / 2) ∧ Circle.exp (4 * primePhase n) = primeMark ^ n := by
  have hne : (1 : Circle) ≠ primeMark ^ n := by
    intro h
    exact fourth_power_ne_one n hn (congrArg (fun z : Circle => (z : ℂ)) h.symm)
  unfold primePhase
  refine ⟨⟨by linarith [Circle.angleDiff_pos hne],
    by linarith [Circle.angleDiff_lt_two_pi 1 (primeMark ^ n)]⟩, ?_⟩
  rw [show 4 * (Circle.angleDiff 1 (primeMark ^ n) / 4) = Circle.angleDiff 1 (primeMark ^ n) by ring]
  simpa only [mul_one] using (Circle.exp_angleDiff_mul (x := 1) (y := primeMark ^ n))

/-- Every nontrivial prime power locates exactly one parameter on the positive
centerline, and the original Dottie equation and multiplier hold there. -/
theorem primePhase_fixed_and_unique (n : ℕ) (hn : 0 < n) :
    let u := primePhase n
    Reciprocal.step (Dottie.parameter u) (Dottie.phasePair u) = Dottie.phasePair u ∧
    deriv (Reciprocal.scalarReturn (Dottie.parameter u)) (Dottie.phasePair u).1 =
      ((Dottie.eccentricity u ^ 2 : ℝ) : ℂ) ∧
    ∀ v ∈ Ioo 0 (Real.pi / 2), angularFour (Dottie.phasePair v).1 =
      angularFour (GaussianInt.toComplex (generator ^ n)) ↔ v = u := by
  obtain ⟨hu, hread⟩ := primePhase_spec n hn
  have hc : 0 < Real.cos (primePhase n) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  refine ⟨Dottie.centerline_fixed hc.ne', Dottie.centerline_multiplier hc.ne', ?_⟩
  intro v hv
  rw [(native_pair v).1, prime_power_read, ← hread]
  constructor
  · intro h
    have he : Circle.exp (4*v) = Circle.exp (4*primePhase n) := Subtype.ext h
    have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    have h₄ := hinj (x₁ := 4*v) (x₂ := 4*primePhase n)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ he
    linarith
  · rintro rfl
    rfl

private theorem phase_hits_interval (N : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ n ≥ N, ∃ u ∈ Ioo a b, primeMark ^ n = Circle.exp (4 * u) := by
  have hopen := isLocalHomeomorph_circleExp.isOpenMap _ (isOpen_Ioo (α := ℝ) (a := 4*a) (b := 4*b))
  have hne : (Circle.exp '' Ioo (4*a) (4*b)).Nonempty :=
    (Set.nonempty_Ioo.mpr (by linarith : 4*a < 4*b)).image _
  obtain ⟨k, v, hv, he⟩ := (prime_tail_dense N).exists_mem_open hopen hne
  refine ⟨N+k, Nat.le_add_right _ _, v/4, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
  rw [show 4 * (v / 4) = v by ring]
  exact he.symm

/-- Every open subinterval of the positive centerline contains a fixed phase
pair whose upper angular reading is exactly the value at a power of (8 + 3i). -/
theorem fixed_pair_in_every_interval (N : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi / 2) :
    ∃ n ≥ N, ∃ u ∈ Ioo a b,
      Reciprocal.step (Dottie.parameter u) (Dottie.phasePair u) = Dottie.phasePair u ∧
      angularFour (Dottie.phasePair u).1 =
        angularFour (GaussianInt.toComplex (generator ^ n)) := by
  obtain ⟨n, hn, u, hu, he⟩ := phase_hits_interval N hab
  have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hu.1, Real.pi_pos], hu.2.trans_le hb⟩
  exact ⟨n, hn, u, hu, Dottie.centerline_fixed hc.ne',
    (native_pair u).1.trans ((prime_power_read n).trans (congrArg (fun z : Circle => (z : ℂ)) he)).symm⟩

/-- Beyond every power index, there are prime-labeled Dottie fixed pairs as
close as prescribed on both sides of the fold. Their return multipliers are
strictly below and strictly above one, respectively. -/
theorem prime_powers_bracket_fold (N : ℕ) {ε d : ℝ} (hε : 0 < ε)
    (hd : d ∈ Ioo 0 (Real.pi / 2)) (hdcos : d = Real.cos d) :
    ∃ n ≥ N, ∃ m ≥ N,
      primePhase n ∈ Ioo (d-ε) d ∧ primePhase m ∈ Ioo d (d+ε) ∧
      Dottie.eccentricity (primePhase n) ^ 2 < 1 ∧ 1 < Dottie.eccentricity (primePhase m) ^ 2 := by
  let a := max 0 (d-ε)
  let b := min (d+ε) (Real.pi / 2)
  have had : a < d := max_lt hd.1 (by linarith)
  have hdb : d < b := lt_min (by linarith) hd.2
  obtain ⟨n, hn, u, hu, _, hur⟩ := fixed_pair_in_every_interval (N+1)
    (le_max_left 0 (d-ε)) had hd.2.le
  obtain ⟨m, hm, v, hv, _, hvr⟩ := fixed_pair_in_every_interval (N+1)
    hd.1.le hdb (min_le_right (d+ε) (Real.pi/2))
  have hu0 : 0 < u := lt_of_le_of_lt (le_max_left 0 _) hu.1
  have hvπ : v < Real.pi / 2 := hv.2.trans_le (min_le_right _ _)
  have huπ := hu.2.trans hd.2
  have hv0 := hd.1.trans hv.1
  have hun := ((primePhase_fixed_and_unique n (by omega)).2.2 u ⟨hu0, huπ⟩).mp hur
  have hvm := ((primePhase_fixed_and_unique m (by omega)).2.2 v ⟨hv0, hvπ⟩).mp hvr
  refine ⟨n, by omega, m, by omega, ?_⟩
  rw [← hun, ← hvm]
  have hcosu := Real.cos_pos_of_mem_Ioo (x := u) ⟨by linarith [Real.pi_pos], huπ⟩
  have hcosv := Real.cos_pos_of_mem_Ioo (x := v) ⟨by linarith [Real.pi_pos], hvπ⟩
  have hcd : d ∈ Icc 0 Real.pi := ⟨hd.1.le, by linarith [hd.2, Real.pi_pos]⟩
  have hcu := Real.strictAntiOn_cos (a := u) (b := d)
    ⟨hu0.le, by linarith [Real.pi_pos]⟩ hcd hu.2
  have hcv := Real.strictAntiOn_cos (a := d) (b := v)
    hcd ⟨hv0.le, by linarith [Real.pi_pos]⟩ hv.1
  have he₁ : Dottie.eccentricity u < 1 := (div_lt_one hcosu).mpr (by linarith [hu.2])
  have he₂ : 1 < Dottie.eccentricity v := (one_lt_div hcosv).mpr (by linarith [hv.1])
  have he₀ : 0 < Dottie.eccentricity u := div_pos hu0 hcosu
  exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) hu.1, hu.2⟩,
    ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩,
    by nlinarith [mul_pos (sub_pos.mpr he₁) (show 0 < 1 + Dottie.eccentricity u by linarith)],
    by nlinarith [mul_pos (sub_pos.mpr he₂) (show 0 < 1 + Dottie.eccentricity v by linarith)]⟩

/-- Translate and rescale a unit direction onto one observing circle. -/
def boundaryPoint (c : ℂ) (r : ℝ) (a : Circle) : ℂ := c + (r : ℂ) * (a : ℂ)

private theorem boundary_mem (c : ℂ) {r : ℝ} (hr : 0 < r) (a : Circle) :
    boundaryPoint c r a ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm]
  simp [boundaryPoint, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe]

private theorem onto_boundary (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere c r) : ∃ a : Circle, boundaryPoint c r a = z := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  let a : Circle := ⟨(z-c)/(r : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hz, hr.ne'])⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨a, ?_⟩
  change c + (r : ℂ) * ((z-c)/(r : ℂ)) = z
  field_simp
  ring

/-- A common signed bound on any tail of the arithmetic orbit is equivalent
to the same bound on the complete circle for a continuous boundary reading. -/
theorem full_circle_iff_prime_tail {c : ℂ} {r b : ℝ} (hr : 0 < r) (N : ℕ)
    {f : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere c r)) :
    (∀ z ∈ Metric.sphere c r, f z ≤ b) ↔
      ∀ k : ℕ, f (boundaryPoint c r (primeMark ^ (N+k))) ≤ b := by
  constructor
  · exact fun H k => H _ (boundary_mem _ hr _)
  · intro H z hz
    obtain ⟨a, rfl⟩ := onto_boundary _ hr hz
    have hc : Continuous (boundaryPoint c r) := by unfold boundaryPoint; fun_prop
    have hcomp := hf.comp_continuous hc (boundary_mem _ hr)
    exact (prime_tail_dense N).induction_on a (isClosed_le hcomp continuous_const) H

/-- An initial finite segment of any tail covers the circle at any prescribed
angular resolution (distance is chord length on the unit circle). -/
theorem finite_prime_net (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ a : Circle, ∃ k ≤ M, dist a (primeMark ^ (N+k)) < δ := by
  let U (k : ℕ) := Metric.ball (primeMark ^ (N+k)) δ
  have hcover : (univ : Set Circle) ⊆ ⋃ k, U k := by
    intro a _
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (prime_tail_dense N) a δ hδ
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  refine ⟨s.sup id, fun a => ?_⟩
  obtain ⟨k, hk, hd⟩ := mem_iUnion₂.mp (hs (mem_univ a))
  exact ⟨k, Finset.le_sup (f := id) hk, hd⟩

/-- Nick's signed Dottie disk theorem with the full boundary supplied by
the successive angular readings of one actual Gaussian prime. -/
theorem dottie_disk_from_prime_tail {F : ℂ → ℂ} {T margin : ℝ} {level : ℕ}
    {axis w : ℂ} (N : ℕ) (hF : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0 : ℝ) 1))
    (hm : 0 < margin)
    (hread : ∀ k : ℕ, (axis * F (boundaryPoint (dottieScaledRightCenter T level)
      (dottieScaledRadius level) (primeMark ^ (N+k)))).im ≤ -margin)
    (hw : w ∈ Metric.closedBall (dottieScaledRightCenter T level) (dottieScaledRadius level)) :
    F w ≠ 0 := by
  have hr : 0 < dottieScaledRadius level := by
    exact mul_pos (by norm_num) (dottieRingScale_pos level)
  refine FieldTarget.dottie_disk_nonzero_of_signed_boundary (axis := axis) hF hm ?_ hw
  refine (full_circle_iff_prime_tail (f := fun z => (axis * F z).im) hr N ?_).mpr hread
  apply Complex.continuous_im.comp_continuousOn
  apply continuousOn_const.mul
  apply hF.continuousOn.mono
  intro z hz
  have hs := dottieScaledRightDisk_strip (Metric.sphere_subset_closedBall hz)
  exact ⟨by linarith [hs.1], hs.2⟩

/-- An interior zero forces a detectable reading on every tail for every
positive tolerance, even if the boundary extremum lies between sample points. -/
theorem zero_forces_prime_read {F : ℂ → ℂ} {T : ℝ} {level : ℕ} {axis w : ℂ}
    (hF : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0 : ℝ) 1))
    (hw : w ∈ Metric.closedBall (dottieScaledRightCenter T level) (dottieScaledRadius level))
    (hz : F w = 0) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N, -ε < (axis * F (boundaryPoint (dottieScaledRightCenter T level)
      (dottieScaledRadius level) (primeMark ^ n))).im := by
  by_contra! h
  exact dottie_disk_from_prime_tail N hF hε (fun k => h _ (Nat.le_add_right N k)) hw hz

/-- With a known modulus of continuity, a finite list of angular samples with
twice the variation budget of signed clearance certifies a Dottie disk. -/
theorem finite_prime_disk_test (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ {F : ℂ → ℂ} {T margin : ℝ} {level : ℕ} {axis : ℂ},
      DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0 : ℝ) 1) → 0 < margin →
      let read (a : Circle) := (axis * F (boundaryPoint (dottieScaledRightCenter T level)
        (dottieScaledRadius level) a)).im
      (∀ a b, dist a b < δ → read a ≤ read b + margin) →
      (∀ k ≤ M, read (primeMark ^ (N+k)) ≤ -(2 * margin)) →
      ∀ w ∈ Metric.closedBall (dottieScaledRightCenter T level) (dottieScaledRadius level),
        F w ≠ 0 := by
  obtain ⟨M, hM⟩ := finite_prime_net N hδ
  refine ⟨M, ?_⟩
  intro F T margin level axis hF hm read hvar hs w hw
  refine dottie_disk_from_prime_tail (axis := axis) N hF hm (fun j => ?_) hw
  obtain ⟨k, hk, hd⟩ := hM (primeMark ^ (N+j))
  change read (primeMark ^ (N+j)) ≤ -margin
  linarith [hvar _ _ hd, hs k hk]

#print axioms prime_power_read
#print axioms prime_tail_dense
#print axioms native_pair
#print axioms primePhase_fixed_and_unique
#print axioms fixed_pair_in_every_interval
#print axioms prime_powers_bracket_fold
#print axioms full_circle_iff_prime_tail
#print axioms finite_prime_net
#print axioms dottie_disk_from_prime_tail
#print axioms zero_forces_prime_read
#print axioms finite_prime_disk_test

end
end GaussianAngular73.DottieOrbit
