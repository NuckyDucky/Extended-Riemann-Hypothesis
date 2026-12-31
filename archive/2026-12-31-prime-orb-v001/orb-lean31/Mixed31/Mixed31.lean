import UnitGrid31
import PiPaint
import TwinPaint
import SuperZeta.MellinCylinderRotation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- ../hex-quat31/SpinGrid31.lean -/
/-! Two independently observed shifts and the existing winding paints. -/
noncomputable section
namespace SuperZeta.SpinGrid31
open Filter MellinRootPeeling MellinFilter31 RawHankel31 QuartetShiftContinuation
open scoped Topology ComplexConjugate Quaternion
open Complex (I)

def pair (a : ℝ) (s : ℂ) := (Complex.exp s, Complex.exp (s * (a:ℂ)))
def tag (a : ℝ) (k : ℤ) := Complex.exp (k * (2 * Real.pi * I) * (a:ℂ))

theorem shift_tag (a : ℝ) (s : ℂ) (k : ℤ) :
    (pair a (s + k * (2 * Real.pi * I))).2 = (pair a s).2 * tag a k := by
  simp [pair,tag,add_mul,Complex.exp_add]

theorem pi_tag (k : ℤ) : tag (1 / Real.pi) k = OrbAudit.PiPaint.paint k := by
  unfold tag OrbAudit.PiPaint.paint
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem e_tag (k : ℤ) :
    tag (1 / OrbTwin.E) k = Complex.exp ((OrbTwin.beta:ℂ)*I) ^ k := by
  rw [tag, ← Complex.exp_intCast_mul]
  congr 1
  unfold OrbTwin.beta
  push_cast
  ring

theorem pi_inj : Function.Injective (tag (1 / Real.pi)) := by
  intro k j h
  rw [pi_tag,pi_tag] at h
  exact OrbAudit.PiPaint.injective h

theorem e_inj : Function.Injective (tag (1 / OrbTwin.E)) := by
  intro k j h
  rw [e_tag,e_tag] at h
  exact OrbTwin.e_distinct h

theorem unique_rate {a : ℝ} (ha : Function.Injective (tag a)) :
    Function.Injective (pair a) := by
  intro s t h
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Prod.fst h)
  rw [hk] at h
  have he := congrArg Prod.snd h
  rw [shift_tag] at he
  have hz : (pair a t).2 ≠ 0 := Complex.exp_ne_zero _
  have ht : tag a k = tag a 0 := by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [tag]
  have h0 := ha ht
  simpa [h0] using hk

def reading (n : ℕ) (a : ℝ) (N : ℕ) :=
  (response n 1 N 1, response n 1 N a)

theorem measured (n : ℕ) (a : ℝ) :
    Tendsto (reading n a) atTop (𝓝 (pair a (shiftRate n))) := by
  have f : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((raw_limit n (show (0:ℝ) < 1 by norm_num) 1).comp f).prodMk_nhds
    ((raw_limit n (show (0:ℝ) < 1 by norm_num) a).comp f)
  unfold reading
  simpa only [Function.comp_def,node,Complex.ofReal_one,mul_one,pair] using h

theorem identifies (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) (s : ℂ)
    (hs : Tendsto (reading n a) atTop (𝓝 (pair a s))) :
    Complex.exp (s / (-2*I)) = upper n := by
  have he := unique_rate ha (tendsto_nhds_unique hs (measured n a))
  have hn : upper n ≠ 0 := by
    intro h
    have hp := upper_re_pos n
    simp [h] at hp
  rw [he,shiftRate,mul_div_cancel_left₀ _ (show -2*I ≠ 0 by simp),Complex.exp_log hn]

theorem rate_im_neg (n : ℕ) : (shiftRate n).im < 0 := by
  have hs := MellinCylinderRotation.recovered_radius_strip n
  rw [recover_from_mellin_alone] at hs
  have h : 1 < ‖upper n‖ := by
    apply lt_of_lt_of_le _ hs.1
    nlinarith [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have hl := Real.log_pos h
  simp [shiftRate,Complex.mul_im,Complex.mul_re,Complex.log_re]
  exact hl

theorem handed (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) :
    (pair a (shiftRate n)).1.im ≠ 0 ∨ (pair a (shiftRate n)).2.im ≠ 0 := by
  by_contra! h
  have hc : pair a (conj (shiftRate n)) = pair a (shiftRate n) := by
    apply Prod.ext
    · exact (Complex.exp_conj _).trans (Complex.conj_eq_iff_im.mpr h.1)
    · change Complex.exp (conj (shiftRate n) * (a:ℂ)) = _
      rw [← Complex.conj_ofReal a, ← map_mul, Complex.exp_conj]
      exact Complex.conj_eq_iff_im.mpr h.2
  exact (rate_im_neg n).ne (Complex.conj_eq_iff_im.mp (unique_rate ha hc))

theorem asymmetry (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) :
    ∀ᶠ N in atTop, (reading n a N).1.im ≠ 0 ∨ (reading n a N).2.im ≠ 0 := by
  rcases handed n ha with h|h
  · filter_upwards [(Complex.continuous_im.continuousAt.tendsto.comp
        (measured n a).fst_nhds).eventually_ne h] with N hn
    exact Or.inl hn
  · filter_upwards [(Complex.continuous_im.continuousAt.tendsto.comp
        (measured n a).snd_nhds).eventually_ne h] with N hn
    exact Or.inr hn

theorem both_clocks (n : ℕ) :
    ∀ᶠ N in atTop, (reading n (1/Real.pi) N).1.im ≠ 0 ∨
      ((reading n (1/Real.pi) N).2.im ≠ 0 ∧ (reading n (1/OrbTwin.E) N).2.im ≠ 0) := by
  filter_upwards [asymmetry n pi_inj, asymmetry n e_inj] with N hp he
  exact hp.elim Or.inl (fun p => he.elim Or.inl (fun e => Or.inr ⟨p,e⟩))

/- Multiplication puts the second response on the j axis. -/
def painted (p : ℂ × ℂ) : ℍ[ℝ] :=
  (⟨p.1.re,p.1.im,0,0⟩ : ℍ[ℝ]) * ⟨p.2.re,0,p.2.im,0⟩

def odd (p : ℂ × ℂ) := (p.1.im*p.2.re, p.1.re*p.2.im)

theorem odd_eq (p : ℂ × ℂ) :
    ((painted p).imI,(painted p).imJ) = odd p := by
  simp [painted,odd]

lemma odd_sq (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : odd (x,y) = (0,0)) : (x*x).im = 0 ∧ (y*y).im = 0 := by
  simp only [odd,Prod.mk.injEq,mul_eq_zero] at h
  simp only [Complex.mul_im]
  rcases h with ⟨ha|ha,hb|hb⟩
  · exact (hx (Complex.ext hb ha)).elim
  · simp [ha,hb]
  · simp [ha,hb]
  · exact (hy (Complex.ext ha hb)).elim

theorem oriented {a : ℝ} (ha : Function.Injective (tag a)) (s : ℂ) (hs : s.im ≠ 0) :
    odd (pair a s) ≠ (0,0) := by
  intro h
  obtain ⟨h₁,h₂⟩ := odd_sq _ _ (Complex.exp_ne_zero s)
      (Complex.exp_ne_zero (s * (a:ℂ))) h
  rw [← Complex.exp_add] at h₁
  rw [← Complex.exp_add, ← add_mul] at h₂
  have hc : pair a (conj (s+s)) = pair a (s+s) := by
    apply Prod.ext
    · exact (Complex.exp_conj _).trans (Complex.conj_eq_iff_im.mpr h₁)
    · change Complex.exp (conj (s+s) * (a:ℂ)) = _
      rw [← Complex.conj_ofReal a, ← map_mul, Complex.exp_conj]
      exact Complex.conj_eq_iff_im.mpr h₂
  have hzero := Complex.conj_eq_iff_im.mp (unique_rate ha hc)
  rw [Complex.add_im] at hzero
  exact hs (by linarith)

theorem measured_paint (n : ℕ) {a : ℝ} (ha : Function.Injective (tag a)) :
    ∀ᶠ N in atTop, ((painted (reading n a N)).imI,
      (painted (reading n a N)).imJ) ≠ (0,0) := by
  have hc : Continuous odd := by unfold odd; fun_prop
  simp only [odd_eq]
  exact (hc.continuousAt.tendsto.comp (measured n a)).eventually_ne
    (oriented ha (shiftRate n) (rate_im_neg n).ne)

theorem paint_clocks (n : ℕ) :
    ∀ᶠ N in atTop, odd (reading n (1/Real.pi) N) ≠ (0,0) ∧
      odd (reading n (1/OrbTwin.E) N) ≠ (0,0) := by
  simpa only [odd_eq] using (measured_paint n pi_inj).and (measured_paint n e_inj)

#print axioms pi_tag
#print axioms e_tag
#print axioms unique_rate
#print axioms identifies
#print axioms handed
#print axioms both_clocks
#print axioms oriented
#print axioms measured_paint
#print axioms paint_clocks
end SuperZeta.SpinGrid31
end

/- ClockRadius31/ClockRadius31.lean -/
noncomputable section
namespace SuperZeta.ClockRadius31
open Real MellinRootPeeling QuartetShiftContinuation MellinCylinderRotation
set_option maxHeartbeats 1400000

def δ : ℝ := 1 / exp 1 - 1 / π

theorem delta_bounds : 0.04956 < δ ∧ δ < 0.04958 := by
  unfold δ
  have a := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num) (exp_pos 1) exp_one_lt_d9
  have b := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 2.7182818283 by norm_num) exp_one_gt_d9
  have c := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num) pi_pos pi_lt_d6
  have d := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 3.141592 by norm_num) pi_gt_d6
  constructor <;> linarith

/-- Split the exponential so the tangent bound at -0.08 suffices twice. -/
theorem exp_bound : (7500000:ℝ) < exp 15.84 := by
  have a : (2.71828:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have b : (0.92:ℝ) ≤ exp (-0.08) := by linarith [add_one_le_exp (-0.08)]
  rw [show (15.84:ℝ) = (16:ℕ) * (1:ℝ) + (-0.08 + -0.08) by norm_num,
    exp_add,exp_natCast_mul,exp_add]
  exact lt_of_lt_of_le (show (7500000:ℝ) < 2.71828^16 * (0.92 * 0.92) by norm_num)
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) a 16)
      (mul_le_mul b b (by norm_num) (exp_pos _).le) (by norm_num) (by positivity))

theorem angle {R : ℝ} (h : 1 < R) (hu : R ≤ 7500000) :
    0 < 2 * δ * log R ∧ 2 * δ * log R < π / 2 := by
  have hd : 0 < δ := by linarith [delta_bounds.1]
  have hl := log_pos h
  have hh : log R < 15.84 := (log_lt_iff_lt_exp (by linarith : 0 < R)).mpr (hu.trans_lt exp_bound)
  constructor
  · positivity
  · calc
      _ ≤ 2 * (0.04958:ℝ) * 15.84 := by gcongr <;> linarith [delta_bounds.2]
      _ < π / 2 := by linarith [pi_gt_d6]

theorem radius (n : ℕ) (hn : n < 2387323) :
    1 < ‖upper n‖ ∧ ‖upper n‖ ≤ 7500000 := by
  have hs := recovered_radius_strip n
  rw [recover_from_mellin_alone] at hs
  constructor
  · apply lt_of_lt_of_le _ hs.1
    nlinarith [pi_gt_three, mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  · have hn' : (n : ℝ) ≤ 2387322 := by exact_mod_cast (show n ≤ 2387322 by omega)
    apply hs.2.trans
    calc
      _ ≤ 3.141593 * ((2387322:ℝ)+1)+1 := by gcongr <;> linarith [pi_lt_d6]
      _ ≤ 7500000 := by norm_num

theorem first_arc (n : ℕ) (hn : n < 2387323) :
    0 < 2 * δ * logRadius n ∧ 2 * δ * logRadius n < π / 2 := by
  rw [logRadius,recover_from_mellin_alone]
  exact angle (radius n hn).1 (radius n hn).2

theorem positive_cos (n : ℕ) (hn : n < 2387323) :
    0 < cos (2 * δ * logRadius n) := by
  obtain ⟨h,g⟩ := first_arc n hn
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],g⟩

#print axioms delta_bounds
#print axioms exp_bound
#print axioms angle
#print axioms radius
#print axioms first_arc
#print axioms positive_cos
end SuperZeta.ClockRadius31
end

/- PowerGap31/PowerGap31.lean -/
namespace PrimeOrb.PowerGap31
open Real

/-- Positive numerator and denominator, retaining the N+1 improvement. -/
theorem bounded {a : ℝ} (ha : Irrational a) (hlt : a < 1)
    {N : ℕ} (hn : 0 < N) (hl : 1 / ((N:ℝ)+1) < a) :
    ∃ m k : ℕ, 1 ≤ k ∧ k ≤ m ∧ m ≤ N ∧
      0 < |(m:ℝ)*a-k| ∧ |(m:ℝ)*a-k| ≤ 1 / ((N:ℝ)+1) := by
  obtain ⟨k,m,hm,hmN,h⟩ := Real.exists_int_int_abs_mul_sub_le a hn
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
  have ha0 : 0 < a := lt_trans (by positivity) hl
  have hk0 : (0:ℝ) < (k:ℝ) := by
    linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hm1 ha0.le]
  have hk : 0 < k := by exact_mod_cast hk0
  have hkm : k ≤ m := by
    by_contra! he
    have h1 : (m:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show m+1 ≤ k by omega)
    linarith [(abs_le.mp h).1,mul_lt_mul_of_pos_left hlt (show (0:ℝ) < m by linarith)]
  refine ⟨m.toNat,k.toNat,by omega,by omega,by omega,?_⟩
  have hmc : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm.le
  have hkc : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  rw [hmc,hkc]
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr ((ha.intCast_mul hm.ne').ne_int k)),h⟩

theorem pi_bound (N : ℕ) (hN : 3 ≤ N) :
    ∃ m k : ℕ, 1 ≤ k ∧ k ≤ m ∧ m ≤ N ∧
      0 < |(m:ℝ)/π-k| ∧ |(m:ℝ)/π-k| ≤ 1 / ((N:ℝ)+1) := by
  have hp : π < (N:ℝ)+1 := by
    have h : (3:ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.pi_lt_four]
  have h0 : π⁻¹ < 1 := by
    rw [← one_div,div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hu : 1/((N:ℝ)+1) < π⁻¹ := by
    rw [← one_div π]
    exact one_div_lt_one_div_of_lt Real.pi_pos hp
  simpa only [div_eq_mul_inv] using bounded irrational_pi.inv h0 (by omega : 0 < N) hu

theorem gap {ε : ℝ} (he : 0 < ε) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ 0 < |(m:ℝ)/π-k| ∧ |(m:ℝ)/π-k| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  obtain ⟨m,k,hk,hkm,_,hp,hu⟩ := pi_bound (n+3) (by omega)
  refine ⟨m,k,by omega,by omega,hp,hu.trans_lt ?_⟩
  exact lt_trans (one_div_lt_one_div_of_lt (by positivity : 0 < (n:ℝ)+1)
    (by push_cast; linarith)) hn

#print axioms bounded
#print axioms pi_bound
#print axioms gap
end PrimeOrb.PowerGap31

/- Mixed31/Mixed.lean.in -/
noncomputable section
namespace SuperZeta.Mixed31
open Real Filter Finset MellinRootPeeling QuartetShiftContinuation
open MellinCylinderRotation CylinderPhase SpinGrid31 ClockRadius31
open scoped Topology Quaternion
set_option maxHeartbeats 1350000
set_option maxRecDepth 5100

/-- Project first, before summing. The scale factors in the two readings can differ. -/
def unit (z : ℂ) := z / (‖z‖:ℂ)
def gap (p : ℂ × ℂ) : ℝ := (painted p).imI - (painted p).imJ
def packet (a b : ℝ) (n : ℕ) := (turn (logRadius n) a,turn (logRadius n) b)
def obs (a b : ℝ) (n N : ℕ) :=
  (unit (reading n a N).2,unit (reading n b N).2)

def A (s : Finset ℕ) (c : ℕ → ℝ) (q : ℕ → ℂ × ℂ) :=
  ∑ n ∈ s, c n * (painted (q n)).imI
def B (s : Finset ℕ) (c : ℕ → ℝ) (q : ℕ → ℂ × ℂ) :=
  ∑ n ∈ s, c n * (painted (q n)).imJ

theorem unit_limit (n : ℕ) (a : ℝ) :
    Tendsto (fun N => unit (reading n a N).2) atTop (𝓝 (turn (logRadius n) a)) := by
  have e : Tendsto (fun N => (reading n a N).2) atTop
      (𝓝 (Complex.exp (shiftRate n * (a:ℂ)))) := (measured n a).snd_nhds
  have hn : (‖Complex.exp (shiftRate n * (a:ℂ))‖:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))
  have h := e.div (Complex.continuous_ofReal.continuousAt.tendsto.comp e.norm) hn
  rw [root_multiplier,norm_mul,turn_unit,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')] at h
  exact h

theorem obs_limit (n : ℕ) (a b : ℝ) :
    Tendsto (obs a b n) atTop (𝓝 (packet a b n)) :=
  (unit_limit n a).prodMk_nhds (unit_limit n b)

theorem gap_pair (p : ℂ × ℂ) : gap p = p.1.im*p.2.re-p.1.re*p.2.im := by
  simp [gap,painted]

theorem phase (x a b : ℝ) :
    gap (turn x a,turn x b) = sin (2*(b-a)*x) := by
  simp only [gap_pair,turn,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
  rw [← Real.sin_sub]
  congr 1
  ring

theorem integral_gap (n : ℕ) (a b : ℝ) :
    gap ((pair a (shiftRate n)).2,(pair b (shiftRate n)).2) =
      exp (2*(a+b)*(upper n).arg) * sin (2*(b-a)*logRadius n) := by
  change gap (Complex.exp (shiftRate n * (a:ℂ)), Complex.exp (shiftRate n * (b:ℂ))) = _
  rw [root_multiplier,root_multiplier,← phase, gap_pair,gap_pair]
  rw [show 2*(a+b)*(upper n).arg=2*a*(upper n).arg+2*b*(upper n).arg by ring,exp_add]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem sum_gap (s : Finset ℕ) (c : ℕ → ℝ) (q : ℕ → ℂ × ℂ) :
    A s c q - B s c q = ∑ n ∈ s, c n*gap (q n) := by
  simp only [A,B,← sum_sub_distrib,gap,mul_sub]

theorem energy {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x-y) : z^2/2 ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x+y),pow_le_pow_left₀ hz h 2]

theorem weighted (s : Finset ℕ) (c d : ℕ → ℝ) (q : ℕ → ℂ × ℂ)
    (hc : ∀ n ∈ s, 0 ≤ c n) (hd : ∀ n ∈ s, 0 ≤ d n ∧ d n ≤ gap (q n)) :
    (∑ n ∈ s, c n*d n)^2/2 ≤ (A s c q)^2+(B s c q)^2 := by
  apply energy (sum_nonneg fun n hn => mul_nonneg (hc n hn) (hd n hn).1)
  rw [sum_gap]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hd n hn).2 (hc n hn)

theorem mixed (a b : ℝ) (s : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ n ∈ s, 0 ≤ c n)
    (arc : ∀ n ∈ s, 0 ≤ 2*(b-a)*logRadius n ∧ 2*(b-a)*logRadius n ≤ π/2) :
    8*(b-a)^2/π^2*(∑ n ∈ s, c n*logRadius n)^2 ≤
      (A s c (packet a b))^2+(B s c (packet a b))^2 := by
  let d : ℕ → ℝ := fun n => 2/π*(2*(b-a)*logRadius n)
  have h := weighted s c d (packet a b) hc (by
    intro n hn
    rw [packet,phase]
    exact ⟨mul_nonneg (by positivity) (arc n hn).1, Real.mul_le_sin (arc n hn).1 (arc n hn).2⟩)
  have he : (∑ n ∈ s, c n*d n) =
      4*(b-a)/π * (∑ n ∈ s, c n*logRadius n) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold d; ring
  rw [he] at h
  exact le_trans (le_of_eq (by ring)) h

/-- Same two fractional shifts, every nonnegative set of weights. -/
theorem first_range (s : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ n ∈ s, n<2387323) (hc : ∀ n ∈ s, 0 ≤ c n) :
    8*δ^2/π^2*(∑ n ∈ s, c n*logRadius n)^2 ≤
      (A s c (packet (1/π) (1/exp 1)))^2+(B s c (packet (1/π) (1/exp 1)))^2 := by
  apply mixed _ _ s c hc
  intro n hn
  exact ⟨(first_arc n (hs n hn)).1.le,(first_arc n (hs n hn)).2.le⟩

theorem gap_limit (n : ℕ) (a b : ℝ) :
    Tendsto (fun N => gap (obs a b n N)) atTop (𝓝 (sin (2*(b-a)*logRadius n))) := by
  have ht : Continuous gap := by simp only [funext gap_pair]; fun_prop
  rw [← phase]
  exact ht.continuousAt.tendsto.comp (obs_limit n a b)

/-- First choose a finite support. Thereafter one height suffices for every
set of nonnegative weights, including weights depending on height. -/
theorem measurements (s : Finset ℕ) (a b : ℝ) (d : ℕ → ℝ)
    (hd : ∀ n ∈ s, 0 ≤ d n ∧ d n < sin (2*(b-a)*logRadius n)) :
    ∀ᶠ N in atTop, ∀ c : ℕ → ℝ, (∀ n ∈ s, 0 ≤ c n) →
      (∑ n ∈ s, c n*d n)^2/2 ≤
      (A s c (fun n => obs a b n N))^2+(B s c (fun n => obs a b n N))^2 := by
  have hall : ∀ᶠ N in atTop, ∀ n ∈ s, d n < gap (obs a b n N) :=
    (eventually_all_finset s).2 fun n hn => (gap_limit n a b).eventually (lt_mem_nhds (hd n hn).2)
  filter_upwards [hall] with N h c hc
  exact weighted s c d _ hc (fun n hn => ⟨(hd n hn).1,(h n hn).le⟩)

theorem powers (x a : ℝ) (m : ℕ) :
    turn x a ^ m = turn x (m*a) := by
  rw [turn,turn,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem powers_limit (n : ℕ) (a : ℝ) (m : ℕ) :
    Tendsto (fun N => unit (reading n a N).2 ^ m) atTop (𝓝 (turn (logRadius n) (m*a))) := by
  rw [← powers]
  exact (unit_limit n a).pow m

#print axioms unit_limit
#print axioms obs_limit
#print axioms phase
#print axioms integral_gap
#print axioms weighted
#print axioms mixed
#print axioms first_range
#print axioms measurements
#print axioms powers_limit
end SuperZeta.Mixed31
end
