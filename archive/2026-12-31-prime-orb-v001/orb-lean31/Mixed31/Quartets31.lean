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
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring

/- Mixed31/Mixed31.lean -/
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

/- Mixed31/Signed31.lean -/
/- Mixed31/FejerBound31.lean -/
/- FejerKernel31/FejerKernel31.lean -/
noncomputable section
namespace PrimeOrb.Fejer31
open Real Finset

def D (L : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ range L, ∑ q ∈ range L, Real.cos (((p:ℝ)-(q:ℝ))*t)

theorem D_zero (L : ℕ) : D L 0 = (L:ℝ)^2 := by
  simp [D,sq]

theorem D_even (L : ℕ) (t : ℝ) : D L (-t) = D L t := by
  simp [D,mul_neg]

private def F (t : ℝ) (p q : ℕ) := cos (((p:ℝ)-(q:ℝ))*t)

private theorem stencil (t : ℝ) (p q : ℕ) :
    (2-2*cos t)*F t p q =
      (F t (p+1) (q+1)-F t p (q+1)) - (F t (p+1) q-F t p q) := by
  unfold F
  push_cast
  rw [show ((p:ℝ)+1-(q+1))*t = (p-q:ℝ)*t by ring,
    show ((p:ℝ)-(q+1))*t = (p-q:ℝ)*t-t by ring,
    show ((p:ℝ)+1-q)*t = (p-q:ℝ)*t+t by ring,
    cos_sub,cos_add]
  ring

/-- Telescoping on the square keeps the formula valid at removable points. -/
theorem D_identity (L : ℕ) (t : ℝ) :
    sin (t/2)^2 * D L t = sin (L*t/2)^2 := by
  have e : (2-2*cos t) * D L t = 2-2*cos (L*t) := by
    change (2-2*cos t) * (∑ p ∈ range L, ∑ q ∈ range L, F t p q) = _
    rw [mul_sum]
    have row (p : ℕ) : (2-2*cos t)*(∑ q ∈ range L, F t p q) =
        (F t (p+1) L-F t p L) - (F t (p+1) 0-F t p 0) := by
      rw [mul_sum]
      simp_rw [stencil]
      exact sum_range_sub (fun q => F t (p+1) q-F t p q) L
    simp_rw [row]
    rw [sum_sub_distrib,sum_range_sub (fun p => F t p L),sum_range_sub (fun p => F t p 0)]
    simp [F,neg_mul]
    <;> ring
  have hh (x : ℝ) : 2-2*cos x = 4*sin (x/2)^2 := by
    have h := cos_two_mul_eq_one_sub (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    rw [h]
    ring
  rw [hh,hh] at e
  linarith

theorem D_bound (L : ℕ) {t : ℝ} (h : 0 < |t|) (ht : |t| ≤ π) :
    |D L t| ≤ π^2 / |t|^2 := by
  have he : D L |t| = D L t := by
    rcases le_total 0 t with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,D_even]
  have hs := Real.mul_le_sin (show 0 ≤ |t|/2 by positivity) (by linarith)
  rw [show 2/π*(|t|/2) = |t|/π by ring] at hs
  have hπ := Real.pi_pos
  have hd : (|t|/π)^2 * |D L t| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
      (abs_nonneg _)).trans ?_
    rw [← he,← abs_of_nonneg (sq_nonneg (sin (|t|/2))),← abs_mul,D_identity,
      abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  rw [div_pow,div_mul_eq_mul_div,(div_le_iff₀ (by positivity : 0 < π^2)),one_mul] at hd
  rw [le_div_iff₀ (by positivity : 0 < |t|^2),mul_comm]
  exact hd

#print axioms D_zero
#print axioms D_even
#print axioms D_identity
#print axioms D_bound
end PrimeOrb.Fejer31
end

/- FejerRow31/FejerRow31.lean -/
namespace PrimeOrb.Fejer31
noncomputable section

/-- A primitive majorizing the reciprocal square on the punctured integer line. -/
def potential (k : ℤ) : ℝ :=
  if k < 0 then 1 / (-(k : ℝ))
  else if 1 < k then 4 - 1 / ((k : ℝ) - 1) else 2

theorem bounds (k : ℤ) : 0 ≤ potential k ∧ potential k ≤ 4 := by
  unfold potential
  split
  · rename_i h
    have hk : (1:ℝ) ≤ -(k:ℝ) := by exact_mod_cast (show 1 ≤ -k by omega)
    have hp : 0 < -(k:ℝ) := by linarith
    exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  · split
    · rename_i h
      have hk : (1:ℝ) ≤ (k:ℝ)-1 := by exact_mod_cast (show 1 ≤ k-1 by omega)
      have hp : 0 < (k:ℝ)-1 := by linarith
      have hu : (1:ℝ)/((k:ℝ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      have hl : 0 ≤ (1:ℝ)/((k:ℝ)-1) := by positivity
      constructor <;> linarith
    · norm_num

private theorem diff {x : ℝ} (hx : 1 < x) :
    1 / x^2 ≤ 1 / (x-1) - 1 / x := by
  have hp : 0 < x := by linarith
  have hq : 0 < x - 1 := by linarith
  field_simp
  linarith

theorem increment (k : ℤ) :
    1 / (k:ℝ)^2 ≤ potential (k+1) - potential k := by
  rcases lt_trichotomy k 0 with h|h|h
  · by_cases ha : k = -1
    · subst k; norm_num [potential]
    rw [potential,if_pos (by omega),potential,if_pos h]
    push_cast
    have hn : (1:ℝ) < -(k:ℝ) := by exact_mod_cast (show 1 < -k by omega)
    rw [show -((k:ℝ)+1) = -(k:ℝ)-1 by ring]
    simpa only [neg_sq] using diff hn
  · subst k; norm_num [potential]
  · by_cases ha : k = 1
    · subst k; norm_num [potential]
    simp only [potential, if_neg (show ¬ k+1 < 0 by omega), if_pos (show 1 < k+1 by omega),
      if_neg (show ¬ k < 0 by omega), if_pos (show 1 < k by omega), Int.cast_add, Int.cast_one,
      add_sub_cancel_right]
    have hp : (1:ℝ) < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
    linarith [diff hp]

/-- The direct and reflected terms telescope outwards from the same boundary. -/
theorem row_bound (N i : ℕ) :
    (∑ j ∈ Finset.range N, ((if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) +
      1/((i:ℝ)+j+1)^2)) ≤ 4 := by
  let F := fun j : ℕ => potential ((i:ℤ)+j+1) - potential ((i:ℤ)-j+1)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hl := increment ((i:ℤ)-j)
      have hr := increment ((i:ℤ)+j+1)
      push_cast at hl hr
      have hd : (if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) = 1/((i:ℝ)-j)^2 := by
        split
        · subst j; simp
        · rfl
      rw [hd]
      unfold F
      rw [show (i:ℤ)+(↑(j+1:ℕ):ℤ)+1 = (i:ℤ)+j+1+1 by omega,
          show (i:ℤ)-(↑(j+1:ℕ):ℤ)+1 = (i:ℤ)-j by omega]
      linarith only [hl,hr]
    _ ≤ 4 := by
      rw [Finset.sum_range_sub,show F 0 = 0 by simp [F],sub_zero]
      exact (sub_le_self _ (bounds _).1).trans (bounds _).2

theorem row_sum (N : ℕ) {i : ℕ} (hi : i<N) :
    (∑ j ∈ Finset.range N, ((if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) +
      1/((i:ℝ)+j+1)^2)) ≤ 4 := by
  clear hi
  exact row_bound N i

#print axioms bounds
#print axioms increment
#print axioms row_bound
#print axioms row_sum
end
end PrimeOrb.Fejer31

/- FejerPair31/FejerPair31.lean -/
noncomputable section
namespace PrimeOrb.Fejer31
open Real Finset



def S (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range N, c i * sin (t * θ i)

private theorem expand_pair (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) :
    2 * S N c θ t ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N,
      c i*c j*(cos (t*(θ i-θ j))-cos (t*(θ i+θ j))) := by
  rw [S,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sub t,mul_add t,cos_sub,cos_add]
  ring

private theorem exchange (N L : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ range L, ∑ q ∈ range L, ∑ i ∈ range N, ∑ j ∈ range N, f p q i j) =
    ∑ i ∈ range N, ∑ j ∈ range N, ∑ p ∈ range L, ∑ q ∈ range L, f p q i j := by
  have h (p : ℕ) : (∑ q ∈ range L, ∑ i ∈ range N, ∑ j ∈ range N, f p q i j) =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ q ∈ range L, f p q i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram (N L : ℕ) (c θ : ℕ → ℝ) :
    2*(∑ p ∈ range L, ∑ q ∈ range L, S N c θ ((p:ℝ)-q)^2) =
    ∑ i ∈ range N, ∑ j ∈ range N, c i*c j*(D L (θ i-θ j)-D L (θ i+θ j)) := by
  simp_rw [mul_sum,expand_pair]
  rw [exchange]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp_rw [D,← sum_sub_distrib,mul_sum]

#print axioms gram
end PrimeOrb.Fejer31
end

/- Mixed31/Frame.lean.in -/
noncomputable section
namespace PrimeOrb.Fejer31
open Finset Real
set_option maxHeartbeats 900000
set_option maxRecDepth 4500

def W (i j : ℕ) : ℝ :=
  (if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) + 1/((i:ℝ)+j+1)^2

theorem symmW (i j : ℕ) : W i j = W j i := by
  unfold W
  rw [add_comm (i:ℝ) (j:ℝ),sub_sq_comm (i:ℝ) (j:ℝ)]
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]

theorem Wpos (i j : ℕ) : 0 ≤ W i j := by
  unfold W
  split_ifs <;> positivity

theorem rows (N : ℕ) (c : ℕ → ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, |c i*c j| *W i j ≤
      4*(∑ i ∈ range N, c i^2) := by
  have h : (∑ i ∈ range N, ∑ j ∈ range N, c i^2*W i j) ≤ 4*(∑ i ∈ range N, c i^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (row_sum N (mem_range.mp hi)) (sq_nonneg _)
  have h' : (∑ i ∈ range N, ∑ j ∈ range N, c j^2*W i j) ≤ 4*(∑ i ∈ range N, c i^2) := by
    rw [sum_comm]
    conv_lhs => enter [2,j,2,i]; rw [symmW i j]
    exact h
  have d : 2*(∑ i ∈ range N, ∑ j ∈ range N, |c i*c j| *W i j) ≤
      (∑ i ∈ range N, ∑ j ∈ range N, c i^2*W i j)+(∑ i ∈ range N, ∑ j ∈ range N, c j^2*W i j) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← add_mul,← mul_assoc,abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith [sq_nonneg (|c i|-|c j|), sq_abs (c i), sq_abs (c j)]) (Wpos i j)
  linarith

def Spaced (N : ℕ) (θ : ℕ → ℝ) (d : ℝ) : Prop :=
  0 < d ∧ (∀ i<N, 0 ≤ θ i ∧ θ i ≤ π/2) ∧
  (∀ i<N, ∀ j<N, i ≤ j → ((j:ℝ)-i)*d ≤ θ j-θ i) ∧
  (∀ i<N, ∀ j<N, ((i:ℝ)+j+1)*d ≤ θ i+θ j)

variable {N : ℕ} {θ : ℕ → ℝ} {d : ℝ}

theorem sep_bound (L : ℕ) (hd : 0<d) {k t : ℝ} (hk : 0<k)
    (h : k*d ≤ |t|) (ht : |t| ≤ π) : |D L t| ≤ (π^2/d^2)*(1/k^2) := by
  apply le_trans (D_bound L ((mul_pos hk hd).trans_le h) ht)
  rw [show π^2/d^2*(1/k^2) = π^2/(k*d)^2 by ring]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) h 2)

theorem point (L : ℕ) (hs : Spaced N θ d) {i j : ℕ} (hi : i<N) (hj : j<N) :
    |D L (θ i-θ j)-D L (θ i+θ j)-(if i=j then (L:ℝ)^2 else 0)| ≤
      (π^2/d^2) * W i j := by
  obtain ⟨hd,ha,hb,hc⟩ := hs
  obtain ⟨u,v⟩ := ha i hi
  obtain ⟨x,y⟩ := ha j hj
  have sumh : |D L (θ i+θ j)| ≤ π^2/d^2 * (1/((i:ℝ)+j+1)^2) := by
    refine sep_bound L hd (by positivity) ?_ ?_
    · exact (hc i hi j hj).trans (le_abs_self _)
    · rw [abs_of_nonneg (add_nonneg u x)]
      linarith
  unfold W
  by_cases he : i=j
  · subst j
    simpa [D_zero] using sumh
  rw [ite_eq_right he, ite_eq_right he,sub_zero,mul_add]
  apply (abs_sub _ _).trans (add_le_add _ sumh)
  have hk : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))
  rw [← sq_abs ((i:ℝ)-j)]
  refine sep_bound L hd hk ?_ (abs_le.mpr ⟨by linarith, by linarith⟩)
  rcases le_total i j with h|h
  · rw [abs_sub_comm (i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),
        abs_sub_comm (θ i)]
    exact (hb i hi j hj h).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (j:ℝ) ≤ i))]
    exact (hb j hj i hi h).trans (le_abs_self _)

theorem frame (L : ℕ) (hs : Spaced N θ d) (c : ℕ → ℝ) :
    |2*(∑ p ∈ range L, ∑ q ∈ range L, S N c θ ((p:ℝ)-q)^2) -
       (L:ℝ)^2 * (∑ i ∈ range N, c i^2)| ≤
      4*(π^2/d^2)*(∑ i ∈ range N, c i^2) := by
  let diag := fun i j : ℕ => if i=j then (L:ℝ)^2 else 0
  have hd : (L:ℝ)^2 * (∑ i ∈ range N, c i^2) =
      ∑ i ∈ range N, ∑ j ∈ range N, c i*c j*diag i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp [diag,mul_ite,hi,sq,mul_comm,mul_assoc]
  rw [gram,hd,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, π^2/d^2*(|c i*c j| *W i j) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i hi => ?_
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub,abs_mul, mul_left_comm (π^2/d^2)]
      exact mul_le_mul_of_nonneg_left (point L hs (mem_range.mp hi) (mem_range.mp hj)) (abs_nonneg _)
    _ ≤ _ := by
      simp_rw [← mul_sum]
      rw [mul_comm (4:ℝ) (π^2/d^2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (rows N c) (by positivity)

theorem lower_frame (L : ℕ) (hs : Spaced N θ d) (c : ℕ → ℝ) (hl : 4*π ≤ (L:ℝ)*d) :
    3/8 * (L:ℝ)^2 * (∑ i ∈ range N, c i^2) ≤
      ∑ p ∈ range L, ∑ q ∈ range L, S N c θ ((p:ℝ)-q)^2 := by
  have hd := hs.1
  have h : 4*(π^2/d^2) ≤ (L:ℝ)^2/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by positivity) hl 2]
  have hm := mul_le_mul_of_nonneg_right h (sum_nonneg (s:= range N)
      (fun i _ => sq_nonneg (c i)))
  linarith [(abs_le.mp (frame L hs c)).1]

#print axioms rows
#print axioms point
#print axioms frame
#print axioms lower_frame
end PrimeOrb.Fejer31
end

/- Mixed31/Signed.lean.in -/
noncomputable section
namespace PrimeOrb.Fejer31
open Finset Real
set_option maxHeartbeats 950000

def total (L : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ range L, ∑ q ∈ range L, f ((p:ℝ)-q)

/-- Keep the diagonal out when passing to a single harmonic. -/
theorem select (L : ℕ) (hL : 2 ≤ L) (f : ℝ → ℝ)
    (hz : f 0 = 0) (he : ∀ t, f (-t) = f t) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧ total L f ≤ (L:ℝ)*((L:ℝ)-1)*f l := by
  have ha : (Ico 1 L).Nonempty := ⟨1,mem_Ico.mpr ⟨le_rfl,hL⟩⟩
  obtain ⟨l,hl,hm⟩ := exists_max_image (Ico 1 L) (fun i => f (i:ℝ)) ha
  refine ⟨l,(mem_Ico.mp hl).1,(mem_Ico.mp hl).2,?_⟩
  have upper (p q : ℕ) (hp : p<L) (hq : q<L) (heq : p ≠ q) : f ((p:ℝ)-q) ≤ f l := by
    rcases lt_or_gt_of_ne heq with h|h
    · rw [← neg_sub (q:ℝ),he,← Nat.cast_sub h.le]
      exact hm (q-p) (mem_Ico.mpr (by omega))
    · rw [← Nat.cast_sub h.le]
      exact hm (p-q) (mem_Ico.mpr (by omega))
  calc
    _ ≤ ∑ p ∈ range L, ∑ q ∈ range L, (f (l:ℝ)-if p=q then f l else 0) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      by_cases h : p=q
      · simp [h,hz]
      · simpa [h] using upper p q (mem_range.mp hp) (mem_range.mp hq) h
    _ = _ := by
      have row (p : ℕ) (hp : p ∈ range L) :
          (∑ q ∈ range L, (f (l:ℝ)-if p=q then f l else 0)) = (L:ℝ)*f l-f l := by
        rw [sum_sub_distrib]; simp [hp]
      rw [sum_congr rfl row,sum_const,card_range,nsmul_eq_mul]
      ring

theorem choose_harmonic (L : ℕ) (hL : 2 ≤ L) (f : ℝ → ℝ)
    (hz : f 0 = 0) (he : ∀ t, f (-t) = f t) (C : ℝ)
    (h : C * (L:ℝ)^2 ≤ total L f) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧ C*(L:ℝ)/((L:ℝ)-1) ≤ f l := by
  obtain ⟨l,hl,hll,hf⟩ := select L hL f hz he
  have hp : (2:ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨l,hl,hll,(div_le_iff₀ (by linarith : 0 < (L:ℝ)-1)).mpr ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by linarith)
  nlinarith only [h.trans hf]

theorem S_neg (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) :
    S N c θ (-t) = - S N c θ t := by
  simp [S,neg_mul]

theorem one_frequency {N : ℕ} {θ : ℕ → ℝ} {d : ℝ} (L : ℕ) (hL : 2≤L)
    (hs : Spaced N θ d) (c : ℕ → ℝ) (hl : 4*π ≤ (L:ℝ)*d) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧ 3/8*(∑ i ∈ range N, c i^2)*(L:ℝ)/((L:ℝ)-1) ≤ S N c θ l ^2 := by
  apply choose_harmonic L hL (fun t => S N c θ t ^ 2) (by simp [S]) (by simp [S_neg])
  rw [mul_right_comm]
  exact lower_frame L hs c hl

variable {α : Type*}
def pairPower (s : Finset α) (n : α → ℕ) (θ x y : α → ℕ → ℝ) (t : ℝ) :=
  ∑ e ∈ s, (S (n e) (x e) (θ e) t ^2 + S (n e) (y e) (θ e) t ^2)

/-- Each block has its own angles. The same harmonic serves both signed
coordinates in every block, even with zero or negative weights. -/
theorem joint (s : Finset α) (n : α → ℕ) (θ x y w : α → ℕ → ℝ) (d : α → ℝ)
    (L : ℕ) (hL : 2≤L) (hs : ∀ e ∈ s, Spaced (n e) (θ e) (d e))
    (hl : ∀ e ∈ s, 4*π ≤ (L:ℝ)*d e)
    (hw : ∀ e ∈ s, ∀ i < n e, w e i ≤ x e i ^ 2 + y e i ^ 2) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧
      3/8*(∑ e ∈ s, ∑ i ∈ range (n e), w e i)*(L:ℝ)/((L:ℝ)-1) ≤ pairPower s n θ x y l := by
  apply choose_harmonic L hL (pairPower s n θ x y) (by simp [pairPower,S])
    (by simp [pairPower,S_neg])
  unfold total pairPower
  have swap (p : ℕ) :
      (∑ q ∈ range L, ∑ e ∈ s,
        (S (n e) (x e) (θ e) ((p:ℝ)-q)^2+S (n e) (y e) (θ e) ((p:ℝ)-q)^2)) =
      ∑ e ∈ s, ∑ q ∈ range L,
        (S (n e) (x e) (θ e) ((p:ℝ)-q)^2+S (n e) (y e) (θ e) ((p:ℝ)-q)^2) := sum_comm
  simp_rw [swap]
  rw [sum_comm (s:=range L) (t:=s),mul_right_comm,mul_sum]
  refine sum_le_sum fun e he => ?_
  simp_rw [sum_add_distrib]
  have ew : (∑ i ∈ range (n e), w e i) ≤
      (∑ i ∈ range (n e), x e i ^2)+(∑ i ∈ range (n e), y e i ^2) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => hw e he i (mem_range.mp hi)
  apply (mul_le_mul_of_nonneg_left ew (by positivity : 0 ≤ 3/8*(L:ℝ)^2)).trans
  rw [mul_add]
  exact add_le_add (lower_frame L (hs e he) (x e) (hl e he)) (lower_frame L (hs e he) (y e) (hl e he))

def G (u v : ℝ) := (u+v)/2
def H (u v : ℝ) := (u-v)/2
theorem branch (c u v : ℝ) : (c*G u v)^2+(c*H u v)^2 = c^2*((u^2+v^2)/2) := by
  unfold G H
  ring

theorem two_marks (s : Finset α) (n : α → ℕ) (θ c u v : α → ℕ → ℝ) (d : α → ℝ)
    (L : ℕ) (hL : 2≤L) (hs : ∀ e ∈ s, Spaced (n e) (θ e) (d e))
    (hl : ∀ e ∈ s, 4*π ≤ (L:ℝ)*d e)
    (hu : ∀ e ∈ s, ∀ i < n e, u e i ^ 2 = 1)
    (hv : ∀ e ∈ s, ∀ i < n e, v e i ^ 2 = 1) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧
      3/8*(∑ e ∈ s, ∑ i ∈ range (n e), c e i^2)*(L:ℝ)/((L:ℝ)-1) ≤
      pairPower s n θ (fun e i => c e i*G (u e i) (v e i))
        (fun e i => c e i*H (u e i) (v e i)) l := by
  refine joint s n θ _ _ (fun e i => c e i^2) d L hL hs hl ?_
  intro e he i hi
  rw [branch,hu e he i hi,hv e he i hi]
  exact le_of_eq (by ring)

#print axioms select
#print axioms choose_harmonic
#print axioms one_frequency
#print axioms joint
#print axioms branch
#print axioms two_marks
end PrimeOrb.Fejer31
end

/- FejerSpacing31/FejerSpacing31.lean -/
noncomputable section
namespace SuperZeta.FejerSpacing31
open Real MellinRootPeeling QuartetShiftContinuation MellinCylinderRotation
set_option maxHeartbeats 1000000

def R (N : ℕ) : ℝ := π * N + 1
def θ (δ : ℝ) (i : ℕ) : ℝ := 2 * δ * logRadius i
def Δ (δ : ℝ) (N : ℕ) : ℝ := δ * (π - 2) / R N

variable {N i j : ℕ} {δ : ℝ}

theorem gap_pos (hd : 0 < δ) (N : ℕ) : 0 < Δ δ N := by
  have hp : 0 < π - 2 := by linarith [pi_gt_three]
  unfold Δ R
  positivity

theorem strip (hi : i < N) :
    1 < ‖upper i‖ ∧ ‖upper i‖ ≤ R N ∧
    π * (i:ℝ) + π/2 ≤ ‖upper i‖ ∧ ‖upper i‖ ≤ π * ((i:ℝ)+1) + 1 := by
  have h := recovered_radius_strip i
  rw [recover_from_mellin_alone] at h
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  refine ⟨?_,h.2.trans (by unfold R; gcongr),?_,h.2⟩
  · nlinarith [pi_gt_three,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) i)]
  · linarith [h.1]

private theorem log_gap {x y r : ℝ} (hx : 0 < x) (hxy : x ≤ y) (h : y ≤ r) :
    (y-x)/r ≤ log y - log x := by
  have hy := hx.trans_le hxy
  have ht := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at ht
  calc
    _ ≤ (y-x)/y := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy h
    _ = 1 - x/y := by rw [sub_div,div_self hy.ne']
    _ ≤ _ := by linarith

private theorem scaled {x y k : ℝ} (hd : 0 < δ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ R N) (hk : k * (π-2) ≤ 2*(y-x)) :
    k * Δ δ N ≤ 2 * δ * log y - 2 * δ * log x := by
  have hr := (hx.trans_le hxy).trans_le hy
  calc
    _ = δ * (k * (π-2)) / R N := by unfold Δ; ring
    _ ≤ δ * (2*(y-x)) / R N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hd.le) hr.le
    _ = 2 * δ * ((y-x)/R N) := by ring
    _ ≤ 2 * δ * (log y - log x) := mul_le_mul_of_nonneg_left (log_gap hx hxy hy) (by positivity)
    _ = _ := by ring

theorem lower (hd : 0 < δ) (hi : i < N) :
    ((i:ℝ)+1/2) * Δ δ N ≤ θ δ i := by
  obtain ⟨ha,hb,hc,_⟩ := strip hi
  have hk : ((i:ℝ)+1/2) * (π-2) ≤ 2*(‖upper i‖-1) := by
    nlinarith [pi_gt_three,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) i),
      Nat.cast_nonneg (α := ℝ) i]
  rw [θ,logRadius,recover_from_mellin_alone]
  simpa using scaled hd zero_lt_one ha.le hb hk

theorem half_gap (hd : 0 < δ) (hi : i < N) : Δ δ N / 2 ≤ θ δ i := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (gap_pos hd N).le
  linarith [lower hd hi]

theorem spacing (hd : 0 < δ) (hi : i < N) (hj : j < N) (hij : i ≤ j) :
    ((j:ℝ)-i) * Δ δ N ≤ θ δ j - θ δ i := by
  rcases hij.eq_or_lt with rfl|hij
  · simp
  obtain ⟨ha,_,_,hb⟩ := strip hi
  obtain ⟨_,hc,he,_⟩ := strip hj
  have hg : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hk : ((j:ℝ)-i)*(π-2) ≤ 2*(‖upper j‖-‖upper i‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hg pi_pos.le]
  have hxy : ‖upper i‖ ≤ ‖upper j‖ := by
    linarith [mul_nonneg (show 0 ≤ (j:ℝ)-i by linarith) (show 0 ≤ π-2 by linarith [pi_gt_three])]
  simp only [θ,logRadius,recover_from_mellin_alone]
  exact scaled hd (zero_lt_one.trans ha) hxy hc hk

theorem reflected (hd : 0 < δ) (hi : i < N) (hj : j < N) :
    ((i:ℝ)+j+1) * Δ δ N ≤ θ δ i + θ δ j := by
  linarith [lower hd hi,lower hd hj]

theorem upper_angle (hd : 0 < δ) (hi : i < N) (h : 2*δ*log (R N) ≤ π/2) :
    θ δ i ≤ π/2 := by
  obtain ⟨ha,hb,_⟩ := strip hi
  rw [θ,logRadius,recover_from_mellin_alone]
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans ha) hb) (by positivity)) h

#print axioms gap_pos
#print axioms strip
#print axioms lower
#print axioms half_gap
#print axioms spacing
#print axioms reflected
#print axioms upper_angle
end SuperZeta.FejerSpacing31
end

/- Mixed31/Cone31.lean -/
/- ConeArc31/ConeArc31.lean -/
namespace PrimeOrb.ConeArc31
open Real

private theorem chord {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) (h' : x ≤ π-a) :
    0.63*a ≤ sin x := by
  have hc : 0.63 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d2])
  have hl (u : ℝ) (hu : a ≤ u) (hu' : u ≤ π/2) : 0.63*a ≤ sin u :=
    (mul_le_mul hc hu ha (by positivity)).trans (Real.mul_le_sin (ha.trans hu) hu')
  rcases le_total x (π/2) with hx|hx
  · exact hl x h hx
  · rw [← sin_pi_sub x]
    exact hl _ (by linarith) (by linarith)

private theorem reflect (x : ℝ) : sin (14*π-x) = -sin x := by
  rw [show 14*π = (7:ℕ)*(2*π) by push_cast; ring]
  exact sin_nat_mul_two_pi_sub x 7

theorem arc {k r h t v : ℝ} (hk : 13.84 ≤ k ∧ k ≤ 13.85) (hr : 8.99 ≤ r)
    (hh : h ≤ 0.01) (hv : π ≤ v ∧ k*v ≤ 14*π) (he : h ≤ r*sin v - sin (k*v))
    (ht : 0.18 ≤ t ∧ t ≤ v) : h ≤ r*sin t - sin (k*t) := by
  have hk0 : 0 ≤ k := by linarith [hk.1]
  have hr0 : 0 ≤ r := by linarith
  have hp := pi_gt_d2
  rcases le_total t (π-0.18) with h1|h1
  · have hx := chord (by norm_num : (0:ℝ) ≤ 0.18) ht.1 h1
    have hprod := mul_le_mul hr hx (by norm_num) hr0
    linarith [Real.sin_le_one (k*t)]
  rcases le_total t π with h2|h2
  · have lo : 13*π+0.1 ≤ k*t := by
      linarith [mul_le_mul hk.1 h1 (by linarith) hk0]
    have hi : k*t ≤ 14*π-0.1 := by
      linarith [mul_le_mul hk.2 h2 (by linarith [ht.1]) (by norm_num)]
    have hx := chord (a := 0.1) (x := 14*π-k*t) (by norm_num) (by linarith) (by linarith)
    rw [reflect] at hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1] : 0 ≤ t) h2
    linarith [mul_nonneg hr0 hs]
  · have h3 : v ≤ π+π/2 := by
      linarith [mul_le_mul_of_nonneg_right hk.1 (by linarith [hv.1] : 0 ≤ v),hv.2]
    have hs : sin v ≤ sin t := by
      rw [← sin_pi_sub v,← sin_pi_sub t]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.2])
    have hk' : 14*π-k*t ≤ π/2 := by
      linarith [mul_le_mul hk.1 h2 pi_pos.le hk0]
    have hy := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ 14*π-k*v by linarith [hv.2]) hk'
      (by linarith [mul_le_mul_of_nonneg_left ht.2 hk0])
    rw [reflect,reflect] at hy
    linarith [mul_le_mul_of_nonneg_left hs hr0]

#print axioms arc
end PrimeOrb.ConeArc31

/- Mixed31/Cone.lean.in -/
noncomputable section
namespace PrimeOrb.Cone31
open Real Finset
set_option maxHeartbeats 900000

def dot (k r t : ℝ) := r*sin t - sin (k*t)
def det (k u v : ℝ) := sin u*sin (k*v) - sin (k*u)*sin v
def chord (k u v : ℝ) := (sin (k*u)-sin (k*v))/(sin u-sin v)

theorem chord_eq (k u v : ℝ) (hne : sin u ≠ sin v) :
    dot k (chord k u v) u = dot k (chord k u v) v := by
  unfold dot chord
  have h := sub_ne_zero.mpr hne
  field_simp
  ring

/-- Only the adjacent upper endpoints and the first two phases have to
be certified. No summation up to the cutoff is used. -/
theorem support {k r h : ℝ} {N : ℕ} (t : ℕ → ℝ) (hs : StrictMono t)
    (hk : 13.84 ≤ k ∧ k ≤ 13.85) (hr : 8.99 ≤ r) (hh : h ≤ 0.01)
    (h0 : h ≤ dot k r (t 0)) (h1 : 0.18 ≤ t 1)
    (hv : π ≤ t (N-1) ∧ k*t (N-1) ≤ 14*π) (he : h ≤ dot k r (t (N-1))) :
    ∀ i < N, h ≤ dot k r (t i) := by
  intro i hi
  by_cases e : i=0
  · exact e.symm ▸ h0
  exact PrimeOrb.ConeArc31.arc hk hr hh hv he
    ⟨h1.trans (hs.monotone (by omega)),hs.monotone (by omega)⟩

theorem distance (r h m A B : ℝ) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hp : h*m ≤ r*(A-B) + (A+B)) :
    h^2/(2*(1+r^2))*m^2 ≤ A^2+B^2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (mul_nonneg hh hm) hp 2
  nlinarith only [he,sq_nonneg (r*(A+B)-(A-B))]

theorem aggregate {N : ℕ} (t c : ℕ → ℝ) (k r h A B : ℝ) (hh : 0 ≤ h)
    (hc : ∀ i < N, 0 ≤ c i) (hs : ∀ i < N, h ≤ dot k r (t i))
    (hm : A-B = ∑ i ∈ range N, c i*sin (t i))
    (hp : A+B = -(∑ i ∈ range N, c i*sin (k*t i))) :
    h^2/(2*(1+r^2))*(∑ i ∈ range N, c i)^2 ≤ A^2+B^2 := by
  apply distance _ _ _ _ _ hh (sum_nonneg fun i hi => hc i (mem_range.mp hi))
  rw [hm,hp,← sub_eq_add_neg,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have e := mul_le_mul_of_nonneg_left (hs i (mem_range.mp hi)) (hc i (mem_range.mp hi))
  unfold dot at e
  linarith

def chordWeight (r h u v : ℝ) := (r*h/(1+r^2)-sin v)/(sin u-sin v)
theorem equality {k r h u v : ℝ} (hu : dot k r u=h) (hv : dot k r v=h)
    (hne : sin u ≠ sin v) :
    let x := chordWeight r h u v
    ((x*sin u+(1-x)*sin v)^2+(x*sin (k*u)+(1-x)*sin (k*v))^2)/2 =
      h^2/(2*(1+r^2)) := by
  let x := chordWeight r h u v
  have e : x*sin u+(1-x)*sin v = r*h/(1+r^2) := by
    unfold x chordWeight
    have hn := sub_ne_zero.mpr hne
    have hd : 0 < 1+r^2 := by positivity
    field_simp
    ring
  have f : x*sin (k*u)+(1-x)*sin (k*v) = -(h/(1+r^2)) := by
    unfold dot at hu hv
    calc
      _ = r*(x*sin u+(1-x)*sin v) - h := by
        linear_combination -x*hu-(1-x)*hv
      _ = _ := by rw [e]; field_simp; ring
  change ((x*sin u+(1-x)*sin v)^2+(x*sin (k*u)+(1-x)*sin (k*v))^2)/2 = _
  rw [e,f]
  field_simp
  ring

/-- The positive coefficients are the three opposite signed minors,
divided by their sum. This supplies an exact zero, without rounding. -/
theorem cancel {k u w t : ℝ} (ha : det k w t < 0)
    (hb : det k t u < 0) (hc : det k u w < 0) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=1 ∧
      a*sin u+b*sin w+c*sin t=0 ∧ a*sin (k*u)+b*sin (k*w)+c*sin (k*t)=0 := by
  let d := det k w t + det k t u + det k u w
  have hd : d < 0 := by unfold d; linarith
  refine ⟨_,_,_,div_pos_of_neg_of_neg ha hd,div_pos_of_neg_of_neg hb hd,
    div_pos_of_neg_of_neg hc hd,?_,?_,?_⟩
  · rw [← add_div,← add_div]
    exact div_self hd.ne
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
    apply div_eq_zero_iff.mpr
    left
    unfold det; ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
    apply div_eq_zero_iff.mpr
    left
    unfold det; ring

#print axioms chord_eq
#print axioms support
#print axioms distance
#print axioms aggregate
#print axioms equality
#print axioms cancel
end PrimeOrb.Cone31
end

/- Mixed31/Quartets.lean.in -/
noncomputable section
namespace SuperZeta.Quartets31
open Real Finset Filter PrimeOrb.Fejer31
open MellinRootPeeling QuartetShiftContinuation MellinCylinderRotation CylinderPhase
open SpinGrid31 Mixed31 FejerSpacing31
open scoped Topology Quaternion
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem ordered {h : ℝ} (hh : 0<h) : StrictMono (θ h) := by
  intro i j hij
  have e := spacing (N:=j+1) hh (show i<j+1 by omega) (by omega : j<j+1) hij.le
  exact sub_pos.mp ((mul_pos (sub_pos.mpr (show (i:ℝ)<j by exact_mod_cast hij))
    (gap_pos hh (j+1))).trans_le e)

theorem spaced {h : ℝ} (hh : 0<h) (N : ℕ) (harc : 2*h*log (R N) ≤ π/2) :
    Spaced N (θ h) (Δ h N) := by
  have hd := gap_pos hh N
  exact ⟨hd,fun _ hi => ⟨(le_trans (by positivity) (half_gap hh hi)),upper_angle hh hi harc⟩,
    fun _ hi _ hj hle => spacing hh hi hj hle,fun _ hi _ hj => reflected hh hi hj⟩

theorem normal (N : ℕ) (a b : ℝ) (c : ℕ → ℝ) (l : ℕ) :
    A (range N) c (packet (l*a) (l*b)) - B (range N) c (packet (l*a) (l*b)) =
      S N c (θ (b-a)) l := by
  rw [sum_gap,S]
  refine sum_congr rfl fun i _ => ?_
  rw [packet,phase,θ]
  congr 2
  ring

theorem along (N : ℕ) (a b k : ℝ) (h : k*(b-a)=a+b) (c : ℕ → ℝ) :
    A (range N) c (packet a b) + B (range N) c (packet a b) =
      -(∑ i ∈ range N, c i * sin (k*θ (b-a) i)) := by
  rw [A,B,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add,← mul_neg,packet,θ]
  simp only [painted,turn,Quaternion.imI_mul,Quaternion.imJ_mul,zero_mul,mul_zero,
    add_zero,zero_add,sub_zero,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
  rw [← sin_add]
  rw [show -2*a*logRadius i + -2*b*logRadius i =
      -(k*(2*(b-a)*logRadius i)) by linear_combination (2*logRadius i)*h,sin_neg]

/-- An application to the actual symmetric/antisymmetric coordinates.
The extremal chord data and three determinants are certified separately. -/
theorem support {N : ℕ} (a b k r h : ℝ) (hab : 0 < b-a) (hk : k*(b-a)=a+b)
    (hk' : 13.84 ≤ k ∧ k ≤ 13.85) (hr : 8.99 ≤ r)
    (hh : 0<h ∧ h≤0.01) (h0 : h ≤ PrimeOrb.Cone31.dot k r (θ (b-a) 0))
    (h1 : 0.18 ≤ θ (b-a) 1)
    (hv : π ≤ θ (b-a) (N-1) ∧ k*θ (b-a) (N-1) ≤ 14*π)
    (he : h ≤ PrimeOrb.Cone31.dot k r (θ (b-a) (N-1)))
    (c : ℕ → ℝ) (hc : ∀ i < N, 0 ≤ c i) :
    h^2/(2*(1+r^2))*(∑ i ∈ range N, c i)^2 ≤
      A (range N) c (packet a b)^2+B (range N) c (packet a b)^2 := by
  have hs := PrimeOrb.Cone31.support (θ (b-a)) (ordered hab) hk' hr hh.2 h0 h1 hv he
  refine PrimeOrb.Cone31.aggregate _ c k r h _ _ hh.1.le hc hs ?_ (along N a b k hk c)
  simpa only [S,Nat.cast_one,one_mul] using normal N a b c 1

theorem measured_power (n : ℕ) (a b : ℝ) (l : ℕ) :
    Tendsto (fun M => gap ((obs a b n M).1^l,(obs a b n M).2^l)) atTop
      (𝓝 (sin (l*θ (b-a) n))) := by
  have hc : Continuous gap := by simp only [funext gap_pair]; fun_prop
  have e := hc.continuousAt.tendsto.comp
    ((powers_limit n a l).prodMk_nhds (powers_limit n b l))
  rw [phase,show 2*(l*b-l*a)*logRadius n = (l:ℝ)*θ (b-a) n by unfold θ; ring] at e
  exact e

def error (a b : ℝ) (l M n : ℕ) : ℝ :=
  sin (l*θ (b-a) n) - gap ((obs a b n M).1^l,(obs a b n M).2^l)

theorem uniform (N L : ℕ) (a b : ℝ) :
    ∀ᶠ M in atTop, ∀ l ∈ range L, (∑ i ∈ range N, (error a b l M i)^2) ≤ 1/100 := by
  refine (eventually_all_finset (range L)).2 fun l _ => ?_
  have ht : Tendsto (fun M => ∑ i ∈ range N, (error a b l M i)^2) atTop (𝓝 0) := by
    have first (i : ℕ) : Tendsto (fun M => (error a b l M i)^2) atTop (𝓝 0) := by
      have he := (tendsto_const_nhds (x:=sin (l*θ (b-a) i)) |>.sub (measured_power i a b l)).pow 2
      simpa only [error,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using he
    simpa using tendsto_finsetSum (range N) (fun i _ => first i)
  exact ht.eventually (ge_mem_nhds (by norm_num))

theorem signed {a b : ℝ} (N L : ℕ) (hL : 2≤L) (hp : 0<b-a)
    (harc : 2*(b-a)*log (R N) ≤ π/2) (hl : 4*π ≤ L * Δ (b-a) N) :
    ∀ᶠ M in atTop, ∀ c : ℕ → ℝ, ∃ l : ℕ, 1 ≤ l ∧ l < L ∧
      let f := fun i => ((obs a b i M).1^l,(obs a b i M).2^l)
      (∑ i ∈ range N, c i^2)/8 ≤ (A (range N) c f)^2 + (B (range N) c f)^2 := by
  filter_upwards [uniform N L a b] with M hM c
  obtain ⟨l,hlp,hll,he⟩ := one_frequency L hL (spaced hp N harc) c hl
  let f := fun i => ((obs a b i M).1^l,(obs a b i M).2^l)
  let T := ∑ i ∈ range N, c i^2
  let W := S N c (θ (b-a)) l
  let X := A (range N) c f
  let Y := B (range N) c f
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hw : 3/8*T ≤ W^2 := by
    apply le_trans _ he
    rw [le_div_iff₀ (by linarith : 0 < (L:ℝ)-1)]
    dsimp [T] at *
    linarith
  have eh : W-(X-Y)=∑ i ∈ range N, c i*error a b l M i := by
    unfold X Y W
    rw [sum_gap,S,← sum_sub_distrib]
    simp only [f,error,mul_sub]
  have small : (W-(X-Y))^2 ≤ T*(1/100) := by
    rw [eh]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (hM l (mem_range.mpr hll)) ht)
  refine ⟨l,hlp,hll,?_⟩
  change T/8 ≤ X^2+Y^2
  nlinarith only [hw,ht,small,sq_nonneg (X+Y),sq_nonneg (4*W-5*(X-Y))]

#print axioms ordered
#print axioms spaced
#print axioms normal
#print axioms along
#print axioms support
#print axioms measured_power
#print axioms uniform
#print axioms signed
end SuperZeta.Quartets31
end
