import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace PrimeOrb.Windows
open Real MeasureTheory
open scoped BigOperators Topology
def width (h : ℝ) := log (2/h)

theorem width_pos {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) : 0 < width h :=
  log_pos ((one_lt_div hp).mpr (by linarith))

/-- Weighted overlap at one point. For indicator differences use the
sum of the two overlap bounds. -/
theorem weighted {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {c : ℝ} (budget : ∑ i ∈ s, w i ≤ c) :
    (∑ i ∈ s, w i * a i)^2 ≤ c * ∑ i ∈ s, w i * (a i)^2 := by
  have eq (i : ι) (hi : i ∈ s) : √(w i) * (√(w i)*a i) = w i * a i := by
    rw [← mul_assoc,mul_self_sqrt (hw i hi)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i)*a i)
  rw [Finset.sum_congr rfl eq] at h
  have e : ∑ i ∈ s, (√(w i))^2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl (fun i hi => sq_sqrt (hw i hi))
  have q : ∑ i ∈ s, (√(w i)*a i)^2 = ∑ i ∈ s, w i * (a i)^2 :=
    Finset.sum_congr rfl (fun i hi => by rw [mul_pow,sq_sqrt (hw i hi)])
  rw [e,q] at h
  exact h.trans (mul_le_mul_of_nonneg_right budget
    (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))

/-- Dual inequality on the span of the tested intervals. The loss
incorporates the common Z(r)^(-2κ) and the uniform implicit constant. -/
def Dual {ι : Type*} (s : Finset ι) (w h S : ι → ℝ) (A loss : ℝ) :=
  ∀ a : ι → ℝ, (∑ i ∈ s, w i * a i * h i * (S i - A))^2 ≤
    loss * ∑ i ∈ s, w i * (a i)^2 * h i * (width (h i))^2

theorem simultaneous {ι : Type*} {s : Finset ι} {w h S : ι → ℝ} {A loss : ℝ}
    (hh : ∀ i ∈ s, 0 < h i ∧ h i ≤ 1) (hl : 0 ≤ loss)
    (dual : Dual s w h S A loss) :
    ∑ i ∈ s, w i*h i / (width (h i))^2 * |S i - A|^2 ≤ loss := by
  let a i := (S i - A) / (width (h i))^2
  let p i := w i*h i / (width (h i))^2 * |S i - A|^2
  have e (i : ι) (_ : i ∈ s) : w i*a i*h i*(S i - A) = p i := by
    unfold a p
    rw [sq_abs]
    ring
  have q (i : ι) (hi : i ∈ s) : w i*(a i)^2*h i*(width (h i))^2 = p i := by
    have hp := width_pos (hh i hi).1 (hh i hi).2
    unfold a p
    rw [sq_abs]
    field_simp
  have d := dual a
  rw [Finset.sum_congr rfl e,Finset.sum_congr rfl q] at d
  change ∑ i ∈ s, p i ≤ loss
  by_contra! hf
  nlinarith

theorem charge {ι : Type*} {s : Finset ι} {w h S U : ι → ℝ} {A Q loss b M : ℝ}
    (hh : ∀ i ∈ s, 0 < h i ∧ h i ≤ 1) (hl : 0 ≤ loss)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 < U i)
    (ha : A ≤ Q) (hb : 0 < b) (hm : 0 < M)
    (dual : Dual s w h S A loss) :
    (∑ i ∈ s.filter (fun i => Q + 6*b/(M*U i) ≤ S i),
      w i*h i / ((U i)^2 * (width (h i))^2)) ≤ loss / (6*b/M)^2 := by
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  apply le_trans _ (simultaneous hh hl dual)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun i => Q + 6*b/(M*U i) ≤ S i) s) ?_)
  · apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hi
    have hp := (hh i hs).1
    have up := hu i hs
    have wp := hw i hs
    have lp := width_pos hp (hh i hs).2
    have ge : 6*b/(M*U i) ≤ S i - A := by linarith
    rw [sq_abs]
    calc
      _ = w i*h i/(width (h i))^2 * (6*b/(M*U i))^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ge 2) (by positivity)
  · intro i hi _
    have hp := (hh i hi).1
    have wp := hw i hi
    positivity

/-- Strict mean comparison implies a strict interior point, independently
of values assigned to the two endpoints. -/
theorem interior {f : ℝ → ℝ} {l r Y : ℝ} (lt : l < r)
    (hf : IntervalIntegrable f volume l r)
    (mean : (∫ v in l..r, f v)/(r-l) < Y) :
    ∃ v ∈ Set.Ioo l r, f v < Y := by
  by_contra! hn
  have ge : (∫ _ in l..r, Y) ≤ ∫ v in l..r, f v := by
    rw [intervalIntegral.integral_of_le lt.le,intervalIntegral.integral_of_le lt.le]
    apply setIntegral_mono_ae_restrict (intervalIntegrable_const.1) hf.1
    rw [← MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hn)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ge
  exact (not_lt_of_ge ge) (by simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr lt)).mp mean)

/-- Both explicit tests at fixed h. s is replaced by
Z(r)^(-1/2)=exp((r-R)/2)/(M*b^49). -/
theorem gain {B Q A h b M U d m : ℝ}
    (hp : 0 < h) (hu : 0 < U) (hb : 0 < b) (hm : 0 < M) (ha : A < Q)
    (route :
      (B*width h*exp (d/2)*U ≤ 2*√h*b^50 ∧
       m ≤ 3*B*√h*width h*exp (d/2)/(M*b^49)) ∨
      (2*B^2*Q*(width h)^2*exp d*U^2 ≤ 36*h*b^100 ∧
       m^2 ≤ 2*Q*B^2*h*(width h)^2*exp d/(M^2*b^98))) :
    A + m/h < Q + 6*b/(M*U) := by
  have bound : m ≤ (6*b/(M*U))*h := by
    rcases route with ⟨c,k⟩|⟨c,k⟩
    · apply le_trans k
      field_simp
      have e := mul_le_mul_of_nonneg_left c (sqrt_nonneg h)
      nlinarith only [e, congrArg (fun z : ℝ => z*b^50) (sq_sqrt hp.le)]
    · by_contra! fail
      have hs : (6*b/(M*U)*h)^2 < m^2 := by nlinarith [show 0 < 6*b/(M*U)*h by positivity]
      have h' := hs.trans_le k
      field_simp at h'
      linarith only [h',c]
  exact add_lt_add_of_lt_of_le ha ((div_le_iff₀ hp).mpr bound)

#print axioms weighted
#print axioms simultaneous
#print axioms charge
#print axioms interior
#print axioms gain
/-- The range used for the reverse direction of 29.5. The chosen m is
unbounded, so any prescribed finite list of early levels can be skipped. -/
theorem cover (lam Q : ℝ) (hl : 0 < lam) (hq : 0 < Q) (N : ℕ) :
    ∀ᶠ t : ℝ in Filter.atTop, ∃ m : ℕ, N ≤ m ∧
      lam*(m*Q) ≤ t ∧ t ≤ (lam+2)*(m*Q)-1 := by
  let k : ℕ := max N ⌈(lam*Q+1)/(2*Q)⌉₊
  filter_upwards [Filter.eventually_ge_atTop (k*(lam*Q))] with t ht
  let m := ⌊t/(lam*Q)⌋₊
  have km : k ≤ m := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ht)
  have he : t < ((m:ℝ)+1)*(lam*Q) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hr : (lam*Q+1)/(2*Q) ≤ m := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans km))
  have h1 := (div_le_iff₀ (by positivity)).mp hr
  have hn : 0 ≤ t := le_trans (by positivity) ht
  refine ⟨m,(le_max_left _ _).trans km,?_,?_⟩
  · have e : (m:ℝ) ≤ t/(lam*Q) := Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ (by positivity)).mp e]
  · linarith

/-- A single density exponent parameter d covers the square (d=2)
and pointwise (d=1) bounds, with the strict 4/5 and 2/5 cutoffs. -/
theorem density_exponents {d δ : ℝ} (_hd : 0 < d) (hδ : 0 < δ) (hcut : δ < 2*d/5) :
    ∃ δ' ξ c : ℝ, δ < δ' ∧ δ' < 2*d/5 ∧ 0 < ξ ∧ 0 < c ∧
      ∀ t U w : ℝ, 0 ≤ t → U ≤ δ'*t → 0 ≤ w →
        (-w*(d*t-5/2*U) ≤ -c*w*t ∧
         -w*(d*t-2*(1+ξ)*U) ≤ -c*w*t) := by
  let δ' := (δ + 2*d/5)/2
  have dl : δ < δ' := by unfold δ'; linarith
  have du : δ' < 2*d/5 := by unfold δ'; linarith
  have dp := hδ.trans dl
  refine ⟨δ',1/4,d-5/2*δ',dl,du,by norm_num,by linarith,?_⟩
  intro t U w _ hu hw
  have he := mul_le_mul_of_nonneg_left hu hw
  constructor <;> linarith

/-- Uniform normalization of the explicit formula error, including
arbitrarily tiny intervals below the lower averaging width. -/
theorem local_error {D t a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (d : D ≤ t/2) (u : D + log (1/a) ≤ t) :
    (exp (-(D + log (1/a))) + exp (-t) + h*exp (-t/2)) / max h a ≤ 3*exp (-D) := by
  have e : exp (-(D + log (1/a))) = a * exp (-D) := by
    rw [neg_add,exp_add,one_div,log_inv,neg_neg,exp_log ha,mul_comm]
  have e1 : exp (-t) ≤ a*exp (-D) := (exp_le_exp.mpr (neg_le_neg u)).trans_eq e
  have e2 := exp_le_exp.mpr (show -t/2 ≤ -D by linarith)
  rw [div_le_iff₀ (lt_of_lt_of_le ha (le_max_right h a)),e]
  linarith [mul_le_mul_of_nonneg_right (le_max_right h a) (exp_pos (-D)).le,
    mul_le_mul_of_nonneg_right (le_max_left h a) (exp_pos (-D)).le,
    mul_le_mul_of_nonneg_left e2 hh.le]

theorem dyadic (a h : ℝ) (ha : 0 < a) (_hh : 0 < h) (hu : h ≤ 1) {N : ℕ}
    (cover : 1 ≤ 2^N*a) :
    ∃ j ≤ N, h ≤ 2^j*a ∧ 2^j*a ≤ 2*max h a := by
  have he : ∃ j : ℕ, h ≤ 2^j*a := ⟨N,hu.trans cover⟩
  refine ⟨Nat.find he, Nat.find_min' he (hu.trans cover), Nat.find_spec he, ?_⟩
  cases eq : Nat.find he with
  | zero => rw [pow_zero,one_mul]; linarith [le_max_right h a]
  | succ j =>
    have e : ¬ h ≤ 2^j*a := Nat.find_min he (by omega)
    rw [pow_succ]
    linarith [le_max_left h a]

#print axioms cover
#print axioms density_exponents
#print axioms local_error
#print axioms dyadic

open Set
open scoped Interval
def K (f : ℝ → ℝ) (a t D u : ℝ) :=
  (∫ w in u..D, f w) - a * exp (-(t+u)/2)

/-- A contact with the decreasing envelope controls all subsequent
lengths, including lengths arbitrarily close to zero. -/
theorem contact {f : ℝ → ℝ} {a t D u : ℝ}
    (int : IntegrableOn f (Icc 0 D)) (hu : 0 ≤ u)
    (maxim : ∀ v ∈ Icc u D, K f a t D v ≤ K f a t D u)
    {h : ℝ} (hp : 0 ≤ h) (he : u+h ≤ D) :
    a * exp (-(t+u)/2) * (1-exp (-h/2)) ≤ ∫ w in 0..h, f (u+w) := by
  have step : IntervalIntegrable f volume u (u+h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (int.mono_set (Icc_subset_Icc hu he))
  have rest : IntervalIntegrable f volume (u+h) D :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le he).mpr
      (int.mono_set (Icc_subset_Icc (by linarith) le_rfl))
  have m := maxim (u+h) ⟨by linarith, he⟩
  unfold K at m
  rw [show -(t+(u+h))/2 = -(t+u)/2 + -h/2 by ring, exp_add,
    ← intervalIntegral.integral_add_adjacent_intervals step rest] at m
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  linarith

/-- The uniform primitive approximation is used only to separate
maxima. The final comparison is for the exact primitive. -/
theorem all_tails {f : ℝ → ℝ} {F : ℝ → ℝ} {m t R r L L₀ D : ℝ}
    (hr : -R < r) (hr' : r ≤ R) (hlen : L+2*R ≤ D)
    (hl : 0 ≤ L₀) (hlt : L₀ < L) (hm : 0 < m)
    (int : IntegrableOn f (Icc 0 D))
    (near : ∃ w ∈ Icc 0 L₀, 3*m/4 < F (t+w))
    (upper : ∀ s, F s ≤ m)
    (far : m * exp (-L/2) < (m/2 * exp (-L₀/2))/4)
    (approx : ∀ w ∈ Icc 0 D, |exp (t/2)*K f (m/4) t D w -
      exp (-w/2) * (F (t+w)-m/4)| ≤ (m/2 * exp (-L₀/2))/4)
    (S : ℝ → ℝ → ℝ) (Q : ℝ)
    (translate : ∀ u ∈ Ico 0 L, ∀ w ∈ Icc 0 (r+R), S u (r-w)-Q = f (u+w)) :
    ∃ u ∈ Ico 0 L, ∀ h ∈ Ioc 0 (r+R),
      (m/4 * exp (-L/2)) * exp (-t/2) * (1-exp (-h/2)) ≤
        ∫ v in r-h..r, S u v - Q := by
  have hD : 0 ≤ D := by linarith
  have ci : ContinuousOn (fun u => ∫ w in u..D, f w) (Icc 0 D) := by
    rw [← uIcc_of_le hD] at int ⊢
    exact intervalIntegral.continuousOn_primitive_interval_left int
  have ck : ContinuousOn (K f (m/4) t D) (Icc 0 D) := by
    unfold K
    exact ci.sub (by fun_prop)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hD) ck
  obtain ⟨w,hw,hf⟩ := near
  have hw' : w ∈ Icc 0 D := ⟨hw.1, by linarith [hw.2]⟩
  have low := (abs_le.mp (approx w hw')).1
  have high := (abs_le.mp (approx u hu)).2
  have gap : u < L := by
    by_contra! le
    have a := mul_le_mul (exp_le_exp.mpr (show -L₀/2 ≤ -w/2 by linarith [hw.2]))
      (show m/2 ≤ F (t+w)-m/4 by linarith) (by positivity) (exp_pos _).le
    have b : exp (-u/2) * (F (t+u)-m/4) ≤ exp (-L/2) * m :=
      (mul_le_mul_of_nonneg_left (by linarith [upper (t+u)] : F (t+u)-m/4 ≤ m)
        (exp_pos _).le).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hm.le)
    have g := mul_le_mul_of_nonneg_left (hmax hw') (exp_pos (t/2)).le
    linarith only [g,a,b,far,low,high,mul_pos hm (exp_pos (-L/2))]
  have hu' : u ∈ Ico 0 L := ⟨hu.1,gap⟩
  refine ⟨u,hu', ?_⟩
  intro h hh
  have mc : ∀ v ∈ Icc u D, K f (m/4) t D v ≤ K f (m/4) t D u :=
    fun v hv => hmax (show v ∈ Icc 0 D from ⟨hu.1.trans hv.1,hv.2⟩)
  have cr := contact int hu.1 mc hh.1.le (by linarith [hh.2])
  have fac : 0 ≤ 1-exp (-h/2) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [hh.1]))
  calc
    _ ≤ m/4 * exp (-(t+u)/2) * (1-exp (-h/2)) := by
      apply mul_le_mul_of_nonneg_right _ fac
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    _ ≤ _ := cr
    _ = ∫ w in 0..h, S u (r-w) - Q := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hh.1.le]
      exact fun w hw => (translate u hu' w ⟨hw.1, hw.2.trans hh.2⟩).symm
    _ = _ := by
      simpa using intervalIntegral.integral_comp_sub_left (fun y => S u y - Q) (a:=0) (b:=h) r

/-- Convert a contact into a full pointwise neighbourhood using a
modulus uniform on the same radius. The left end of the integral and
both ends of the resulting neighbourhood are included. -/
theorem persist {S : ℝ → ℝ} {Q c r H : ℝ}
    (hc : 0 < c) (hh : 0 < H) (hl : H ≤ 1)
    (int : IntervalIntegrable (fun v => S v - Q) volume (r-H) r)
    (tail : c * (1-exp (-H/2)) ≤ ∫ v in r-H..r, S v - Q)
    (osc : ∀ v, |v-r| ≤ H → |S v - S r| ≤ c/16) :
    ∀ v, |v-r| ≤ H → c/8 ≤ S v - Q := by
  have gain : H/4 ≤ 1-exp (-H/2) := by
    have e := Real.add_one_le_exp (H/2)
    have lp : 0 ≤ 1-H/4 := by linarith
    have mul := mul_le_mul_of_nonneg_left e lp
    rw [neg_div,exp_neg]
    have h : 1 / exp (H/2) ≤ 1-H/4 := by
      rw [div_le_iff₀ (exp_pos _)]
      nlinarith
    rw [one_div] at h
    linarith
  have up : (∫ v in r-H..r, S v - Q) ≤ ∫ _ in r-H..r, S r-Q+c/16 := by
    apply intervalIntegral.integral_mono_on (by linarith) int intervalIntegrable_const
    intro w hw
    linarith [(abs_le.mp (osc w (abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩))).2]
  rw [intervalIntegral.integral_const,smul_eq_mul] at up
  have hr : c/4 ≤ S r-Q+c/16 := by
    apply le_of_mul_le_mul_left _ hh
    linarith [mul_le_mul_of_nonneg_left gain hc.le]
  intro v hv
  linarith [(abs_le.mp (osc v hv)).1]

#print axioms persist
#print axioms contact
#print axioms all_tails

/-- Exact geometric constant for all finite tails of the sliding
unit-square hypothesis. There is no rounding of Y. -/
theorem sliding {f : ℝ → ℝ} {D Y : ℝ}
    (unit : ∀ z : ℝ, Y ≤ z → IntervalIntegrable (fun x => f x ^ 2) volume z (z+1) ∧
      (∫ x in z..z+1, f x ^ 2) ≤ D^2*exp (-z)) (n : ℕ) :
    IntervalIntegrable (fun x => f x ^ 2) volume Y (Y+n) ∧
    (1-exp (-1)) * (∫ x in Y..Y+n, f x ^ 2) ≤ D^2*exp (-Y)*(1-exp (-(n:ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := unit (Y+n) (by simp)
    rw [Nat.cast_succ,← add_assoc]
    refine ⟨ih.1.trans hi.1,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hi.1]
    have b := mul_le_mul_of_nonneg_left hi.2
      (show 0 ≤ 1-exp (-1) from sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)))
    rw [neg_add,exp_add] at b
    rw [neg_add,exp_add]
    linarith [ih.2]

/-- A common form of the two weighted Cauchy arguments. The large-Q
case uses w=exp(min(x,Q−1)/2) after normalizing f. -/
theorem weighted_core {s : Set ℝ} {w f : ℝ → ℝ} {C : ℝ}
    (hf : IntegrableOn f s) (hw : ∀ x ∈ s, 0 < w x)
    (meas : MeasurableSet s)
    (h1 : IntegrableOn (fun x => w x*f x^2) s)
    (h2 : IntegrableOn (fun x => 1/w x) s)
    (b1 : (∫ x in s, w x*f x^2) ≤ C)
    (b2 : (∫ x in s, 1/w x) ≤ C) :
    (∫ x in s, f x) ≤ C := by
  have h : (∫ x in s, f x + f x) ≤ ∫ x in s, w x*f x^2 + 1/w x := by
    apply setIntegral_mono_on (hf.add hf) (h1.add h2) meas
    intro x hx
    have p := hw x hx
    change f x + f x ≤ w x*f x^2 + 1/w x
    field_simp
    nlinarith [sq_nonneg (w x * f x - 1)]
  rw [integral_add hf hf, integral_add h1 h2] at h
  linarith

/-- Error monotonicity from the worst width and the worst right end. -/
theorem worst_test {B U b a h r R : ℝ} (hb : 0 ≤ B) (hu : 0 ≤ U)
    (hp : 0 < a) (ha : a ≤ h) (hh : h ≤ 1) (hr : r ≤ R)
    (test : B*width a*U ≤ 2*√a*b^50) :
    B*width h*exp ((r-R)/2)*U ≤ 2*√h*b^50 := by
  have lh := width_pos (hp.trans_le ha) hh
  have hpos := hp.trans_le ha
  have wh : width h ≤ width a := log_le_log (by positivity : 0 < 2/h)
    (div_le_div_of_nonneg_left (by norm_num) hp ha)
  have h1 : B * width h * exp ((r-R)/2) ≤ B * width a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left wh hb)
    exact mul_le_of_le_one_right (mul_nonneg hb lh.le) (exp_le_one_iff.mpr (by linarith))
  exact (mul_le_mul_of_nonneg_right h1 hu).trans (test.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ha) (by norm_num))
      (by positivity)))

#print axioms sliding
#print axioms weighted_core
#print axioms worst_test
theorem point_charge {s : Set ℝ} {S U : ℝ → ℝ} {A Q b M loss : ℝ}
    (hs : MeasurableSet s) (ha : A ≤ Q) (hb : 0 < b) (hm : 0 < M)
    (hu : ∀ x ∈ s, 0 < U x) (bad : ∀ x ∈ s, Q + 6*b/(M*U x) ≤ S x)
    (i : IntegrableOn (fun x => 1/(U x)^2) s)
    (j : IntegrableOn (fun x => (S x-A)^2) s)
    (energy : (∫ x in s, (S x-A)^2) ≤ loss) :
    (∫ x in s, 1/(U x)^2) ≤ loss / (6*b/M)^2 := by
  rw [le_div_iff₀ (by positivity), ← integral_mul_const]
  apply le_trans _ energy
  apply setIntegral_mono_on (i.mul_const _) j hs
  intro x hx
  have up := hu x hx
  have ge : 6*b/(M*U x) ≤ S x-A := by linarith [bad x hx]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ge 2)
  change 1/(U x)^2 * (6*b/M)^2 ≤ _
  exact le_of_eq (by field_simp)

#print axioms point_charge
/-- Numeric conversion from the two character estimates at 1 and
nonnegativity of the logarithmic derivative of the sextic xi function. -/
theorem constant_bound {K L L' : ℝ} (hk : 0 ≤ K)
    (hl : 1/2 ≤ L) (hd : L' ≤ 5/exp 1) :
    -(15/2 : ℝ) < (K - 3*(1 + (1/2)*log 23 - log (2*π) + L'/L))/2 := by
  have l : log 23 < log ((2*π)^2) := by
    apply Real.log_lt_log (by norm_num)
    nlinarith [Real.pi_gt_three]
  rw [Real.log_pow] at l
  norm_num at l
  have h : L'/L < 4 := by
    rw [div_lt_iff₀ (by linarith : 0 < L)]
    apply lt_of_le_of_lt hd
    rw [div_lt_iff₀ (exp_pos _)]
    nlinarith [Real.exp_one_gt_d9]
  linarith

#print axioms constant_bound
/-- A uniform contact-measure bound. p = exp(-t/2) cancels. -/
theorem contact_measure {s : Set ℝ} {f : ℝ → ℝ} {c C p : ℝ}
    (hs : MeasurableSet s) (fin : volume s ≠ ⊤)
    (hc : 0 < c) (hC : 0 < C) (hp : 0 < p)
    (i : IntegrableOn (fun x => |f x|) s)
    (j : IntegrableOn (fun x => f x ^ 2) s)
    (mass : c*p ≤ ∫ x in s, |f x|)
    (energy : (∫ x in s, f x ^ 2) ≤ C*p^2) :
    c^2/C ≤ volume.real s := by
  have k : IntegrableOn (fun _ : ℝ => C^2*p^2) s := integrableOn_const fin
  have e : (∫ x in s, (2*c*C*p)*|f x|) ≤
      ∫ x in s, c^2*f x^2 + C^2*p^2 := by
    apply setIntegral_mono_on (i.const_mul _) ((j.const_mul _).add k) hs
    intro x _
    change (2*c*C*p)*|f x| ≤ c^2*f x^2 + C^2*p^2
    have b := sq_nonneg (c*|f x|-C*p)
    rw [sub_sq,mul_pow,sq_abs] at b
    linarith
  rw [integral_const_mul,integral_add (j.const_mul _) k, integral_const_mul,
    setIntegral_const, smul_eq_mul] at e
  rw [div_le_iff₀ hC]
  apply le_of_mul_le_mul_left _ (show 0 < C*p^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left mass (show 0 ≤ 2*c*C*p by positivity),
    mul_le_mul_of_nonneg_left energy (sq_nonneg c)]

#print axioms contact_measure

theorem worst_square {B U Q b a h r R : ℝ} (hq : 0 ≤ Q)
    (hp : 0 < a) (ha : a ≤ h) (hh : h ≤ 1) (hr : r ≤ R)
    (test : 2*B^2*Q*(width a)^2*U^2 ≤ 36*a*b^100) :
    2*B^2*Q*(width h)^2*exp (r-R)*U^2 ≤ 36*h*b^100 := by
  have lh := width_pos (hp.trans_le ha) hh
  have hpos := hp.trans_le ha
  have wh : width h ≤ width a := log_le_log (by positivity : 0 < 2/h)
    (div_le_div_of_nonneg_left (by norm_num) hp ha)
  have h1 : 2*B^2*Q*(width h)^2*exp (r-R) ≤ 2*B^2*Q*(width a)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lh.le wh 2) (by positivity))
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))
  exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (test.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
      (by positivity)))

theorem short {h S A C : ℝ} (hp : 0 < h) (hh : h ≤ 1) (hc : 0 ≤ C)
    (bound : h/(width h)^2 * |S-A|^2 ≤ C^2) :
    |S-A| ≤ C * width h / √h := by
  have lh := width_pos hp hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hp.le,mul_pow]
  field_simp at bound
  linarith

#print axioms worst_square
#print axioms short

end PrimeOrb.Windows





