import MellinFilter31
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
Extracting an individual Mellin shift node from unmodified grid values.
The earlier modes occur only in the proof. All ranks are fixed before T tends to infinity.
-/
noncomputable section
namespace SuperZeta.RawHankel31
open Filter MellinRootPeeling QuartetShiftContinuation MellinFilter31 E31.Tao
open scoped Topology

def raw (r : ℕ) (h T : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => sample (T + (j.val:ℝ)*h + (i.val:ℝ)*h)

def H (r : ℕ) (h T : ℝ) := (raw r h T).det

/-- Raw data only. At a=h the union uses 2n+2 consecutive tags. -/
def response (n : ℕ) (h T a : ℝ) :=
  (H (n+1) h (T+a) / H (n+1) h T) / (H n h (T+a) / H n h T)

def spike (j k : ℕ) : ℂ := if k = j then 1 else 0

lemma spike_late (zs : List ℂ) (k j : ℕ) (hj : k + zs.length < j) :
    run zs (spike j) k = 0 := by
  induction zs generalizing k with
  | nil =>
    simp only [List.length_nil] at hj
    simp [run,spike,show k ≠ j by omega]
  | cons z zs ih =>
    simp only [List.length_cons] at hj
    rw [run,ih _ (by omega),ih _ (by omega),mul_zero,sub_zero]

lemma spike_last (zs : List ℂ) (k j : ℕ) (hj : k + zs.length = j) :
    run zs (spike j) k = 1 := by
  induction zs generalizing k with
  | nil => simp_all [run,spike]
  | cons z zs ih =>
    simp only [List.length_cons] at hj
    rw [run,ih _ (by omega),spike_late zs k j (by omega),mul_zero,sub_zero]

lemma row_action {r : ℕ} (zs : List ℂ) (f : ℕ → ℂ) (k : ℕ) (hk : k + zs.length < r) :
    ∑ j : Fin r, run zs (spike j.val) k * f j.val = run zs f k := by
  induction zs generalizing k with
  | nil =>
    simp only [List.length_nil,add_zero] at hk
    let i : Fin r := ⟨k,hk⟩
    rw [Finset.sum_eq_single i]
    · simp [run,spike,i]
    · intro j _ hj
      have he : k ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [run,spike,he]
    · simp
  | cons z zs ih =>
    simp only [List.length_cons] at hk
    simp only [run,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [ih _ (by omega),ih _ (by omega)]

def changeRows (r : ℕ) (h : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => run (poles i.val h) (spike j.val) 0

lemma change_det (r : ℕ) (h : ℝ) : (changeRows r h).det = 1 := by
  have ht : (changeRows r h).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    apply spike_late
    simpa [poles] using hij
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i _
  apply spike_last
  simp [poles]

lemma entry {r : ℕ} (h T : ℝ) (i j : Fin r) :
    (changeRows r h * raw r h T) i j = read i.val h (T+(j.val:ℝ)*h) := by
  rw [Matrix.mul_apply]
  exact row_action (r := r) (poles i.val h)
    (fun k : ℕ => sample (T + (j.val:ℝ)*h + (k:ℝ)*h)) 0 (by simp [poles])

def normal (r : ℕ) (h T : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => (mode i.val T)⁻¹ * (changeRows r h * raw r h T) i j

def gain (h : ℝ) (i : ℕ) := eval (poles i h) (node h i)
def leading (r : ℕ) (h : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => gain h i.val * Matrix.vandermonde (fun l : Fin r => node h l.val) i j

lemma node_inj {h : ℝ} (hh : 0 < h) : Function.Injective (node h) := by
  have ht : StrictAnti (fun i => ‖node h i‖) := by
    intro i j hij
    change ‖node h j‖ < ‖node h i‖
    rw [node_norm,node_norm,Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (angle_order hij) (by norm_num)) hh
  exact fun _ _ e => ht.injective (congrArg norm e)

lemma leading_ne (r : ℕ) {h : ℝ} (hh : 0 < h) : (leading r h).det ≠ 0 := by
  unfold leading
  rw [Matrix.det_mul_column (fun i : Fin r => gain h i.val)]
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => target_survives i.val hh
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ e => Fin.ext (node_inj hh e)

lemma normal_limit (r : ℕ) (h : ℝ) :
    Tendsto (normal r h) atTop (𝓝 (leading r h)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have a := (read_limit i.val h).comp
    (tendsto_atTop_add_const_right atTop ((j.val:ℝ)*h) tendsto_id)
  have b := a.mul_const (node h i.val ^ j.val)
  simp only [leading,Matrix.of_apply,Matrix.vandermonde_apply,gain,normal,entry]
  apply b.congr'
  filter_upwards [] with T
  change read i.val h (T+(j.val:ℝ)*h) / mode i.val (T+(j.val:ℝ)*h) * node h i.val ^ j.val = _
  rw [grid_mode]
  have hz : node h i.val ≠ 0 := Complex.exp_ne_zero _
  field_simp [hz,mode_nonzero i.val T]

def scale (r : ℕ) (T : ℝ) := ∏ i : Fin r, mode i.val T
def shifts (r : ℕ) (a : ℝ) := ∏ i : Fin r, node a i.val

lemma scale_ne (r : ℕ) (T : ℝ) : scale r T ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => mode_nonzero i.val T

lemma shifts_ne (r : ℕ) (a : ℝ) : shifts r a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _

lemma scale_shift (r : ℕ) (T a : ℝ) :
    scale r (T+a) = scale r T * shifts r a := by
  simp only [scale,shifts,step_mode,Finset.prod_mul_distrib]

lemma normal_det (r : ℕ) (h T : ℝ) : (normal r h T).det = H r h T / scale r T := by
  unfold normal
  rw [Matrix.det_mul_column (fun i : Fin r => (mode i.val T)⁻¹),Matrix.det_mul,
    change_det,one_mul,Finset.prod_inv_distrib,mul_comm,← div_eq_mul_inv]
  rfl

theorem hankel_limit (r : ℕ) (h : ℝ) :
    Tendsto (fun T => H r h T / scale r T) atTop (𝓝 (leading r h).det) := by
  have hc : Continuous (fun A : Matrix (Fin r) (Fin r) ℂ => A.det) := continuous_id.matrix_det
  simpa only [Function.comp_def,normal_det] using hc.continuousAt.tendsto.comp (normal_limit r h)

theorem eventually_ne (r : ℕ) {h : ℝ} (hh : 0 < h) : ∀ᶠ T in atTop, H r h T ≠ 0 := by
  filter_upwards [(hankel_limit r h).eventually_ne (leading_ne r hh)] with T ht
  exact fun e => ht (by simp [e])

theorem quotient_limit (r : ℕ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Tendsto (fun T => H r h (T+a) / H r h T) atTop (𝓝 (shifts r a)) := by
  have shifted := (hankel_limit r h).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have hc := (shifted.div (hankel_limit r h) (leading_ne r hh)).mul_const (shifts r a)
  rw [div_self (leading_ne r hh),one_mul] at hc
  apply hc.congr'
  filter_upwards [eventually_ne r hh] with T ht
  change (H r h (T+a)/scale r (T+a))/(H r h T/scale r T)*shifts r a = _
  rw [scale_shift]
  field_simp [ht,shifts_ne r a,scale_ne r T]

theorem raw_limit (n : ℕ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Tendsto (fun T => response n h T a) atTop (𝓝 (node a n)) := by
  have hq := (quotient_limit (n+1) hh a).div (quotient_limit n hh a) (shifts_ne n a)
  have e : shifts (n+1) a = shifts n a * node a n := by
    unfold shifts
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [e,mul_div_cancel_left₀ _ (shifts_ne n a)] at hq
  exact hq

/-- The whole response curve reads the root without an input list of roots. -/
theorem raw_upper (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Complex.exp (deriv (fun a : ℝ => limUnder atTop (fun T => response n h T a)) 0 /
      (-2*Complex.I)) = upper n := by
  have E : (fun a : ℝ => limUnder atTop (fun T => response n h T a)) =
      (fun a : ℝ => Complex.exp (shiftRate n*(a:ℂ))) :=
    funext (fun a => (raw_limit n hh a).limUnder_eq)
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (shiftRate n*z)) (shiftRate n) (0:ℂ) := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (shiftRate n)).cexp
  have hd' : HasDerivAt (fun a : ℝ => Complex.exp (shiftRate n*(a:ℂ))) (shiftRate n) 0 := by
    exact hd.comp_ofReal
  have hn : upper n ≠ 0 := by intro e; have hu := upper_re_pos n; simp [e] at hu
  rw [E,hd'.deriv,shiftRate,mul_div_cancel_left₀ _ (show -2*Complex.I ≠ 0 by simp),Complex.exp_log hn]

#print axioms change_det
#print axioms leading_ne
#print axioms hankel_limit
#print axioms eventually_ne
#print axioms quotient_limit
#print axioms raw_limit
#print axioms raw_upper
end SuperZeta.RawHankel31
