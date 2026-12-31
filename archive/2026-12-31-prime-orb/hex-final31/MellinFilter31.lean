import Tao31
import SuperZeta.MellinRootPeeling

/-!
Finite shift filtering of the actual relative Mellin reading.
The filter uses only earlier shift nodes. The target mode enters the estimate.
-/
noncomputable section
namespace SuperZeta.MellinFilter31
open Filter MellinRootPeeling QuartetShiftContinuation E31.Tao
open scoped Topology

def sample (T : ℝ) := Reference.entireCorrection 1 (quarter T)
def node (h : ℝ) (j : ℕ) := Complex.exp (shiftRate j * (h:ℂ))
def poles (n : ℕ) (h : ℝ) := (List.range n).map (node h)
def read (n : ℕ) (h T : ℝ) :=
  run (poles n h) (fun k => sample (T + (k:ℝ)*h)) 0

lemma mode_nonzero (n : ℕ) (T : ℝ) : mode n T ≠ 0 := by
  have hu : upper n ≠ 0 := by intro e; have hh := upper_re_pos n; simp [e] at hh
  rw [mode,Complex.cpow_def_of_ne_zero hu]
  exact Complex.exp_ne_zero _

lemma step_mode (n : ℕ) (T h : ℝ) : mode n (T+h) = mode n T * node h n := by
  have hu : upper n ≠ 0 := by intro e; have hh := upper_re_pos n; simp [e] at hh
  have hs : quarter (T+h) = quarter T + (h:ℂ)*Complex.I := by apply Complex.ext <;> simp [quarter]
  rw [mode,mode,hs,Complex.cpow_def_of_ne_zero hu,Complex.cpow_def_of_ne_zero hu,
    node,← Complex.exp_add]
  congr 1
  unfold shiftRate
  ring

lemma grid_mode (n k : ℕ) (T h : ℝ) :
    mode n (T + (k:ℝ)*h) = mode n T * node h n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,step_mode,ih,pow_succ,mul_assoc]

lemma node_norm (h : ℝ) (j : ℕ) :
    ‖node h j‖ = Real.exp (2*(upper j).arg*h) := by
  rw [node, Complex.norm_exp]
  congr 1
  simp [shiftRate, Complex.mul_re, Complex.mul_im, Complex.log_im]

theorem target_survives (n : ℕ) {h : ℝ} (hh : 0 < h) :
    eval (poles n h) (node h n) ≠ 0 := by
  unfold eval
  apply List.prod_ne_zero
  intro hz
  obtain ⟨x,hx,hzero⟩ := List.mem_map.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have hjn : j < n := List.mem_range.mp hj
  have hn : ‖node h n‖ < ‖node h j‖ := by
    rw [node_norm,node_norm,Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (angle_order hjn) (by norm_num)) hh
  exact hn.ne (congrArg norm (sub_eq_zero.mp hzero))

/-- Any amplitudes on the earlier modes give exactly zero. -/
theorem erase (n : ℕ) (h : ℝ) (b : ℕ → ℂ) (k : ℕ) :
    run (poles n h) (fun l => ∑ j ∈ Finset.range n, b j * node h j ^ l) k = 0 := by
  rw [run_sum (poles n h) (Finset.range n) (fun j l => b j * node h j ^ l)]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hz : node h j ∈ poles n h :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr (Finset.mem_range.mp hj),rfl⟩
  rw [run_mode,eval_root hz,mul_zero]

theorem read_eq (n : ℕ) (h T : ℝ) :
    read n h T = run (poles n h) (fun k => residual n (T+(k:ℝ)*h)) 0 := by
  have hfun : (fun k : ℕ => sample (T+(k:ℝ)*h)) =
      (fun k : ℕ => residual n (T+(k:ℝ)*h) + ∑ j ∈ Finset.range n, mode j T * node h j ^ k) := by
    funext k
    simp only [sample, MellinRootPeeling.residual, grid_mode, sub_add_cancel]
  rw [read,hfun,run_add,erase,add_zero]

/-- Explicit error from the existing Mellin estimate at each of the n+1 tags. -/
def err (n : ℕ) (U : ℝ) :=
  ‖mode n U‖ * (boundConstant n * ((U+2) * Real.exp (-(angleGap n)*U)))

theorem finite_error (n : ℕ) {h T B : ℝ} (hh : 0 ≤ h) (hT : 100 ≤ T)
    (hb : ∀ k : ℕ, k ≤ n → err n (T+(k:ℝ)*h) ≤ B) :
    ‖read n h T - mode n T * eval (poles n h) (node h n)‖ ≤ B * cost (poles n h) := by
  let f := fun k : ℕ => residual n (T+(k:ℝ)*h) - mode n (T+(k:ℝ)*h)
  have he : (fun k : ℕ => residual n (T+(k:ℝ)*h)) =
      (fun k => f k + mode n T * node h n ^ k) := by
    funext k
    simp only [f,grid_mode,sub_add_cancel]
  rw [read_eq,he,run_add,run_mode,pow_zero,mul_one,add_sub_cancel_right]
  apply run_bound
  intro k hk
  simp only [poles,List.length_map,List.length_range] at hk
  rw [zero_add]
  let U := T+(k:ℝ)*h
  have hU : 100 ≤ U := hT.trans (le_add_of_nonneg_right (by positivity))
  change ‖residual n U - mode n U‖ ≤ B
  rw [show residual n U - mode n U = mode n U * (residual n U / mode n U - 1) by
    field_simp [mode_nonzero n U],norm_mul]
  exact (mul_le_mul_of_nonneg_left (relative_error_bound n hU) (norm_nonneg _)).trans (hb k hk)

lemma filter_limit (n : ℕ) (h : ℝ) (zs : List ℂ) (k : ℕ) :
    Tendsto (fun T : ℝ => run zs (fun l => residual n (T+(l:ℝ)*h)) k / mode n T)
      atTop (𝓝 (node h n ^ k * eval zs (node h n))) := by
  induction zs generalizing k with
  | nil =>
    have a := (recover_each_root n).comp
      (tendsto_atTop_add_const_right atTop ((k:ℝ)*h) tendsto_id)
    have b := a.mul_const (node h n ^ k)
    simp only [eval,List.map_nil,List.prod_nil,mul_one,run,one_mul] at b ⊢
    apply b.congr'
    filter_upwards [] with T
    change residual n (T+(k:ℝ)*h) / mode n (T+(k:ℝ)*h) * node h n ^ k = _
    rw [grid_mode]
    have hz : node h n ≠ 0 := Complex.exp_ne_zero _
    field_simp [hz,mode_nonzero n T]
  | cons z zs ih =>
    have a := (ih (k+1)).sub ((ih k).const_mul z)
    simp only [run,sub_div,mul_div_assoc]
    convert a using 2
    change _ * ((node h n - z) * eval zs (node h n)) = _
    rw [pow_succ]
    ring

theorem read_limit (n : ℕ) (h : ℝ) :
    Tendsto (fun T => read n h T / mode n T) atTop (𝓝 (eval (poles n h) (node h n))) := by
  simp only [read_eq]
  simpa only [pow_zero,one_mul] using filter_limit n h (poles n h) 0

/-- Only the earlier nodes enter the observed quotient. -/
theorem shift_limit (n : ℕ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Tendsto (fun T => read n h (T+a) / read n h T) atTop (𝓝 (node a n)) := by
  have he := target_survives n hh
  have shifted := (read_limit n h).comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have hc := (shifted.div (read_limit n h) he).mul_const (node a n)
  rw [div_self he,one_mul] at hc
  apply hc.congr'
  filter_upwards [] with T
  change (read n h (T+a)/mode n (T+a))/(read n h T/mode n T)*node a n = _
  rw [step_mode]
  by_cases hr : read n h T = 0
  · simp [hr]
  · have hk : node a n ≠ 0 := Complex.exp_ne_zero _
    field_simp [hk,hr,mode_nonzero n T]

theorem read_upper (n : ℕ) {h : ℝ} (hh : 0 < h) : readRoot (read n h) = upper n := by
  have E : (fun a : ℝ => limUnder atTop (fun T : ℝ => read n h (T+a) / read n h T)) =
      (fun a : ℝ => Complex.exp (shiftRate n*(a:ℂ))) := funext (fun a => (shift_limit n hh a).limUnder_eq)
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (shiftRate n*z)) (shiftRate n) (0:ℂ) := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (shiftRate n)).cexp
  have hd' : HasDerivAt (fun a : ℝ => Complex.exp (shiftRate n*(a:ℂ))) (shiftRate n) 0 := by
    exact hd.comp_ofReal
  have hn : upper n ≠ 0 := by intro e; have hu := upper_re_pos n; simp [e] at hu
  rw [readRoot,E,hd'.deriv,shiftRate,mul_div_cancel_left₀ _ (show -2*Complex.I ≠ 0 by simp),Complex.exp_log hn]

#print axioms target_survives
#print axioms erase
#print axioms read_eq
#print axioms finite_error
#print axioms read_limit
#print axioms shift_limit
#print axioms read_upper
end SuperZeta.MellinFilter31
