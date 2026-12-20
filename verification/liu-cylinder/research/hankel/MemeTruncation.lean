import MemeCorrection

/-!
A nonrecursive closed polynomial for the angular correction. Integrating
its error derivative twice gives a signed tail bound at every order.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta SuperZeta.Meme Set Filter Topology Real Finset

private theorem compare {f g df dg : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (h0 : f 0 ≤ g 0) (h : ∀ x ∈ Icc 0 t, df x ≤ dg x) :
    f t ≤ g t := by
  have hm : MonotoneOn (g-f) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => ((hg x).sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hg x).sub (hf x)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [((hg x).sub (hf x)).deriv]
    exact sub_nonneg.mpr (h x (interior_subset hx))
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans
    (hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht))

theorem rate_bounds (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    0 ≤ rate (m+1) t ∧ rate (m+1) t ≤ Barnes.B (m+1)*t^(2*(m+1)) := by
  have h0 : rate (m+1) 0 = 0 := by
    simp [rate,weight,sum_range_succ',B_zero]
  constructor
  · apply compare ht (fun x => hasDerivAt_const x (0:ℝ)) (rate_deriv m) h0.ge
    intro x hx
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans ht')
    have := B_pos m
    positivity
  · have hg (x : ℝ) := ((hasDerivAt_id' x).pow (2*(m+1))).const_mul (Barnes.B (m+1))
    apply compare ht (rate_deriv m) hg
    · simpa only [h0,Pi.pow_apply] using (show 0 ≤ Barnes.B (m+1)*(0:ℝ)^(2*(m+1)) by
        have := B_pos (m+1); positivity)
    intro x hx
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans ht')
    have hr := pow_le_pow_left₀ hs (sin_le hx.1) (2*m+1)
    calc
      _ ≤ ((2:ℝ)*m+1)*Barnes.B m * x^(2*m+1) :=
        mul_le_mul_of_nonneg_left hr (by have := B_pos m; positivity)
      _ = _ := by
        simp only [show 2*(m+1)-1 = 2*m+1 by omega]
        push_cast
        rw [← B_step]
        ring

def nextTerm (m : ℕ) (s : ℝ) := Barnes.B m*s^(2*m+1)/(2*m+1:ℝ)

theorem next_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (nextTerm m) (Barnes.B m*x^(2*m)) x := by
  have h := (((hasDerivAt_id' x).pow (2*m+1)).const_mul (Barnes.B m)).div_const (2*m+1:ℝ)
  convert h using 1
  · funext t
    simp only [nextTerm,Pi.pow_apply]
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp [show (0:ℝ)<2*m+1 by positivity]

theorem tail_bounds (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    0 ≤ loss m t ∧ loss m t ≤ nextTerm m t := by
  cases m with
  | zero => simpa [loss,correction,nextTerm,B_zero] using ht
  | succ m =>
    have h0 : loss (m+1) 0 = 0 := by simp [loss,correction]
    constructor
    · exact compare ht (fun x => hasDerivAt_const x (0:ℝ)) (loss_deriv (m+1)) h0.ge
        (fun _ hx => (rate_bounds m hx.1 (hx.2.trans ht')).1)
    · apply compare ht (loss_deriv (m+1)) (next_deriv (m+1))
      · simp [h0,nextTerm]
      exact fun _ hx => (rate_bounds m hx.1 (hx.2.trans ht')).2

def direct (m : ℕ) := piHat + correction m (sin piHat)
def directInput (m : ℕ) := rightInput (direct m)

theorem direct_zero : direct 0 = piHat := by simp [direct,correction]

theorem direct_increases : StrictMono direct := by
  apply strictMono_nat_of_lt_succ
  intro m
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < piHat by linarith only [piHat_bounds.1])
    (show piHat < π by linarith only [anchor.1])
  have := B_pos m
  rw [direct,direct,correction_succ,← add_assoc]
  exact lt_add_of_pos_right _ (by positivity)

theorem direct_tail (m : ℕ) : 0 < π-direct m ∧ π-direct m ≤ nextTerm m residual := by
  have h (n : ℕ) : 0 ≤ π - direct n ∧ π - direct n ≤ nextTerm n residual := by
    have he : π - direct n = loss n residual := by
      rw [loss,residual,sin_pi_sub,direct]
      ring
    rw [he]
    exact tail_bounds n tiny.1.le (by unfold residual; linarith only [piHat_bounds.1])
  exact ⟨by linarith only [direct_increases (Nat.lt_succ_self m),(h (m+1)).1],(h m).2⟩

theorem direct_band (m : ℕ) : direct m ∈ band :=
  ⟨by rw [← direct_zero]; exact direct_increases.monotone (Nat.zero_le m),
    (sub_pos.mp (direct_tail m).1).le⟩

theorem direct_formula (m : ℕ) : upper (directInput m) = direct m :=
  (on_arc (direct_band m)).2

theorem direct_start : directInput 0 = exp 1 := by
  have h := (right_branch pi_right).1.le
  exact upper_decreasing.injOn (h.trans (on_arc (direct_band 0)).1.1)
    (h.trans (show rightInput π ≤ exp 1 by linarith only [right_pi.2.1]))
    ((direct_formula 0).trans (direct_zero.trans upper_e.symm))

theorem direct_decreases : StrictAnti directInput := fun _ _ h =>
  right_decreasing (direct_band _) (direct_band _) (direct_increases h)

theorem direct_bound (m : ℕ) :
    π - direct m ≤ residual^(2*m+1) := by
  apply (direct_tail m).2.trans
  rw [nextTerm,div_le_iff₀ (by positivity)]
  have := tiny.1
  linarith only [mul_le_mul_of_nonneg_right (B_le m)
    (show 0 ≤ residual^(2*m+1) by positivity),
    show 0 ≤ m * residual^(2*m+1) by positivity]

theorem direct_limit : Tendsto direct atTop (𝓝 π) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one tiny.1.le
    (show residual < 1 by linarith only [tiny.2])
  have hz := h.comp (tendsto_atTop_mono
    (show (id : ℕ → ℕ) ≤ fun m => 2*m+1 from fun m => by change m ≤ 2*m+1; omega) tendsto_id)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
    (fun m => sub_le_comm.mp (direct_bound m)) (fun m => (direct_band m).2)
  simpa [Function.comp_def] using hz.const_sub π

theorem direct_first : 0 < π - (piHat + sin piHat) ∧
    π - (piHat + sin piHat) < 1.1 / 10^58 := by
  have h := direct_tail 1
  have he : direct 1 = piHat + sin piHat := by simp [direct,correction,B_zero]
  rw [he] at h
  refine ⟨h.1,h.2.trans_lt ?_⟩
  have hb : Barnes.B 1 = 1/2 := by norm_num [Barnes.B,Nat.centralBinom,Nat.choose]
  norm_num [nextTerm,hb]
  linarith only [pow_le_pow_left₀ tiny.1.le tiny.2.le 3]

#print axioms direct_first
#print axioms direct_limit
#print axioms closed_input
end FieldTarget.CylinderThesis.MemeFrame
