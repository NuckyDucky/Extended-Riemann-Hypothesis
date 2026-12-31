import RawHankel31
import SuperZeta.MellinCylinderRotation

/-! All the positive quartet roots from one integer grid of Mellin data. -/
noncomputable section
namespace SuperZeta.UnitGrid31
open Filter MellinRootPeeling MellinFilter31 RawHankel31 QuartetShiftContinuation
open scoped Topology

def radius (n : ℕ) := Real.pi * ((n:ℝ)+1)
def center (n : ℕ) : ℂ := 2*Complex.I*(Real.log (radius n) : ℂ)
def decode (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((Complex.log (z * Complex.exp (center n)) - center n) / (-2*Complex.I))

lemma phase_margin (n : ℕ) :
    -2 ≤ (shiftRate n + center n).im ∧ (shiftRate n + center n).im ≤ 2 := by
  have hs := MellinCylinderRotation.recovered_radius_strip n
  rw [recover_from_mellin_alone] at hs
  have hπ : Real.pi ≤ radius n := by
    unfold radius
    exact le_mul_of_one_le_right Real.pi_pos.le (by simp)
  have hr : 0 < radius n := Real.pi_pos.trans_le hπ
  have hu : 0 < ‖upper n‖ := (upper_re_pos n).trans_le (Complex.re_le_norm _)
  change radius n - Real.pi/2 ≤ ‖upper n‖ ∧ ‖upper n‖ ≤ radius n + 1 at hs
  have lo := Real.log_le_sub_one_of_pos (div_pos hr hu)
  have hi := Real.log_le_sub_one_of_pos (div_pos hu hr)
  rw [Real.log_div hr.ne' hu.ne'] at lo
  rw [Real.log_div hu.ne' hr.ne'] at hi
  have a : radius n / ‖upper n‖ ≤ 2 := (div_le_iff₀ hu).mpr (by linarith [hs.1])
  have b : ‖upper n‖ / radius n ≤ 2 := (div_le_iff₀ hr).mpr (by linarith [hs.2,Real.pi_gt_three])
  simp only [shiftRate,center,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.log_re]
  constructor <;> linarith

lemma centered (n : ℕ) :
    node 1 n * Complex.exp (center n) = Complex.exp (shiftRate n + center n) := by
  simp [node,Complex.exp_add]

theorem decoded (n : ℕ) : decode n (node 1 n) = upper n := by
  obtain ⟨lo,hi⟩ := phase_margin n
  have hn : upper n ≠ 0 := by intro e; have hu := upper_re_pos n; simp [e] at hu
  rw [decode,centered,Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]),
    add_sub_cancel_right,shiftRate,mul_div_cancel_left₀ _ (show -2*Complex.I ≠ 0 by simp),Complex.exp_log hn]

theorem stable (n : ℕ) : ContinuousAt (decode n) (node 1 n) := by
  obtain ⟨lo,hi⟩ := phase_margin n
  have hs : node 1 n * Complex.exp (center n) ∈ Complex.slitPlane := by
    rw [centered]
    exact Complex.expOpenPartialHomeomorph.map_source
      (show shiftRate n + center n ∈ Complex.expOpenPartialHomeomorph.source from
        ⟨by change -Real.pi < (shiftRate n + center n).im; linarith [Real.pi_gt_three],
          by change (shiftRate n + center n).im < Real.pi; linarith [Real.pi_gt_three]⟩)
  exact (((continuousAt_id.mul continuousAt_const).clog hs).sub continuousAt_const).div_const
    (-2*Complex.I) |>.cexp

def block (f : ℕ → ℂ) (r N : ℕ) :=
  (Matrix.of fun (i j : Fin r) => f (N + j.val + i.val)).det

def ratio (f : ℕ → ℂ) (n N : ℕ) :=
  (block f (n+1) (N+1) / block f (n+1) N) / (block f n (N+1) / block f n N)

def data (N : ℕ) := sample N

theorem block_eq (r N : ℕ) : block data r N = H r 1 N := by
  simp [block,data,H,raw]

theorem ratio_eq (n N : ℕ) : ratio data n N = response n 1 N 1 := by
  simp only [ratio,block_eq,response,Nat.cast_add,Nat.cast_one]

theorem eventually_valid (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, block data (n+1) N ≠ 0 ∧ block data n N ≠ 0 ∧
      block data n (N+1) ≠ 0 ∧ block data (n+1) (N+1) ≠ 0 := by
  have f : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := f.eventually (eventually_ne n (show (0:ℝ) < 1 by norm_num))
  have b := f.eventually (eventually_ne (n+1) (show (0:ℝ) < 1 by norm_num))
  have s : Tendsto (fun N : ℕ => N+1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with N hN
    omega
  filter_upwards [a,b,s.eventually a,s.eventually b] with N ha hb hc hd
  simp only [block_eq]
  exact ⟨hb,ha,hc,hd⟩

theorem window (f g : ℕ → ℂ) (n N : ℕ)
    (he : ∀ k, N ≤ k → k ≤ N+2*n+1 → f k = g k) :
    ratio f n N = ratio g n N := by
  have B (r m : ℕ) (hr : r ≤ n+1) (hl : N ≤ m) (hu : m ≤ N+1) :
      block f r m = block g r m := by
    unfold block
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply]
    exact he _ (by omega) (by omega)
  rw [ratio,ratio,B (n+1) (N+1) (by omega) (by omega) (by omega),
    B (n+1) N (by omega) (by omega) (by omega),
    B n (N+1) (by omega) (by omega) (by omega),B n N (by omega) (by omega) (by omega)]

/-- At each fixed n, the decoder needs only the range N through N+2*n+1.
The entire infinite data stream is shared by all ranks. -/
theorem integer_grid (n : ℕ) :
    Tendsto (fun N : ℕ => decode n (ratio data n N)) atTop (𝓝 (upper n)) := by
  have f : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have g : Tendsto (fun N : ℕ => ratio data n N) atTop (𝓝 (node 1 n)) := by
    simp only [ratio_eq]
    exact (raw_limit n (show (0:ℝ) < 1 by norm_num) 1).comp f
  rw [← decoded n]
  exact (stable n).tendsto.comp g

#print axioms phase_margin
#print axioms decoded
#print axioms stable
#print axioms eventually_valid
#print axioms window
#print axioms integer_grid
end SuperZeta.UnitGrid31
