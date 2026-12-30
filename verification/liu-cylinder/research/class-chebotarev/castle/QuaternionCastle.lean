import GreenQuatGuardPair

/-!
# The quaternion extension of the Dottie spire ("castle")

The spire map is `F_L(P,Q) = (exp(LQ), exp(-LP))`. Over the quaternions:

* the complex slice `ℂ_i = span(1, i)` is invariant (`exp_slice`, `mul_slice`);
* exp scales the whole imaginary part by one real number `κ q = e^{Re q}·sinc‖Im q‖`
  (`exp_im_scale`); so the part perpendicular to the slice is scaled by the same real factor;
* the first-order transverse response at a slice point `z` is `κ z`, a real number
  (`transverse_deriv`), with `|κ z| ≤ ‖exp z‖` (`kappa_le_norm_exp`);
* left multiplication by a slice element acts on the perpendicular plane `span(j, k)` as
  complex multiplication (`mul_perp`).

So along a spire cycle the transverse multiplier equals the product of the step factors `±L`
times the real numbers `κ(z_n)`, while the in-slice multiplier uses `exp(z_n)`. Its modulus is
never larger, and its phase depends only on `L` and on the number of negative `κ(z_n)`.
-/

noncomputable section
namespace ClassChebotarev.Castle
open Quaternion

/-- In the slice `span(1, i)`. -/
def Slice (q : ℍ) : Prop := q.imJ = 0 ∧ q.imK = 0
/-- Perpendicular to the slice: in `span(j, k)`. -/
def Perp (q : ℍ) : Prop := q.re = 0 ∧ q.imI = 0

/-- The real transverse factor. -/
def kappa (q : ℍ) : ℝ := Real.exp q.re * Real.sinc ‖q.im‖

/-- **exp scales the imaginary part by one real factor.** -/
theorem exp_im_scale (q : ℍ) : (NormedSpace.exp q).im = kappa q • q.im := by
  rw [im_exp, kappa, ← Real.exp_eq_exp_ℝ]
  by_cases h : q.im = 0
  · simp [h]
  · have hn : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [Real.sinc_of_ne_zero hn]

theorem exp_imJ (q : ℍ) : (NormedSpace.exp q).imJ = kappa q * q.imJ := by
  have := congrArg QuaternionAlgebra.imJ (exp_im_scale q)
  simpa using this

theorem exp_imK (q : ℍ) : (NormedSpace.exp q).imK = kappa q * q.imK := by
  have := congrArg QuaternionAlgebra.imK (exp_im_scale q)
  simpa using this

theorem exp_imI (q : ℍ) : (NormedSpace.exp q).imI = kappa q * q.imI := by
  have := congrArg QuaternionAlgebra.imI (exp_im_scale q)
  simpa using this

/-- **The slice is invariant under exp.** -/
theorem exp_slice {q : ℍ} (h : Slice q) : Slice (NormedSpace.exp q) := by
  refine ⟨?_, ?_⟩ <;> simp [exp_imJ, exp_imK, h.1, h.2]

/-- The slice is closed under multiplication. -/
theorem mul_slice {a b : ℍ} (ha : Slice a) (hb : Slice b) : Slice (a * b) := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  refine ⟨?_, ?_⟩ <;> simp [a1, a2, b1, b2]

/-- **Left multiplication by a slice element is complex multiplication on `span(j, k)`:**
writing `w = c j + d k ↦ c + d i`, `L * w ↦ (L.re + L.imI i)(c + d i)`. -/
theorem mul_perp {L w : ℍ} (hL : Slice L) (hw : Perp w) :
    Perp (L * w) ∧ (L * w).imJ = L.re * w.imJ - L.imI * w.imK ∧
      (L * w).imK = L.re * w.imK + L.imI * w.imJ := by
  obtain ⟨l1, l2⟩ := hL; obtain ⟨w0, w1⟩ := hw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [l1, l2, w0, w1] <;> ring

/-- `‖exp q‖ = e^{Re q}`. -/
theorem norm_exp_eq (q : ℍ) : ‖NormedSpace.exp q‖ = Real.exp q.re := by
  rw [norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- **The transverse factor never exceeds the in-slice factor.** -/
theorem kappa_le_norm_exp (q : ℍ) : |kappa q| ≤ ‖NormedSpace.exp q‖ := by
  rw [norm_exp_eq, kappa, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sinc_le_one _)

/-- `kappa` is continuous. -/
theorem continuous_kappa : Continuous kappa :=
  (Real.continuous_exp.comp continuous_re).mul
    (Real.continuous_sinc.comp (continuous_norm.comp continuous_im))

/-- **First-order transverse response.** For any `z` and any perpendicular direction `w`,
the `j`-coordinate of `exp(z + t w)` has derivative `kappa z * w.imJ` at `t = 0`
(and likewise for `k`). For `z` in the slice this is the whole transverse linearization. -/
theorem transverse_deriv (z w : ℍ) (hz : Slice z) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (z + t • w)).imJ) (kappa z * w.imJ) 0 := by
  have hform : (fun t : ℝ => (NormedSpace.exp (z + t • w)).imJ) =
      fun t => kappa (z + t • w) * (t * w.imJ) := by
    funext t; rw [exp_imJ]; simp [hz.1]
  rw [hform]
  have hc : ContinuousAt (fun t : ℝ => kappa (z + t • w)) 0 :=
    (continuous_kappa.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
  have hlin : HasDerivAt (fun t : ℝ => t * w.imJ) w.imJ 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const w.imJ
  rw [hasDerivAt_iff_tendsto_slope] at hlin ⊢
  have h0 : (fun t : ℝ => kappa (z + t • w) * (t * w.imJ)) 0 = 0 := by simp
  have key : ∀ t ≠ (0:ℝ), slope (fun t : ℝ => kappa (z + t • w) * (t * w.imJ)) 0 t =
      kappa (z + t • w) * w.imJ := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, mul_zero, sub_zero]
    field_simp
  have hk : Filter.Tendsto (fun t : ℝ => kappa (z + t • w) * w.imJ) (nhdsWithin 0 {0}ᶜ)
      (nhds (kappa z * w.imJ)) := by
    have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).mul_const w.imJ
    simpa using this
  refine hk.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (key t ht).symm

/-- **The transverse sign.** `kappa z < 0` exactly when `sinc ‖Im z‖ < 0`. -/
theorem kappa_neg_iff (z : ℍ) : kappa z < 0 ↔ Real.sinc ‖z.im‖ < 0 := by
  rw [kappa]
  constructor
  · intro h; by_contra h'; rw [not_lt] at h'
    exact absurd h (not_lt.mpr (mul_nonneg (Real.exp_pos _).le h'))
  · intro h; exact mul_neg_of_pos_of_neg (Real.exp_pos _) h

/-! ## The Dottie fold -/

/-- **The castle's fold multipliers.** On the centerline `L = i y`, the symmetric fixed point
`P = r e^{iθ}`, `Q = conj P` has `z₁ = LQ = y r sin θ + i θ`, `z₂ = conj z₁` once `θ = y r cos θ`.
At the Dottie fold `y = e^{-sin d}`, `r = e^{sin d}`, `θ = d = cos d`:
the in-slice multiplier of `F²` is `y² e^{2 y r sin d} = 1` (parabolic), and the transverse
multiplier `y² (e^{y r sin d} · sin d / d)²` equals `tan² d`. -/
theorem fold_multipliers (d : ℝ) (hd : Real.cos d = d) :
    let y := Real.exp (-Real.sin d)
    let r := Real.exp (Real.sin d)
    (y * r * Real.cos d = d) ∧
    y ^ 2 * Real.exp (2 * (y * r * Real.sin d)) = 1 ∧
    y ^ 2 * (Real.exp (y * r * Real.sin d) * (Real.sin d / d)) ^ 2 = Real.tan d ^ 2 := by
  intro y r
  have hyr : y * r = 1 := by
    simp only [y, r]; rw [← Real.exp_add]; simp
  have hd0 : d ≠ 0 := by
    intro h; rw [h, Real.cos_zero] at hd; norm_num at hd
  refine ⟨by rw [hyr, one_mul, hd], ?_, ?_⟩
  · rw [hyr, one_mul]
    simp only [y]
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
  · rw [hyr, one_mul, Real.tan_eq_sin_div_cos, hd]
    have hr : Real.exp (Real.sin d) = r := rfl
    rw [hr, mul_pow, ← mul_assoc, ← mul_pow, hyr, one_pow, one_mul]

/-- `tan² d < 1` at the Dottie number (since `0 < d < π/4`), so the fold is strictly attracting
across the slice. -/
theorem fold_transverse_lt_one (d : ℝ) (hd : Real.cos d = d) (h0 : 0 < d) (h1 : d < Real.pi / 4) :
    Real.tan d ^ 2 < 1 := by
  have ht0 : 0 < Real.tan d := Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith [Real.pi_pos])
  have ht1 : Real.tan d < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1
  nlinarith

/-! ## Off the slice: an exact skew product

Write `ω(q) = q.imJ + q.imK·i ∈ ℂ` for the part of `q` across the slice and `ℓ(L) = L.re + L.imI·i`. -/

/-- Perpendicular coordinate as a complex number. -/
def omega (q : ℍ) : ℂ := ⟨q.imJ, q.imK⟩
/-- A slice element as a complex number. -/
def ell (L : ℍ) : ℂ := ⟨L.re, L.imI⟩

/-- **One exact step off the slice** (not a linearization): for `L` in the slice and any `Q`,
`ω(exp(LQ)) = κ(LQ) · ℓ(L) · ω(Q)`. -/
theorem omega_step (L Q : ℍ) (hL : Slice L) :
    omega (NormedSpace.exp (L * Q)) = (kappa (L * Q) : ℂ) * (ell L * omega Q) := by
  obtain ⟨l1, l2⟩ := hL
  apply Complex.ext
  · simp only [omega, ell, exp_imJ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, sub_zero]
    simp [l1, l2]
  · simp only [omega, ell, exp_imK, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, add_zero]
    simp [l1, l2]

/-- **Two steps: the phase of `ω` turns rigidly.** For the paired map,
`ω(P'') = −κ(LQ')·κ(−LP)·ℓ(L)²·ω(P)` with `Q' = exp(−LP)`: the phase advances by
`2·arg ℓ(L) + π`, plus `π` exactly when the two real factors have opposite signs. -/
theorem omega_two_step (L P : ℍ) (hL : Slice L) :
    omega (NormedSpace.exp (L * NormedSpace.exp (-L * P))) =
      -((kappa (L * NormedSpace.exp (-L * P)) * kappa (-L * P) : ℝ) : ℂ) * (ell L ^ 2 * omega P) := by
  have hL' : Slice (-L) := ⟨by simp [hL.1], by simp [hL.2]⟩
  rw [omega_step L _ hL, omega_step (-L) P hL']
  have : ell (-L) = -ell L := by apply Complex.ext <;> simp [ell]
  rw [this]; push_cast; ring

/-- **The size of `ω` is governed by a closed system.** `|Im(LQ)|²` depends only on the slice part
of `Q` and on `|ω(Q)|²`; so does `Re(LQ)`, hence so does `κ(LQ)`. -/
theorem im_norm_sq_step (L Q : ℍ) (hL : Slice L) :
    ‖(L * Q).im‖ ^ 2 = (L.re * Q.imI + L.imI * Q.re) ^ 2 + (L.re ^ 2 + L.imI ^ 2) * (Q.imJ ^ 2 + Q.imK ^ 2) ∧
    (L * Q).re = L.re * Q.re - L.imI * Q.imI := by
  obtain ⟨l1, l2⟩ := hL
  constructor
  · rw [sq, ← normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [l1, l2]; ring
  · simp [l1, l2]

/-- **The Super Zeta readout cannot see the perpendicular part**: `D` depends only on `re` and `imI`. -/
theorem readout_blind (q₀ q₁ q₂ q₃ : ℝ) :
    (⟨0,0,1,0⟩ : ℍ) * ⟨q₀, q₁, q₂, q₃⟩ * ⟨0,0,0,1⟩ - (⟨0,0,0,1⟩ : ℍ) * ⟨q₀, q₁, q₂, q₃⟩ * ⟨0,0,1,0⟩ =
      ⟨2 * q₁, 2 * q₀, 0, 0⟩ := by
  ext <;> simp <;> ring

/-- **The turn about `i` sees only the perpendicular part**: `iQ − Qi = 2·(−q₃ j + q₂ k)`. -/
theorem turn_reads_perp (q₀ q₁ q₂ q₃ : ℝ) :
    (⟨0,1,0,0⟩ : ℍ) * ⟨q₀, q₁, q₂, q₃⟩ - (⟨q₀, q₁, q₂, q₃⟩ : ℍ) * ⟨0,1,0,0⟩ = ⟨0, 0, -2 * q₃, 2 * q₂⟩ := by
  ext <;> simp <;> ring

end ClassChebotarev.Castle
end

#print axioms ClassChebotarev.Castle.exp_im_scale
#print axioms ClassChebotarev.Castle.exp_slice
#print axioms ClassChebotarev.Castle.mul_slice
#print axioms ClassChebotarev.Castle.mul_perp
#print axioms ClassChebotarev.Castle.norm_exp_eq
#print axioms ClassChebotarev.Castle.kappa_le_norm_exp
#print axioms ClassChebotarev.Castle.transverse_deriv
#print axioms ClassChebotarev.Castle.kappa_neg_iff
#print axioms ClassChebotarev.Castle.fold_multipliers
#print axioms ClassChebotarev.Castle.fold_transverse_lt_one
#print axioms ClassChebotarev.Castle.omega_step
#print axioms ClassChebotarev.Castle.omega_two_step
#print axioms ClassChebotarev.Castle.im_norm_sq_step
#print axioms ClassChebotarev.Castle.readout_blind
#print axioms ClassChebotarev.Castle.turn_reads_perp
