import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hidden30
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

noncomputable section
namespace OrbHidden30
open Complex Filter Topology
open scoped Real ComplexConjugate

/-- Iteration with fixed outer logarithm. -/
def orbit (a : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,1)
  | n+1 => pair a (orbit a n)

theorem conj_pair (a : ℂ) (ha : conj a = -a) (n : ℕ) :
    (orbit a n).2 = conj (orbit a n).1 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => simp [orbit,pair,← exp_conj,ha,ih]

theorem parity (k : ℕ) :
    tower principal 1 (2*k) = (orbit L (2*k)).2 ∧
    tower principal 1 (2*k+1) = (orbit L (2*k+1)).1 := by
  have h : tower principal 1 (2*k) = (orbit L (2*k)).2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by omega]
      simp only [tower,orbit,pair,principal,pow_succ,pow_mul,ih]
      norm_num
  exact ⟨h, by simp [tower,orbit,pair,principal,pow_mul,h]⟩

theorem no_pair_limit : ¬ ∃ p : ℂ, Tendsto (fun n => (orbit L n).1) atTop (𝓝 p) ∧
    Tendsto (fun n => (orbit L n).2) atTop (𝓝 p) := by
  rintro ⟨p,h₁,h₂⟩
  apply no_limit 1 p
  intro s hs
  change ∀ᶠ n in atTop, tower principal 1 n ∈ s
  have ha : ∀ᶠ n in atTop, (orbit L n).1 ∈ s := h₁ hs
  have hb : ∀ᶠ n in atTop, (orbit L n).2 ∈ s := h₂ hs
  filter_upwards [ha,hb] with n hA hB
  change (orbit L n).1 ∈ s at hA
  change (orbit L n).2 ∈ s at hB
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [← two_mul, (parity k).1]
    rwa [two_mul]
  · rwa [(parity k).2]

/-- The endpoint on the positive imaginary ray. -/
theorem boundary (d : ℝ) (h : Real.cos d = d) :
    let t := (Real.sin d : ℂ) + d * I
    ‖t‖ = 1 ∧ t * exp (-conj t) = I * Real.exp (-Real.sin d) := by
  dsimp only
  have ht : Real.sin d ^ 2 + d^2 = 1 := by simpa [h] using Real.sin_sq_add_cos_sq d
  constructor
  · rw [Complex.norm_def, normSq_apply]
    simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im]; simp [← sq,ht]
  · rw [map_add,map_mul,conj_ofReal,conj_ofReal,conj_I,mul_neg,← sub_eq_add_neg,
      neg_sub,sub_eq_neg_add,exp_add,exp_ofReal_mul_I,h,← ofReal_neg,← ofReal_exp]
    have ht' : (Real.sin d : ℂ)^2 + (d : ℂ)^2 = 1 := by exact_mod_cast ht
    have H : ((Real.sin d : ℂ)+d*I)*(d+(Real.sin d : ℂ)*I) = I := by
      rw [show ((Real.sin d : ℂ)+d*I)*(d+(Real.sin d : ℂ)*I) =
        ((Real.sin d : ℂ)^2 + (d : ℂ)^2)*I + d*Real.sin d*(I^2+1) by ring,ht',I_sq]
      ring
    rw [mul_left_comm,H,mul_comm]

/-- §109. The final rounding step after obtaining a bound on absolute turns. -/
theorem turn_digits (J : ℕ) (u : ℝ) (q : ℤ)
    (lo : 6.248*10^J < |u|) (hi : |u| < 6.249*10^J) (round : |u-q| ≤ 1/2) :
    (10:ℝ)^J < |(q:ℝ)| ∧ |(q:ℝ)| < 10^(J+1) := by
  have h := abs_sub_abs_le_abs_sub u (q:ℝ)
  have h' := abs_sub_abs_le_abs_sub (q:ℝ) u
  rw [abs_sub_comm (q:ℝ)] at h'
  have hh : 1 ≤ (10:ℝ)^J := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  constructor <;> linarith

/-- §110. Recover the factor 1/2 by comparing the tail term by term. -/
theorem remainder (x : ℂ) :
    ‖exp x-1-x‖ ≤ 1/2 * ‖x‖^2 * Real.exp ‖x‖ := by
  rw [sub_sub,show 1+x=(∑ j ∈ Finset.range 2, x^j/(j.factorial:ℂ)) by
    simp [Finset.sum_range_succ]]
  refine (norm_exp_sub_sum_le_exp_norm_sub_sum x 2).trans ?_
  rw [Real.exp_eq_exp_ℝ]
  have h := NormedSpace.expSeries_div_hasSum_exp ‖x‖
  refine hasSum_le (fun j => ?_) ((hasSum_nat_add_iff' 2).mpr h) (h.mul_left (1/2*‖x‖^2))
  rw [pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hp : 0 < (j.factorial : ℝ) := by positivity
  field_simp
  nlinarith [show 0 ≤ ‖x‖^j * (j:ℝ) * ‖x‖^2 by positivity,
    show 0 ≤ ‖x‖^j * (j:ℝ)^2 * ‖x‖^2 by positivity]

theorem near_return :
    let x := tower principal 1 7
    let r := π/2 * ‖x‖
    ‖tower principal 1 8 - 1 + L*x‖ ≤ 1/2 * r^2 * Real.exp r := by
  dsimp only
  have he : principal 7 = -L := by norm_num [principal]
  have hn : ‖L‖ = π/2 := by
    rw [L,norm_mul,norm_I,mul_one,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
  have hr := remainder (-L*tower principal 1 7)
  rw [norm_mul,norm_neg,hn,neg_mul,sub_neg_eq_add] at hr
  change ‖exp (principal 7 * tower principal 1 7) - 1 + L*tower principal 1 7‖ ≤ _
  rw [he,neg_mul]
  exact hr

theorem same_log (n : ℕ) : principal (n+8) = principal n := by
  norm_num [principal,pow_add]

/-- Two consequences of the polar identity at the following level.
The turn is expressed before rounding, and the log size is rescaled. -/
theorem next_level (n : ℕ) (z : ℂ) (q : ℤ) :
    let x := tower retained z n
    let y := tower retained z (n+1)
    let d := Real.log ‖y‖ / Real.log 10
    let φ := angle n*x.re - q*(2*π)
    let e := Real.log ‖tower retained z (n+2)‖ / Real.log 10
    e / (10:ℝ)^d = -angle (n+1) / Real.log 10 * Real.sin φ ∧
    angle (n+1) * y.re / (2*π) = (2*(n:ℝ)+3)/4 * (10:ℝ)^d * Real.cos φ := by
  intro x y d φ e
  have hy : y = (((10 : ℝ)^d : ℝ) : ℂ) * (Real.cos φ + (Real.sin φ : ℂ)*I) :=
    (retained_step n z q).2.1
  have he : e = -angle (n+1)*y.im / Real.log 10 := (retained_step (n+1) z 0).1
  have ht : 0 < (10:ℝ)^d := by positivity
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · rw [he,hy]
    simp only [mul_im,mul_re,ofReal_im,ofReal_re,add_re,add_im,I_re,I_im]
    field_simp
    ring
  · rw [hy]
    simp only [mul_im,mul_re,ofReal_im,ofReal_re,add_re,add_im,I_re,I_im]
    unfold angle
    push_cast
    have hp := Real.pi_pos
    field_simp
    ring

/-- §109: q₈ is obtained by rounding Φ₈/(2π), so the single
interval estimate on the normalized cosine controls its length. -/
theorem eighth_count (J : ℕ) (q₇ q₈ : ℤ) :
    let y := tower retained 1 7
    let φ := angle 6*(tower retained 1 6).re - q₇*(2*π)
    let d := Real.log ‖y‖ / Real.log 10
    let v := -(15/4 : ℝ) * Real.cos φ * 10^(d-J)
    6.248 < v → v < 6.249 →
    |angle 7 * y.re / (2*π) - q₈| ≤ 1/2 →
    (10:ℝ)^J < |(q₈:ℝ)| ∧ |(q₈:ℝ)| < 10^(J+1) := by
  intro y φ d v hv hw hq
  have ht : angle 7 * y.re / (2*π) = (2*(6:ℝ)+3)/4 * (10:ℝ)^d * Real.cos φ :=
    (next_level 6 1 q₇).2
  have he : angle 7 * y.re / (2*π) = -(v*10^J) := by
    rw [ht]
    unfold v
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<10),Real.rpow_natCast]
    field_simp
    ring
  have hp : 0 < v := by linarith
  have hu : |angle 7 * y.re / (2*π)| = v*10^J := by
    rw [he,abs_neg,abs_of_pos (by positivity : 0 < v*(10:ℝ)^J)]
  apply turn_digits J _ q₈ _ _ hq
  · rw [hu]
    exact mul_lt_mul_of_pos_right hv (by positivity)
  · rw [hu]
    exact mul_lt_mul_of_pos_right hw (by positivity)

/-- §107. Every interior first-quadrant solution on the imaginary ray
has smaller modulus than the boundary point. Here v=π/2−u, so the
argument equation reads v=r cos v. This comparison avoids differentiating
an implicitly chosen solution. -/
theorem interior_ray (r v d : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hv : 0 ≤ v) (hv' : v ≤ π/2) (ha : v = r * Real.cos v)
    (hd : 0 < d) (hc : Real.cos d = d) :
    r * Real.exp (-r * Real.sin v) < Real.exp (-Real.sin d) := by
  have hvπ : v ≤ π := by linarith [Real.pi_pos]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hv hvπ
  have hp := Real.cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [Real.pi_pos],hv'⟩)
  have hle : v ≤ d := by
    by_contra! h'
    have he := Real.cos_le_cos_of_nonneg_of_le_pi hd.le hvπ h'.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hr'.le) hp]
  have h₁ : Real.sin d - Real.sin v ≤ Real.cos v * (d-v) := by
    have h := Real.sin_add v (d-v)
    rw [show v+(d-v)=d by ring] at h
    linarith [mul_le_mul_of_nonneg_left (Real.sin_le (sub_nonneg.mpr hle)) hp,
      mul_le_mul_of_nonneg_left (Real.cos_le_one (d-v)) hs]
  have h₂ := Real.cos_le_one (d-v)
  rw [Real.cos_sub,hc] at h₂
  have h₃ := Real.sin_sq_add_cos_sq v
  have hh : Real.sin d - r*Real.sin v ≤ 1-r := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 + Real.sin v by linarith)
    linarith only [h₁,h₂,h₃,congrArg (fun t : ℝ => Real.cos v * t) ha,
      congrArg (fun t : ℝ => r * t) h₃]
  have hl := Real.log_lt_sub_one_of_pos hr hr'.ne
  calc
    r * Real.exp (-r * Real.sin v) =
        Real.exp (Real.log r + -r * Real.sin v) := by rw [Real.exp_add,Real.exp_log hr]
    _ < _ := Real.exp_lt_exp.mpr (by linarith)

theorem interior_radius (r u d : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hu : 0 < u) (hu' : u < π/2) (ha : u + r * Real.sin u = π/2)
    (hd : 0 < d) (hc : Real.cos d = d) :
    r * Real.exp (-r * Real.cos u) < Real.exp (-Real.sin d) := by
  have he : π/2-u = r * Real.cos (π/2-u) := by rw [Real.cos_pi_div_two_sub]; linarith
  simpa only [Real.sin_pi_div_two_sub] using
    interior_ray r (π/2-u) d hr hr' (by linarith) (by linarith) he hd hc

/-- The argument along every circle of radius at most one is strictly
increasing, including the boundary where its derivative can vanish. -/
theorem strict_angle (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    StrictMono (fun u : ℝ => u + r * Real.sin u) := by
  intro x y hxy
  let b := (y-x)/2
  let a := (x+y)/2
  have hb : 0 < b := by unfold b; linarith
  have hd : Real.sin y - Real.sin x = 2 * Real.cos a * Real.sin b := by
    have h₁ := Real.sin_add a b
    have h₂ := Real.sin_sub a b
    rw [show a+b=y by unfold a b; ring] at h₁
    rw [show a-b=x by unfold a b; ring] at h₂
    linarith
  have ht := Real.abs_sin_lt_abs hb.ne'
  rw [abs_of_pos hb] at ht
  have he : |r * (Real.sin y - Real.sin x)| < y-x := by
    rw [hd,abs_mul,abs_of_nonneg hr,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 1 * (2 * 1 * |Real.sin b|) := by
        gcongr
        exact Real.abs_cos_le_one a
      _ < _ := by unfold b at ht ⊢; linarith
  dsimp only
  linarith [(abs_lt.mp he).1]

theorem unique_boundary_angle (u d : ℝ) (hd : Real.cos d = d) :
    u + Real.sin u = π/2 ↔ u = π/2-d := by
  have he : π/2-d + Real.sin (π/2-d) = π/2 := by rw [Real.sin_pi_div_two_sub,hd]; ring
  constructor
  · intro h
    apply (strict_angle 1 zero_le_one le_rfl).injective
    simpa only [one_mul] using h.trans he.symm
  · rintro rfl
    exact he

#print axioms strict_angle
#print axioms unique_boundary_angle
#print axioms interior_radius
#print axioms interior_ray
#print axioms eighth_count
#print axioms next_level
#print axioms conj_pair
#print axioms parity
#print axioms no_pair_limit
#print axioms boundary
#print axioms turn_digits
#print axioms remainder
#print axioms near_return
#print axioms same_log
end OrbHidden30






