import TurnWindow
import TurnLimits

/-!
The full-turn reading uses the same old signed triangle at level 1.
All three ordinates are finite sums. This file keeps the centering
limit and the remaining uniform estimate visible as separate inputs.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse
open Real TurnStack TurnLists TurnDifference Filter Topology
open FieldTarget.Spire.Second PrimeHorn.Planimeter

variable {τ : Type}

abbrev Weights (τ : Type) := τ → τ → ℕ → ℝ

def field (w : Weights τ) (β c : ℝ) : Kernel τ :=
  fun g h x => centered (raw (w g h) β) c x

def signed (w : Weights τ) (β : ℝ) : Kernel τ :=
  fun g h x => exp (-|x|/2) * value (heights (w g h) β |x|) 1

def Density (w : Weights τ) (β c : ℝ) : Prop :=
  ∀ g h, Tendsto (fun t => exp (-t)*ordinate (w g h) β (exp t)) atTop (𝓝 c)

def Exchange (w : Weights τ) : Prop := ∀ g h, w h g = w g h

theorem reflected (w : Weights τ) (β c : ℝ) (g h : τ) (x : ℝ) :
    field w β c g h (-x) = field w β c g h x := by
  simp only [field,centered,raw,abs_neg,neg_neg]
  rw [add_comm (exp (-x/2))]

theorem reciprocal {w : Weights τ} (hw : Exchange w) (β c : ℝ) :
    TurnLists.Symmetric (field w β c) := by
  intro g h x
  rw [reflected]
  simp [field,hw g h]

theorem read_positive {β : ℝ} (h0 : 0 < β) (hb : β ≤ 1/10) (w : Weights τ) (c : ℝ)
    (g h : τ) {x : ℝ} (hx : 0 ≤ x) :
    signed w β g h x = filterPair (field w β c) step ratio g h x := by
  unfold signed filterPair field
  rw [abs_of_nonneg hx,three_scales h0 hb hx (w g h) c,← mul_assoc,← exp_add,
    show -x/2+x/2=0 by ring,exp_zero,one_mul]

theorem exact_turn {β : ℝ} (h0 : 0 < β) (hb : β ≤ 1/10) {w : Weights τ} (hw : Exchange w)
    (c : ℝ) : signed w β = filterPair (field w β c) step ratio := by
  funext g h x
  rcases le_total 0 x with hx | hx
  · exact read_positive h0 hb w c g h hx
  · rw [← symmetric_filter (reciprocal hw β c) step ratio g h x,
        ← read_positive h0 hb w c h g (neg_nonneg.mpr hx)]
    simp [signed,hw g h]

theorem central_gap {β : ℝ} (hb : β ≤ 1/10) (w : Weights τ) (c : ℝ) :
    Gap (filterPair (field w β c) step ratio) β := by
  intro g h x hx
  have hL := step_pos
  rw [abs_le] at hx
  have hz (y : ℝ) (hy : |y| ≤ step+2*β) : raw (w g h) β y = 0 := by
    rw [raw,cutoff_zero hb hy,mul_zero]
  unfold filterPair field ratio
  rw [center_cancel,hz _ (abs_le.mpr (by constructor <;> linarith)),
    hz _ (abs_le.mpr (by constructor <;> linarith)),
    hz _ (abs_le.mpr (by constructor <;> linarith))]
  simp [stencil]

theorem painted (w : Weights τ) (β : ℝ) (g h : τ) (x : ℝ) :
    let f := heights (w g h) β |x|
    loop (points f 1) 2 =
      jet 1 0 ⟨energy (points f 1) 2 / 2, -56 * (exp (|x|/2) * signed w β g h x),0,0⟩ := by
  dsimp only
  rw [paint,signed,← mul_assoc (exp _),← exp_add,show |x|/2 + -|x|/2 = 0 by ring,exp_zero]
  simp

theorem density_scaled {w : Weights τ} {β c : ℝ} (hw : Density w β c) (g h : τ) :
    Tendsto (fun t => exp (-t/2)*field w β c g h t) atTop (𝓝 0) := by
  have hh := (hw g h).sub (((tendsto_const_nhds (x:=(1:ℝ))).add
    Real.tendsto_exp_neg_atTop_nhds_zero).const_mul c)
  simp only [add_zero,mul_one,sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [field,centered,raw,abs_of_nonneg ht]
  rw [mul_sub (exp _),← mul_assoc,← exp_add,show -t/2 + -t/2 = -t by ring,
    mul_left_comm (exp _) c, mul_add (exp _),← exp_add,← exp_add,
    show -t/2+t/2 = 0 by ring,show -t/2 + -t/2 = -t by ring,exp_zero]

theorem forward {w : Weights τ} {β c : ℝ} (hw : Density w β c) (g h : τ) (x : ℝ) :
    Tendsto (fun n : ℕ => ratio^n * field w β c g h (x+n*step)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => x+n*step) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const step_pos).eventually
      (eventually_ge_atTop (b-x))] with n hn
    linarith
  have hh := ((density_scaled hw g h).comp ha).const_mul (exp (x/2))
  rw [mul_zero] at hh
  apply hh.congr
  intro n
  simp only [Function.comp_apply,ratio]
  rw [← mul_assoc,← exp_add,← Real.exp_natCast_mul,show x/2 + -(x+n*step)/2 = n*(-step/2) by ring]

theorem boundary_of_density {w : Weights τ} {β c : ℝ} (hw : Density w β c) :
    Boundary (field w β c) ratio step := by
  intro g h x
  have hh := (forward hw g h (-x)).add (forward hw g h x)
  rw [add_zero] at hh
  apply hh.congr
  intro n
  rw [mul_add,show -x+n*step = -(x-n*step) by ring,reflected]

/-- Sublinearity of the signed areas on lists, with the ordinary first-order
density of each tent, implies sublinearity for the original centered lists. -/
theorem sublinear [Fintype τ] {w : Weights τ} {β c : ℝ} (h0 : 0 < β) (hb : β ≤ 1/10)
    (hw : Exchange w) (hd : Density w β c) (h : Sublinear (signed w β) β) :
    Sublinear (field w β c) β := by
  rw [exact_turn h0 hb hw c] at h
  exact sublinear_of_turns h0 step_pos.le ratio_pos ratio_le (reciprocal hw β c)
    (boundary_of_density hd) (central_gap hb w c) h

#print axioms exact_turn
#print axioms central_gap
#print axioms painted
#print axioms density_scaled
#print axioms boundary_of_density
#print axioms sublinear
end FieldTarget.CylinderThesis.TurnPulse
