import BandScale
import PairBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

open Filter
open scoped Asymptotics

theorem short_envelope {T η : ℝ} (ht : 1 ≤ T) (hη : 0 ≤ η)
    {H N : ℕ} (hn : log N ≤ 2*T) (hh : (H:ℝ) ≤ exp (η*T)) :
    shortCost H N ≤ 36*T^3*exp (η*T) := by
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ exp (η*T) := one_le_exp (by positivity)
  have h2 : 0 ≤ log N := log_natCast_nonneg N
  calc
    _ ≤ (3*exp (η*T))*(2*T)^2*(3*T) :=
      mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ h2 hn 2) (sq_nonneg _)
        (by positivity)) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Arbitrarily small loss, uniformly for H up to exp(ηT) and log N ≤ 2T. -/
theorem negligible {δ η B ε : ℝ} (hη : 0 ≤ η) (hgap : η < 2*δ)
    (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ H N : ℕ, log N ≤ 2*T → (H:ℝ) ≤ exp (η*T) →
      B * shortCost H N ≤ ε * exp (2*δ*T) := by
  have lil : (fun t : ℝ => (36*B)*t^3) =o[atTop] fun t => exp ((2*δ-η)*t) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(3:ℕ)) (sub_pos.mpr hgap)).const_mul_left (36*B)
  filter_upwards [eventually_ge_atTop (1:ℝ),lil.bound he] with T ht h
  intro H N hn hh
  have h' : 36*B*T^3 ≤ ε * exp ((2*δ-η)*T) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using h)
  calc
    _ ≤ B*(36*T^3*exp (η*T)) := mul_le_mul_of_nonneg_left (short_envelope ht hη hn hh) hB.le
    _ = 36*B*T^3*exp (η*T) := by ring
    _ ≤ ε * exp ((2*δ-η)*T) * exp (η*T) :=
      mul_le_mul_of_nonneg_right h' (exp_pos _).le
    _ = _ := by rw [mul_assoc,← exp_add,show (2*δ-η)*T+η*T=2*δ*T by ring]

/-- S, weights, band and cutoff can all vary after T is fixed. -/
theorem far_pressure {δ η B ε : ℝ} (hη : 0 ≤ η) (hgap : η < 2*δ)
    (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Finset ℕ) (w : ℕ → ℝ) (H N : ℕ) (l c r : ℝ) (E : Set ℝ),
      log N ≤ 2*T → (H:ℝ) ≤ exp (η*T) → S ⊆ Finset.Icc 1 N →
      (∀ p ∈ S, |w p| ≤ log p / p) →
      MeasurableSet E → E ⊆ Icc (T-2*r) (T+2*r) → 0 ≤ l → 0 ≤ c → volume.real E ≤ B →
      (∀ u ∈ Icc 0 l, B*c+gap T r δ ≤ dilation S w l E u) →
      (l^2-ε)*exp (2*δ*T) ≤ B * far S w (T-2*r) (T+2*r) l c H := by
  filter_upwards [negligible hη hgap hB he] with T hT
  intro S w H N l c r E hn hh hs hw hE hsub hl hc hb h
  have h1 := (forced_scale S w l c T r δ hE hsub hl hc hB hb h).2
  have h2 := (le_abs_self _).trans (short_bound S w (T-2*r) (T+2*r) l c H N hs hw)
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hB.le,hT H N hn hh]

/-- A cofinal upper estimate suffices against an eventual lower estimate. -/
theorem cofinal_escape {δ B l : ℝ} {F : ℝ → ℝ}
    (hl : 0 < l) (h : ∀ t : ℝ, ∃ T ≥ t, B * F T ≤ l^2/2 * exp (2*δ*T)) :
    ¬ (∀ᶠ T : ℝ in atTop, (l^2-l^2/4)*exp (2*δ*T) ≤ B * F T) := by
  intro h'
  obtain ⟨t,ht⟩ := eventually_atTop.mp h'
  obtain ⟨T,hT,hf⟩ := h t
  linarith only [ht T hT,hf,mul_pos (sq_pos_of_pos hl) (exp_pos (2*δ*T))]

end
end CylinderBand

#print axioms CylinderBand.short_envelope
#print axioms CylinderBand.negligible
#print axioms CylinderBand.far_pressure
#print axioms CylinderBand.cofinal_escape
