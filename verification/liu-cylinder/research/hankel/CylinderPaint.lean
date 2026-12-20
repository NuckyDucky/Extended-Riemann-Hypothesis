import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The cylinder's signed Laguerre profile and the rotation recurrence. -/
noncomputable section
namespace FieldTarget.CylinderThesis.PrimeRotation

def D (z : ℂ) : ℂ :=
  4 + 24*z + 49*z^2 + 29*z^3 - 29*z^4 - 49*z^5 - 24*z^6 - 4*z^7

def C (z : ℂ) : ℂ := (z-1)*D z
def W (x : ℂ) : ℂ := x*(1-9*x/4)*(1-2*x)^2
def Q (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1-9*x/2
  | n+2 => (2-9*x)*Q x (n+1) - Q x n

theorem difference (z : ℂ) :
    D z = (1-z)*(z+1)^2*(2*z+1)^2*(z+2)^2 := by unfold D; ring

theorem filter (z : ℂ) :
    C z = -((z-1)*(z+1)*(2*z+1)*(z+2))^2 := by
  rw [C, difference]
  ring

def u (s : ℂ) : ℂ := (s+1)/(s-2)
def lam (s : ℂ) : ℂ := 1/((2-s)*(1+s))

theorem cayley (s : ℂ) (hl : s ≠ -1) (hr : s ≠ 2) :
    u s + (u s)⁻¹ = 2 - 9*lam s := by
  have h1 : 1+s ≠ 0 := by intro h; apply hl; linear_combination h
  have h2 : s+1 ≠ 0 := by rwa [add_comm]
  unfold u lam
  field_simp [sub_ne_zero.mpr hr, sub_ne_zero.mpr (Ne.symm hr)]
  ring

theorem coord {z x : ℂ} (hz : z ≠ 0) (hx : z+z⁻¹ = 2-9*x) :
    x = -(z-1)^2/(9*z) := by
  field_simp at hx ⊢
  linear_combination hx

theorem filter_weight {z x : ℂ} (hz : z ≠ 0) (hx : z+z⁻¹ = 2-9*x) :
    C z = 2916*z^4*W x := by
  rw [filter, coord hz hx, W]
  field_simp
  ring

theorem rotation {z x : ℂ} (hz : z ≠ 0) (hx : z+z⁻¹ = 2-9*x) (j : ℕ) :
    Q x j = (z^j+(z⁻¹)^j)/2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Q]
  | one => rw [Q,pow_one,pow_one,hx]; ring
  | more j ha hb =>
    rw [Q,ha,hb,← hx]
    simp only [pow_succ]
    field_simp
    ring

theorem rotated_weight {z x : ℂ} (hz : z ≠ 0) (hx : z+z⁻¹ = 2-9*x) (j : ℕ) :
    W x * Q x (j+4) = (C z * z^j + C (z⁻¹) * (z⁻¹)^j)/5832 := by
  have hi : z⁻¹+(z⁻¹)⁻¹ = 2-9*x := by rw [inv_inv,add_comm,hx]
  rw [rotation hz hx, filter_weight hz hx, filter_weight (inv_ne_zero hz) hi,
    pow_add,pow_add]
  ring

theorem norm_identity (s : ℂ) (hr : s ≠ 2) :
    ‖u s‖^2 = 1 + 6*(s.re-1/2)/‖s-2‖^2 := by
  rw [u, norm_div,div_pow]
  have h : ‖s-2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr)
  field_simp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

end FieldTarget.CylinderThesis.PrimeRotation
