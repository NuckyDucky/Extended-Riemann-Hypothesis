import OrbStripCenter29
import OrbStripSeed29
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos

/-! Rational enclosures and exact first-order data at the upper tip.
The numerical comparisons use kernel reduction. -/

noncomputable section
namespace OrbStrip
open Set SuperZeta.Dottie
open scoped ComplexConjugate

def pole (d : ℝ) : ℂ := ⟨Real.sin d,d⟩
def tip (d : ℝ) : ℂ := Complex.I * (radius d : ℂ)
def diskRadius (d : ℝ) := ‖pole d - centerPoint‖

variable {d : ℝ}

theorem d_bounds (hd : d ∈ Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    0.73908513 < d ∧ d < 0.73908514 := by
  have hl : (0.73908513:ℝ) < Real.cos 0.73908513 := by dyadic_interval [prec := 40]
  have hu : Real.cos 0.73908514 < 0.73908514 := by dyadic_interval [prec := 40]
  constructor
  · by_contra! hb
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hd.1.le
      (by linarith [Real.pi_gt_three]) hb
    linarith
  · by_contra! hb
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (by linarith [hd.2, hd.1]) hb
    linarith

theorem strip_constants (hd : d ∈ Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    0.673612 < Real.sin d ∧ Real.sin d < 0.673613 ∧
    0.509863 < radius d ∧ radius d < 0.509864 := by
  obtain ⟨hl,hu⟩ := d_bounds hd he
  unfold radius
  dyadic_interval [prec := 32]

theorem pole_unit (he : d = Real.cos d) : ‖pole d‖ = 1 := by
  have hs := plane_sq (pole d)
  change ‖pole d‖ ^ 2 = Real.sin d ^ 2 + d ^ 2 at hs
  have h := Real.sin_sq_add_cos_sq d
  rw [← he] at h
  nlinarith [norm_nonneg (pole d)]

theorem disk_bounds (hd : d ∈ Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    0.85 < diskRadius d ∧ diskRadius d < 0.86 := by
  obtain ⟨hl,hu,_⟩ := strip_constants hd he
  have hs := shifted_sq (pole d)
  change ‖pole d - centerPoint‖ ^ 2 = (Real.sin d - 1/4)^2 + d^2 at hs
  have h := Real.sin_sq_add_cos_sq d
  rw [← he] at h
  unfold diskRadius
  constructor <;> nlinarith [norm_nonneg (pole d - centerPoint)]

theorem lifts (hd : d ∈ Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    tip d * Complex.exp (conj (pole d)) = pole d ∧
      -tip d * Complex.exp (pole d) = conj (pole d) := by
  have hh : eccentricity d = 1 := by rw [eccentricity, ← he, div_self hd.1.ne']
  have hp : parameter d = tip d := by
    rw [parameter, (dottie_fixed_multiplier hd he).2.2]
    rfl
  have ha : amplitude d = Real.sin d := by rw [amplitude,hh,one_mul]
  have hu : upperLog d = pole d := by
    apply Complex.ext <;> simp [upperLog,ha,pole,-Complex.ofReal_sin]
  have hl : lowerLog d = conj (pole d) := by
    apply Complex.ext <;> simp [lowerLog,ha,pole,-Complex.ofReal_sin]
  simpa only [phasePair, hu, hl, hp] using
    centerline_lifts (u:=d) (by rw [← he]; exact hd.1.ne')

theorem neutral (hd : d ∈ Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    ret (tip d) (pole d) = pole d ∧ HasDerivAt (ret (tip d)) 1 (pole d) := by
  obtain ⟨hl,hu⟩ := lifts hd he
  have hf : ret (tip d) (pole d) = pole d := by rw [ret,hu,hl]
  have h := ret_derivative (tip d) (pole d)
  rw [hf, neg_mul, ← mul_neg, ← neg_mul (tip d), hu,
    Complex.mul_conj', pole_unit he] at h
  exact ⟨hf, by simpa using h⟩

end OrbStrip

#print axioms OrbStrip.strip_constants
#print axioms OrbStrip.disk_bounds
#print axioms OrbStrip.neutral
