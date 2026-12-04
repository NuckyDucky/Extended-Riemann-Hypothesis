import PrimeHornCoordinates
import PrimeHornFrobeniusCountBound
import PrimeHornSexticWindow
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Quaternion half-turns with arbitrary real axes and an oriented phase
reading of the actual sextic prime pulses. -/
namespace PrimeHorn

open Finset Set FieldTarget SuperZetaResearch.LiuComparison
open scoped Quaternion ComplexConjugate
open private exactTrace_eq_pulses from PrimeHornSexticWindow

noncomputable section

/-- Conjugation by a nonzero pure quaternion is the half-turn about its
axis, for arbitrary real coordinates. The formula uses its squared norm. -/
theorem imaginary_quaternion_conjugation (a b c x y z : ℝ) :
    let q : ℍ[ℝ] := ⟨0, a, b, c⟩
    let s := a ^ 2 + b ^ 2 + c ^ 2
    let d := a*x + b*y + c*z
    q * ⟨0, x, y, z⟩ * q⁻¹ =
      ⟨0, (2*a*d-s*x)/s, (2*b*d-s*y)/s, (2*c*d-s*z)/s⟩ := by
  let q : ℍ[ℝ] := ⟨0, a, b, c⟩
  let v : ℍ[ℝ] := ⟨0, x, y, z⟩
  let s := a ^ 2 + b ^ 2 + c ^ 2
  let d := a*x + b*y + c*z
  change q * v * q⁻¹ = ⟨0, (2*a*d-s*x)/s, (2*b*d-s*y)/s, (2*c*d-s*z)/s⟩
  have hs : Quaternion.normSq q = s := by
    simp [q, s, Quaternion.normSq_def']
  have hRaw : q * v * star q = ⟨0, 2*a*d-s*x, 2*b*d-s*y, 2*c*d-s*z⟩ := by
    apply Quaternion.ext <;> simp [q, v, d, s] <;> ring
  rw [Quaternion.inv_def, Algebra.mul_smul_comm, hs, hRaw]
  apply Quaternion.ext <;> simp [div_eq_mul_inv, mul_comm]

theorem tilted_half_turn_rail (t x y z : ℝ) :
    let q : ℍ[ℝ] := ⟨0, 1, 0, t⟩
    (q * ⟨0, x, y, z⟩ * q⁻¹).imI = ((1-t^2)*x + 2*t*z)/(1+t^2) := by
  dsimp only
  have h := congrArg (fun q : ℍ[ℝ] => q.imI) (imaginary_quaternion_conjugation 1 0 t x y z)
  dsimp only at h
  rw [h]
  norm_num
  congr 1
  ring

/-- Successive half-turns with tilted axes compose in the scalar-j
plane. Their order is visible in the sign of the j coefficient. -/
theorem tilted_half_turn_product (t s : ℝ) :
    (⟨0, 1, 0, t⟩ : ℍ[ℝ]) * ⟨0, 1, 0, s⟩ = ⟨-(1+t*s), 0, t-s, 0⟩ := by
  apply Quaternion.ext <;> simp <;> ring

theorem quaternion_conjugation_preserves_normSq {q : ℍ[ℝ]} (hq : q ≠ 0) (v : ℍ[ℝ]) :
    Quaternion.normSq (q * v * q⁻¹) = Quaternion.normSq v := by
  rw [map_mul, map_mul, Quaternion.normSq_inv]
  field_simp [Quaternion.normSq_ne_zero.mpr hq]

/-- The real projections of one nonconstant cyclic mode are centered at
every cycle length, with no special choice of quadratic radicals. -/
theorem cyclic_phase_projections_centered {m : ℕ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) (hm : 1 < m) (z : ℂ) :
    (∑ k ∈ range m, (ω^k * z).re) = 0 := by
  rw [← Complex.re_sum, ← Finset.sum_mul, hω.geom_sum_eq_zero hm, zero_mul, Complex.zero_re]

def phaseA (z : ℂ) : ℝ := -z.re / 2 + (Real.sqrt 3 / 2) * z.im
def phaseB (z : ℂ) : ℝ := -z.re / 2 - (Real.sqrt 3 / 2) * z.im

def phaseQuaternion (z : ℂ) : ℍ[ℝ] := ⟨0, 0, z.re, z.im⟩

theorem phase_quaternion_half_turn_j (z : ℂ) :
    paint ⟨0, 0, 1, 0⟩ (phaseQuaternion z) = phaseQuaternion (conj z) := by
  apply Quaternion.ext <;> simp [paint, phaseQuaternion]

theorem phase_quaternion_rotate (θ : ℝ) (z : ℂ) :
    paint ⟨Real.cos (θ/2), Real.sin (θ/2), 0, 0⟩ (phaseQuaternion z) =
      phaseQuaternion ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) * z) := by
  have hc := Real.cos_two_mul (θ/2)
  have hs := Real.sin_two_mul (θ/2)
  rw [show (2 : ℝ) * (θ/2) = θ by ring] at hc hs
  have hc' : Real.cos θ = Real.cos (θ/2)^2 - Real.sin (θ/2)^2 := by
    linarith [Real.sin_sq_add_cos_sq (θ/2)]
  rw [hc', hs]
  apply Quaternion.ext <;>
    simp [paint, phaseQuaternion, Complex.mul_re, Complex.mul_im] <;> ring

theorem phase_projections_recover (z : ℂ) :
    phaseA z + phaseB z + z.re = 0 ∧
      scalarPhase (phaseA z) (phaseB z) z.re = z := by
  have hroot : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · unfold phaseA phaseB
    ring
  · apply Complex.ext
    · rfl
    · simp only [phaseA, phaseB, scalarPhase]
      linear_combination (z.im / 3) * hroot

theorem phase_projections_conj (z : ℂ) :
    (phaseA (conj z), phaseB (conj z), (conj z).re) = (phaseB z, phaseA z, z.re) := by
  simp [phaseA, phaseB, sub_eq_add_neg]

theorem phase_projections_energy (z : ℂ) :
    (phaseA z)^2 + (phaseB z)^2 + z.re^2 = 3/2 * (z.re^2 + z.im^2) := by
  unfold phaseA phaseB
  linear_combination (z.im^2 / 2) * (Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num))

theorem opposite_cycle_slice_increments (w : ℝ) :
    let z : ℂ := ⟨w, Real.sqrt 3 * w⟩
    (phaseA z, phaseB z, z.re) = (w, -2*w, w) ∧
      (phaseA (conj z), phaseB (conj z), (conj z).re) = (-2*w, w, w) := by
  let z : ℂ := ⟨w, Real.sqrt 3 * w⟩
  have hA : phaseA z = w := by
    simp only [phaseA, z]
    linear_combination (w/2) * (Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num))
  have hB : phaseB z = -2*w := by
    simp only [phaseB, z]
    linear_combination -(w/2) * (Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num))
  change (phaseA z, phaseB z, z.re) = _ ∧
    (phaseA (conj z), phaseB (conj z), (conj z).re) = _
  exact ⟨by rw [hA, hB], by rw [phase_projections_conj, hA, hB]⟩

/-- Three centered scores spend an exact common positive budget. -/
theorem centered_positive_budget {a b c : ℝ} (h : a+b+c = 0) :
    max a 0 + max b 0 + max c 0 = max |a| (max |b| |c|) := by
  simp only [abs_eq_max_neg]
  grind

private abbrev PhasePerm := Equiv.Perm (Fin 3)

/-- Use the first label to distinguish the two inverses of order three. -/
def cycleDirection (g : PhasePerm) : ℤ :=
  if s3StandardTrace g = -1 then if g 0 = 1 then 1 else -1 else 0

theorem cycleDirection_inverse (g : PhasePerm) :
    cycleDirection g⁻¹ = -cycleDirection g := by
  have h : ∀ u : PhasePerm, cycleDirection u⁻¹ = -cycleDirection u := by decide +kernel
  exact h g

def orientedPrimeWeight (places : PlaceChoices) (p : ℕ) : ℂ :=
  ⟨pathLogWeight (paintedPath (sexticStep places)) p,
    if p.Prime ∧ p ≠ 23 then
      Real.sqrt 3 * (cycleDirection (sexticStep places p) : ℝ) * Real.log p
    else 0⟩

theorem orientedPrimeWeight_re (places : PlaceChoices) (p : ℕ) :
    (orientedPrimeWeight places p).re = discriminant23PrimeLogWeight p :=
  sextic_path_weight places p

/-- Complex pulse whose orientation may depend on the chosen labels.
It has the same cutoff convention and normalization as the real pulse. -/
def orientedSexticReading (places : PlaceChoices) (N : ℕ) (u : ℝ) : ℂ :=
  ∑ p ∈ range N, (Ioc (Real.log p) (Real.log (2 * (p : ℝ)))).indicator
    (fun t => (Real.exp (-(1/2 : ℝ)*t) : ℂ) * orientedPrimeWeight places p) u

theorem orientedSexticReading_re (places : PlaceChoices) {u : ℝ} {N : ℕ}
    (hN : Real.exp u < (N : ℝ)) :
    (orientedSexticReading places N u).re = exactTraceReading u := by
  rw [exactTrace_eq_pulses le_rfl hN, orientedSexticReading, Complex.re_sum]
  apply sum_congr rfl
  intro p _
  unfold primePulse
  by_cases h : u ∈ Ioc (Real.log p) (Real.log (2 * (p : ℝ)))
  · rw [indicator_of_mem h, indicator_of_mem h]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, orientedPrimeWeight_re, mul_comm]
  · rw [indicator_of_notMem h, indicator_of_notMem h, Complex.zero_re]

theorem three_phase_cylinders_pointwise (places : PlaceChoices) {u : ℝ} {N : ℕ}
    (hN : Real.exp u < (N : ℝ)) :
    let z := orientedSexticReading places N u
    let a := phaseA z
    let b := phaseB z
    let c := exactTraceReading u
    a+b+c = 0 ∧ scalarPhase a b c = z ∧
      max a 0 + max b 0 + max c 0 = max |a| (max |b| |c|) := by
  simp only [← orientedSexticReading_re places hN]
  exact ⟨(phase_projections_recover _).1, (phase_projections_recover _).2,
    centered_positive_budget (phase_projections_recover _).1⟩

/-- While the active indices of nonzero pulses agree, all phase
coordinates have the same positive decay multiplier. -/
theorem orientedSexticReading_same_shell (places : PlaceChoices) (N : ℕ) (u v : ℝ)
    (hActive : ∀ p ∈ range N, orientedPrimeWeight places p ≠ 0 →
      (u ∈ Ioc (Real.log p) (Real.log (2 * (p : ℝ))) ↔
        v ∈ Ioc (Real.log p) (Real.log (2 * (p : ℝ))))) :
    orientedSexticReading places N v =
      (Real.exp (-(v-u)/2) : ℂ) * orientedSexticReading places N u := by
  rw [orientedSexticReading, orientedSexticReading, Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hw : orientedPrimeWeight places p = 0
  · simp [hw]
  by_cases h : u ∈ Ioc (Real.log p) (Real.log (2 * (p : ℝ)))
  · rw [indicator_of_mem h, indicator_of_mem ((hActive p hp hw).mp h), ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -(v-u)/2 + -(1/2 : ℝ)*u = -(1/2 : ℝ)*v by ring]
  · rw [indicator_of_notMem (fun hv => h ((hActive p hp hw).mpr hv)),
      indicator_of_notMem h, mul_zero]

theorem oriented_display_marks_47_71 : cubicMove 47 = .turn ∧ cubicMove 71 = .reverseTurn := by
  decide +kernel

end
end PrimeHorn

#print axioms PrimeHorn.imaginary_quaternion_conjugation
#print axioms PrimeHorn.tilted_half_turn_rail
#print axioms PrimeHorn.tilted_half_turn_product
#print axioms PrimeHorn.quaternion_conjugation_preserves_normSq
#print axioms PrimeHorn.cyclic_phase_projections_centered
#print axioms PrimeHorn.phase_quaternion_half_turn_j
#print axioms PrimeHorn.phase_quaternion_rotate
#print axioms PrimeHorn.phase_projections_recover
#print axioms PrimeHorn.phase_projections_conj
#print axioms PrimeHorn.phase_projections_energy
#print axioms PrimeHorn.opposite_cycle_slice_increments
#print axioms PrimeHorn.centered_positive_budget
#print axioms PrimeHorn.cycleDirection_inverse
#print axioms PrimeHorn.orientedPrimeWeight_re
#print axioms PrimeHorn.orientedSexticReading_re
#print axioms PrimeHorn.three_phase_cylinders_pointwise
#print axioms PrimeHorn.orientedSexticReading_same_shell
#print axioms PrimeHorn.oriented_display_marks_47_71
