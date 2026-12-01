import LiuThetaSectionShear
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The constant coordinate of the sextic frame has Hermitian weight
three. Its positive square root makes the product theta lattice integral
at the prime three, with the same mixed coefficient at good places. -/

namespace SuperZetaResearch.LiuComparison

open Matrix

section CubicFrame

variable {R : Type*} [CommRing R]

private theorem cubic_phase_square {w : R} (hw : w ^ 2 + w + 1 = 0) :
    (w - w ^ 2) ^ 2 = -3 := by
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have h4 : w ^ 4 = w := by linear_combination w * h3
  linear_combination h4 - 2 * h3 + hw

/-- With the fourth and third roots of unity in the base, their product
gives a square root of three fixed by conjugation. -/
theorem cubic_real_scale {w i : R} (hw : w ^ 2 + w + 1 = 0) (hi : i ^ 2 = -1)
    (c : R →+* R) (hcw : c w = w ^ 2) (hci : c i = -i) :
    (i * (w - w ^ 2)) ^ 2 = 3 ∧ c (i * (w - w ^ 2)) = i * (w - w ^ 2) := by
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have h4 : (w ^ 2) ^ 2 = w := by linear_combination w * h3
  constructor
  · rw [mul_pow, hi, cubic_phase_square hw]
    ring
  · rw [map_mul, map_sub, map_pow, hcw, hci, h4]
    ring

/-- The cubic roots in the basis with constant vector `1 / η` and
the two Fourier eigenvectors. -/
def cubicRootsInPolarizedFrame (η w : R) : Matrix (Fin 3) (Fin 3) R :=
  !![η, 0, 0; 0, -1, -w; 0, -1, -(w ^ 2)]

theorem cubic_roots_polarized_det (η w : R) :
    (cubicRootsInPolarizedFrame η w).det = η * (w ^ 2 - w) := by
  norm_num [cubicRootsInPolarizedFrame, Matrix.det_fin_three]
  ring

theorem cubic_roots_polarized_det_sq {η w : R} (hη : η ^ 2 = 3)
    (hw : w ^ 2 + w + 1 = 0) :
    (cubicRootsInPolarizedFrame η w).det ^ 2 = -9 := by
  have hGap : (w ^ 2 - w) ^ 2 = -3 := by
    linear_combination cubic_phase_square hw
  rw [cubic_roots_polarized_det, mul_pow, hη, hGap]
  ring

/-- The root transposition becomes a swap of just the two phase entries. -/
theorem cubic_roots_polarized_swap {η w : R} (hw : w ^ 2 + w + 1 = 0) :
    cubicRootsInPolarizedFrame η w * !![1, 0, 0; 0, 1, -1; 0, 0, -1] =
      !![1, 0, 0; 0, 0, 1; 0, 1, 0] * cubicRootsInPolarizedFrame η w := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [cubicRootsInPolarizedFrame, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals linear_combination hw

/-- At the conjugate coefficient places the constant scaling has
exactly the original factor three. -/
theorem cubic_polarized_form [StarRing R] {η : R} (hη : star η * η = 3) :
    (diagonal ![η, 1, 1]).conjTranspose * diagonal ![η, 1, 1] =
      diagonal ![(3 : R), 1, 1] := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  fin_cases a <;> simp [hη]

end CubicFrame

section PowerBasis

variable {K : Type*} [Field K] [CharZero K]

/-- The identity for the derivative of the defining cubic gives the
coordinates in the power basis at three. -/
theorem cubic_second_root_power_coordinates {a b c Δ : K}
    (ha : a ^ 3 - a - 1 = 0) (hs : a + b + c = 0)
    (hp : a * b + b * c + c * a = -1)
    (hΔ : Δ = (a - b) * (a - c) * (b - c)) (hDisc : Δ ^ 2 = -23) :
    b = 2 * Δ / 23 + (9 * Δ / 23 - 1) / 2 * a + (3 / Δ) * a ^ 2 := by
  have hne : Δ ≠ 0 := by
    intro hn
    norm_num [hn] at hDisc
  have hDeriv : (a - b) * (a - c) = 3 * a ^ 2 - 1 := by
    linear_combination hp - 2 * a * hs
  have hInv : (3 * a ^ 2 - 1) * ((4 + 9 * a - 6 * a ^ 2) / 23) = 1 := by
    linear_combination ((-18 * a + 27) / 23) * ha
  have hbc : b - c = Δ * ((4 + 9 * a - 6 * a ^ 2) / 23) := by
    rw [hΔ, hDeriv]
    calc
      _ = ((3 * a ^ 2 - 1) * ((4 + 9 * a - 6 * a ^ 2) / 23)) * (b - c) := by
        rw [hInv, one_mul]
      _ = _ := by ring
  have hCoeff : (3 : K) / Δ = -3 * Δ / 23 := by
    apply (div_eq_iff hne).2
    linear_combination (3 / 23 : K) * hDisc
  rw [hCoeff]
  linear_combination (hs + hbc) / 2

def cubicRootsInPowerBasis (Δ : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 2 * Δ / 23; 0, 1, (9 * Δ / 23 - 1) / 2; 0, 0, 3 / Δ]

/-- The matrix of the same swap on the unscaled power basis. -/
theorem cubic_power_basis_swap {Δ : K} (hDisc : Δ ^ 2 = -23) :
    (!![1, 0, 4 / 3; 0, 1, 3; 0, 0, -1] : Matrix (Fin 3) (Fin 3) K) *
        cubicRootsInPowerBasis Δ =
      cubicRootsInPowerBasis Δ * !![1, 0, 0; 0, 1, -1; 0, 0, -1] := by
  have hne : Δ ≠ 0 := by
    intro hn
    norm_num [hn] at hDisc
  have hCoeff : (3 : K) / Δ = -3 * Δ / 23 := by
    apply (div_eq_iff hne).2
    linear_combination (3 / 23 : K) * hDisc
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [cubicRootsInPowerBasis, Matrix.mul_apply, Fin.sum_univ_three, hCoeff]
  all_goals ring

/-- At three the change from the power basis has a unit determinant
even though the lattices need not have the same generators. -/
theorem cubic_power_polarized_det_sq {Δ η w : K} (hΔ : Δ ^ 2 = -23)
    (hη : η ^ 2 = 3) (hw : w ^ 2 + w + 1 = 0) (T : Matrix (Fin 3) (Fin 3) K)
    (hT : T * cubicRootsInPowerBasis Δ = cubicRootsInPolarizedFrame η w) :
    T.det ^ 2 = 23 := by
  have hne : Δ ≠ 0 := by
    intro hn
    norm_num [hn] at hΔ
  have hPower : (cubicRootsInPowerBasis Δ).det = 3 / Δ := by
    norm_num [cubicRootsInPowerBasis, Matrix.det_fin_three]
  have h := congrArg Matrix.det hT
  rw [Matrix.det_mul, hPower] at h
  have hm : T.det * 3 = (cubicRootsInPolarizedFrame η w).det * Δ := by
    rw [← h]
    field_simp
  have hsq := congrArg (fun z : K ↦ z ^ 2) hm
  simp only [mul_pow, cubic_roots_polarized_det_sq hη hw, hΔ] at hsq
  linear_combination hsq / 9

end PowerBasis

section IntegralOrder

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The scaled eigenvectors are reciprocal, and the cube of either
has integral unit equation over the base. -/
theorem polarized_cubic_unit_equation {η x y : S} (hη : η ^ 2 = 3)
    (hxy : 3 * x * y = 1) (hc : x ^ 3 + y ^ 3 = -1) :
    (η * x) * (η * y) = 1 ∧
      ((η * x) ^ 3) ^ 2 + 3 * η * (η * x) ^ 3 + 1 = 0 := by
  have hm : (η * x) * (η * y) = 1 := by
    calc
      _ = η ^ 2 * x * y := by ring
      _ = 1 := by rw [hη, hxy]
  have hs : (η * x) ^ 3 + (η * y) ^ 3 = -3 * η := by
    rw [mul_pow, mul_pow, ← mul_add, hc]
    rw [pow_succ, hη]
    ring
  have hprod : (η * x) ^ 3 * (η * y) ^ 3 = 1 := by rw [← mul_pow, hm, one_pow]
  exact ⟨hm, by linear_combination ((η * x) ^ 3) * hs - hprod⟩

/-- The scaled theta lattice is the three-coordinate span of an
algebra when the first eigenvector cubes to an integral unit. -/
theorem polarized_span_is_order (u v : S) (ε : Rˣ)
    (huv : u * v = 1) (hu : u ^ 3 = algebraMap R S (ε : R)) :
    ∃ A : Subalgebra R S, ∀ z, z ∈ A ↔
      ∃ a b c : R, z = algebraMap R S a + algebraMap R S b * u + algebraMap R S c * v := by
  have hu2 : u ^ 2 = algebraMap R S (ε : R) * v := by
    rw [← hu]
    calc
      _ = u ^ 2 * (u * v) := by rw [huv, mul_one]
      _ = _ := by ring
  have hv2 : v ^ 2 = algebraMap R S (↑ε⁻¹ : R) * u := by
    have h : algebraMap R S (ε : R) * v ^ 2 = u := by
      rw [← hu]
      calc
        _ = u * (u * v) ^ 2 := by ring
        _ = _ := by rw [huv, one_pow, mul_one]
    calc
      _ = (algebraMap R S (↑ε⁻¹ : R) * algebraMap R S (ε : R)) * v ^ 2 := by
        simp only [← map_mul, Units.inv_mul, map_one, one_mul]
      _ = _ := by rw [mul_assoc, h]
  let A : Subalgebra R S :=
    { carrier := {z | ∃ a b c : R, z =
        algebraMap R S a + algebraMap R S b * u + algebraMap R S c * v}
      add_mem' := by
        rintro _ _ ⟨a, b, c, rfl⟩ ⟨d, e, f, rfl⟩
        refine ⟨a + d, b + e, c + f, ?_⟩
        simp only [map_add]
        ring
      mul_mem' := by
        rintro _ _ ⟨a, b, c, rfl⟩ ⟨d, e, f, rfl⟩
        refine ⟨a * d + b * f + c * e,
          a * e + b * d + c * f * (↑ε⁻¹ : R),
          a * f + c * d + b * e * (ε : R), ?_⟩
        simp only [map_add, map_mul]
        linear_combination
          (algebraMap R S b * algebraMap R S f + algebraMap R S c * algebraMap R S e) * huv +
          (algebraMap R S b * algebraMap R S e) * hu2 +
          (algebraMap R S c * algebraMap R S f) * hv2
      algebraMap_mem' := by
        intro a
        exact ⟨a, 0, 0, by simp⟩ }
  exact ⟨A, fun _ ↦ Iff.rfl⟩

/-- A level divisible by three clears the generators of the
original power basis in the order of the polarized lattice. -/
theorem polarized_order_contains_tripled_powers (A : Subalgebra R S)
    {η u v a : S} (hη : η ^ 2 = 3) (hu : u ∈ A) (hv : v ∈ A) (hScale : η ∈ A)
    (ha : η * a = -u - v) : (3 : S) * a ∈ A ∧ (3 : S) * a ^ 2 ∈ A := by
  have h : η * a ∈ A := by rw [ha]; exact sub_mem (neg_mem hu) hv
  constructor
  · rw [← hη, pow_two, mul_assoc]
    exact mul_mem hScale h
  · rw [← hη, ← mul_pow]
    exact pow_mem h _

private theorem cubic_eigen_orbit_sum_zero (r : S →+* S) {w z : S}
    (hw : w ^ 2 + w + 1 = 0) (hrw : r w = w) (hrz : r z = w * z) :
    z + r z + r (r z) = 0 := by
  have h2 : r (r z) = w ^ 2 * z := by
    rw [hrz, map_mul, hrw, hrz, pow_two, mul_assoc]
  rw [h2, hrz]
  linear_combination z * hw

/-- The trace form of the scaled order is three times the permutation
pairing that exchanges the two reciprocal eigenvectors. -/
theorem polarized_order_trace_orbit (r : S →+* S) {w u v : S}
    (hw : w ^ 2 + w + 1 = 0) (hrw : r w = w)
    (hu : r u = w * u) (hv : r v = w ^ 2 * v) (huv : u * v = 1) :
    let tr := fun z ↦ z + r z + r (r z)
    tr 1 = 3 ∧ tr u = 0 ∧ tr v = 0 ∧ tr (u ^ 2) = 0 ∧
      tr (v ^ 2) = 0 ∧ tr (u * v) = 3 := by
  dsimp only
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have h4 : (w ^ 2) ^ 2 = w := by linear_combination w * h3
  have hw' : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
    rw [h4, add_comm w (w ^ 2), hw]
  have hrw' : r (w ^ 2) = w ^ 2 := by rw [map_pow, hrw]
  have hu2 : r (u ^ 2) = w ^ 2 * u ^ 2 := by rw [map_pow, hu, mul_pow]
  have hv2 : r (v ^ 2) = w * v ^ 2 := by rw [map_pow, hv, mul_pow, h4]
  have hOne : (1 : S) + r 1 + r (r 1) = 3 := by simp; ring
  exact ⟨hOne, cubic_eigen_orbit_sum_zero r hw hrw hu,
    cubic_eigen_orbit_sum_zero r hw' hrw' hv,
    cubic_eigen_orbit_sum_zero r hw' hrw' hu2,
    cubic_eigen_orbit_sum_zero r hw hrw hv2, by rw [huv]; exact hOne⟩

/-- A matrix whose difference from the identity has entries in the
conductor acts on columns in the corresponding order. -/
theorem polarized_order_level_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Subalgebra R S) (M : Matrix ι ι S)
    (hM : ∀ i j, M i j - (1 : Matrix ι ι S) i j ∈ A)
    {x : ι → S} (hx : ∀ i, x i ∈ A) (i : ι) :
    (M *ᵥ x) i ∈ A := by
  have hEntry (j : ι) : M i j ∈ A := by
    have hOne : (1 : Matrix ι ι S) i j ∈ A := by
      rw [Matrix.one_apply]
      split
      · exact A.one_mem
      · exact A.zero_mem
    simpa only [sub_add_cancel] using add_mem (hM i j) hOne
  exact sum_mem fun j _ ↦ mul_mem (hEntry j) (hx j)

end IntegralOrder

section Theta

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The pulled-back product lattice, with the first coordinate in
units of the inverse of the real square root of three. -/
def polarizedCubicLattice (Λ : AddSubgroup V) (η : ℂ) : AddSubgroup (V × V × V) where
  carrier := {z | η • z.1 ∈ Λ ∧ z.2.1 ∈ Λ ∧ z.2.2 ∈ Λ}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx₀, hx₁, hx₂⟩ ⟨hy₀, hy₁, hy₂⟩
    exact ⟨by simpa only [Prod.fst_add, smul_add] using Λ.add_mem hx₀ hy₀,
      Λ.add_mem hx₁ hy₁, Λ.add_mem hx₂ hy₂⟩
  neg_mem' := by
    rintro x ⟨h₀, h₁, h₂⟩
    exact ⟨by simpa only [Prod.fst_neg, smul_neg] using Λ.neg_mem h₀, Λ.neg_mem h₁, Λ.neg_mem h₂⟩

def cubicPhaseSwapCLM : (V × V × V) →L[ℂ] (V × V × V) :=
  (ContinuousLinearMap.fst ℂ V (V × V)).prod
    (((ContinuousLinearMap.snd ℂ V V).comp (ContinuousLinearMap.snd ℂ V (V × V))).prod
      ((ContinuousLinearMap.fst ℂ V V).comp (ContinuousLinearMap.snd ℂ V (V × V))))

theorem cubic_phase_swap_preserves_polarized_lattice (Λ : AddSubgroup V) (η : ℂ)
    {z : V × V × V} (hz : z ∈ polarizedCubicLattice Λ η) :
    cubicPhaseSwapCLM z ∈ polarizedCubicLattice Λ η :=
  ⟨hz.1, hz.2.2, hz.2.1⟩

noncomputable def polarizedCubicTheta (η : ℂ) (F : V → ℂ) (z : V × V × V) : ℂ :=
  F (η • z.1) * F z.2.1 * F z.2.2

theorem polarized_cubic_theta_normalized (η : ℂ) {F : V → ℂ} (hF : F 0 = 1) :
    polarizedCubicTheta η F 0 = 1 := by
  simp [polarizedCubicTheta, hF]

theorem polarized_cubic_theta_differentiable (η : ℂ) {F : V → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (polarizedCubicTheta η F) := by
  exact ((hF.comp (differentiable_fst.const_smul η)).mul
    (hF.comp (differentiable_fst.comp differentiable_snd))).mul
      (hF.comp (differentiable_snd.comp differentiable_snd))

theorem polarized_cubic_theta_swap (η : ℂ) (F : V → ℂ) (z : V × V × V) :
    polarizedCubicTheta η F (cubicPhaseSwapCLM z) = polarizedCubicTheta η F z := by
  change F (η • z.1) * F z.2.2 * F z.2.1 = F (η • z.1) * F z.2.1 * F z.2.2
  ring

private noncomputable def polarizedCubicMultiplier (η : ℂ) (χ : V → ℂ) (l : V × V × V) :=
  χ (η • l.1) * χ l.2.1 * χ l.2.2

/-- The pulled-back product has the same positive Hermitian form
as the earlier three-copy section on its constant coordinate. -/
theorem polarized_cubic_theta_period (Λ : AddSubgroup V) (η : ℂ) (F : V → ℂ)
    (H : V → V → ℂ) (χ : V → ℂ)
    (hH : ∀ x y, H (η • x) (η • y) = 3 * H x y)
    (hF : ∀ l ∈ Λ, ∀ z, F (z + l) =
      χ l * Complex.exp (H l z + H l l / 2) * F z)
    (l : V × V × V) (hl : l ∈ polarizedCubicLattice Λ η) (z : V × V × V) :
    polarizedCubicTheta η F (z + l) = polarizedCubicMultiplier η χ l *
      Complex.exp (cubicThetaBaseForm H l z + cubicThetaBaseForm H l l / 2) *
      polarizedCubicTheta η F z := by
  simp only [polarizedCubicTheta, polarizedCubicMultiplier, cubicThetaBaseForm,
    Prod.fst_add, Prod.snd_add, smul_add]
  rw [hF _ hl.1, hF _ hl.2.1, hF _ hl.2.2, hH, hH]
  rw [show 3 * H l.1 z.1 + H l.2.1 z.2.1 + H l.2.2 z.2.2 +
      (3 * H l.1 l.1 + H l.2.1 l.2.1 + H l.2.2 l.2.2) / 2 =
      (3 * H l.1 z.1 + 3 * H l.1 l.1 / 2) +
        (H l.2.1 z.2.1 + H l.2.1 l.2.1 / 2) + (H l.2.2 z.2.2 + H l.2.2 l.2.2 / 2) by
      ring]
  simp only [Complex.exp_add]
  ring

set_option maxHeartbeats 700000 in
/-- The existing integral shear transports the periods of this
product section, including on the corrected lattice at three. -/
theorem polarized_sheared_theta_period (Λ : AddSubgroup V) (η : ℂ) (F : V → ℂ)
    (H : V → V → ℂ) (χ : V → ℂ)
    (hH : ∀ x y, H (η • x) (η • y) = 3 * H x y)
    (hF : ∀ l ∈ Λ, ∀ z, F (z + l) =
      χ l * Complex.exp (H l z + H l l / 2) * F z)
    (z l : (V × V × V) × (V × V × V))
    (h₁ : l.1 ∈ polarizedCubicLattice Λ η) (h₂ : l.2 ∈ polarizedCubicLattice Λ η) :
    let J : (V × V × V) →L[ℂ] (V × V × V) := cubicPhaseSwapCLM
    let f := polarizedCubicTheta η F
    let form := cubicThetaBaseForm H
    let χ' := polarizedCubicMultiplier η χ
    shearedTheta J f (z + l) = (χ' (l.1 + J l.2) * χ' l.2) *
      Complex.exp (shearedThetaForm J form l z + shearedThetaForm J form l l / 2) *
      shearedTheta J f z := by
  intro J f form χ'
  have hJ : ∀ x ∈ polarizedCubicLattice Λ η, J x ∈ polarizedCubicLattice Λ η := by
    intro x hx
    exact cubic_phase_swap_preserves_polarized_lattice Λ η hx
  have hf : ∀ m ∈ polarizedCubicLattice Λ η, ∀ w, f (w + m) =
      χ' m * Complex.exp (form m w + form m m / 2) * f w :=
    polarized_cubic_theta_period Λ η F H χ hH hF
  exact shearedTheta_period J (polarizedCubicLattice Λ η) f form χ' hJ hf z l h₁ h₂

end Theta

/-- Scaling the constant coordinate gives exactly the contribution
of three copies whenever the partner transports the same scalar. -/
theorem polarized_constant_frobenius {R : Type*} [CommRing R] (φ : R →+* R)
    {η η' : R} (hη : η ^ 2 = 3) (hPartner : η' = φ η) (x y : R) :
    φ (η * x) * (η' * y) = 3 * (φ x * y) := by
  have h : φ η ^ 2 = 3 := by rw [← map_pow, hη, map_ofNat]
  rw [hPartner, map_mul]
  calc
    _ = (φ η) ^ 2 * (φ x * y) := by ring
    _ = _ := by rw [h]

#print axioms cubic_real_scale
#print axioms cubic_roots_polarized_det
#print axioms cubic_roots_polarized_det_sq
#print axioms cubic_roots_polarized_swap
#print axioms cubic_polarized_form
#print axioms cubic_second_root_power_coordinates
#print axioms cubic_power_basis_swap
#print axioms cubic_power_polarized_det_sq
#print axioms polarized_cubic_unit_equation
#print axioms polarized_span_is_order
#print axioms polarized_order_contains_tripled_powers
#print axioms polarized_order_trace_orbit
#print axioms polarized_order_level_action
#print axioms cubic_phase_swap_preserves_polarized_lattice
#print axioms polarized_cubic_theta_normalized
#print axioms polarized_cubic_theta_differentiable
#print axioms polarized_cubic_theta_swap
#print axioms polarized_cubic_theta_period
#print axioms polarized_sheared_theta_period
#print axioms polarized_constant_frobenius

end SuperZetaResearch.LiuComparison
