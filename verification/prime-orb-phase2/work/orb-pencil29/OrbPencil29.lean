import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
The two by two pencil argument in the Phase II review.
A singular linear combination of the first two matrices makes contraction
in the opposite family factor through left and right multiplication.
An identity output forces those multipliers to be cancellable.
-/
noncomputable section
namespace PrimeOrb.Assist.Pencil
open Matrix
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1600000

theorem pencil (A B : M) (hb : B.det ≠ 0) : ∃ z : ℂ, (A + z • B).det = 0 := by
  let m := A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (m^2 - 4*B.det*A.det) (n := 2) (by decide)
  let z := (s-m)/(2*B.det)
  refine ⟨z, ?_⟩
  have hq : B.det * z^2 + m*z + A.det = 0 := by
    unfold z
    field_simp
    linear_combination hs
  rw [← hq]
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, m]
  ring

/-- Includes the zero matrix. -/
theorem factor (X : M) (hx : X.det = 0) :
    ∃ p q : Fin 2 → ℂ, ∀ i j, X i j = p i * q j := by
  by_cases h : ∃ i j, X i j ≠ 0
  · obtain ⟨a,b,hab⟩ := h
    refine ⟨fun i => X i b, fun j => X a j / X a b, fun i j => ?_⟩
    rw [← mul_div_assoc, eq_div_iff hab]
    rw [det_fin_two] at hx
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one] at * <;>
      first | ring1 | linear_combination hx | linear_combination -hx
  · push Not at h
    exact ⟨0,0,fun i j => by simp [h]⟩

theorem compress (X : M) (hx : X.det = 0) (B D : Fin 2 → M) :
    ∃ F G : M, ∀ (Y : M) (b d : Fin 2),
      (F * Y * G) b d = (X * B b * Y * D d).trace := by
  obtain ⟨p,q,h⟩ := factor X hx
  refine ⟨Matrix.of fun b s => ∑ i, q i * B b i s,
          Matrix.of fun j d => ∑ t, D d j t * p t, ?_⟩
  intro Y b d
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, h, Fin.sum_univ_two]
  ring

theorem cancel (F G Y Z : M) (z : ℂ) (hy : F * Y * G = 1)
    (hz : F * Z * G = z • (1 : M)) : Z = z • Y := by
  have a : (Y * G) * F = 1 := mul_eq_one_comm.mp (by rwa [← mul_assoc])
  have b : G * (F * Y) = 1 := mul_eq_one_comm.mp hy
  have e : F * Z * G = F * (z • Y) * G := by
    rw [mul_smul_comm, smul_mul_assoc, hy, hz]
  calc
    Z = ((Y * G) * F) * Z * (G * (F * Y)) := by rw [a,b,one_mul,mul_one]
    _ = (Y * G) * (F * Z * G) * (F * Y) := by simp only [mul_assoc]
    _ = ((Y * G) * F) * (z • Y) * (G * (F * Y)) := by rw [e]; simp only [mul_assoc]
    _ = z • Y := by rw [a,b,one_mul,mul_one]

theorem impossible (A B C D : Fin 2 → M)
    (h : ∀ a b c d : Fin 2, (A a * B b * C c * D d).trace =
      if a = c ∧ b = d then (1:ℂ) else 0) : False := by
  have no (i j : Fin 2) (hij : i ≠ j) (z : ℂ) (hz : (A i + z • A j).det = 0) : False := by
    obtain ⟨F,G,e⟩ := compress _ hz B D
    have y : F * C i * G = 1 := by
      ext b d
      rw [e]
      simp only [add_mul, smul_mul_assoc, trace_add, trace_smul, h, Matrix.one_apply]
      simp [hij.symm]
    have t : F * C j * G = z • (1 : M) := by
      ext b d
      rw [e]
      simp only [add_mul, smul_mul_assoc, trace_add, trace_smul, h, Matrix.one_apply, Matrix.smul_apply]
      by_cases he : b = d <;> simp [hij, he]
    have hc := cancel F G (C i) (C j) z y t
    have r := h j 0 j 0
    rw [hc, mul_smul_comm, smul_mul_assoc, trace_smul, h] at r
    simp [hij.symm] at r
  by_cases h1 : (A 1).det = 0
  · exact no 1 0 (by decide) 0 (by simpa using h1)
  obtain ⟨z,hz⟩ := pencil (A 0) (A 1) h1
  exact no 0 1 (by decide) z hz

#print axioms pencil
#print axioms factor
#print axioms compress
#print axioms cancel
#print axioms impossible
end PrimeOrb.Assist.Pencil
