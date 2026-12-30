import GreenQuatGuardPair

/-!
# Repainting the cylinder: the nilpotent part is the turn

The prime cylinder's quaternion paint is a choice at each prime. In the Lean path, the place choice
is `Classical.choice` (`PrimeHornOrderedPath.chooseSexticPlaces`). Nick: "we can assign any quaternion
paint structure to any prime, including some error w^n = 0". This file records what such repainting
does and does not change.

* `dmul`, `gauge_first_order`: on dual quaternions (ε² = 0), repainting a reading q by 1 + εX gives
  q + ε(Xq − qX), exactly, and 1 − εX is the inverse.
* `gauge_pure`: for pure readings the ε-part is 2·(X × q). **The nilpotent part of a repainting is
  the turn** (the cross product of `QuaternionJoin`).
* `invariant_pure_iff`: a pure reading whose ε-part vanishes for every X is 0. Only the scalar part of
  a reading survives independent infinitesimal repainting at its prime.
* `global_gauge_dist`: one common repainting u(·)u⁻¹ of all primes preserves every distance
  ‖x − y‖², so the Euclidean four-point geometry (gap √2 − 1 at the corners) survives it.
* `zero_pair_gap`: if any two of four points are at distance 0 in a pseudometric, the gap is ≤ 0.
  Points read only through conjugacy classes coincide on a conjugate pair; S₃ has 3 classes, so any
  four S₃ elements contain such a pair (`pigeonhole_S3`).

No OpenAI definitions. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.GaugeTurn
open Quaternion

/-! ## Dual quaternions, written as pairs (a, b) = a + εb with ε² = 0 and ε central -/

def dmul (x y : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

theorem dmul_assoc (x y z : ℍ[ℝ] × ℍ[ℝ]) : dmul (dmul x y) z = dmul x (dmul y z) := by
  simp only [dmul, Prod.mk.injEq]
  constructor
  · rw [mul_assoc]
  · noncomm_ring

theorem gauge_inverse (X : ℍ[ℝ]) : dmul (1, X) (1, -X) = (1, 0) := by
  simp [dmul]

/-- Repainting one reading by 1 + εX, exactly (ε² = 0 kills all higher terms). -/
theorem gauge_first_order (X q : ℍ[ℝ]) :
    dmul (dmul (1, X) (q, 0)) (1, -X) = (q, X * q - q * X) := by
  simp only [dmul, Prod.mk.injEq, one_mul, mul_one, mul_zero, zero_add]
  refine ⟨trivial, ?_⟩
  noncomm_ring

/-- The ε-part for pure readings: 2 × (cross product), i.e. the turn. -/
theorem gauge_pure (a b c x y z : ℝ) :
    (dmul (dmul (1, (⟨0, a, b, c⟩ : ℍ[ℝ])) (⟨0, x, y, z⟩, 0)) (1, -⟨0, a, b, c⟩)).2 =
      ⟨0, 2 * (b * z - c * y), 2 * (c * x - a * z), 2 * (a * y - b * x)⟩ := by
  rw [gauge_first_order]
  ext <;> simp <;> ring

/-- A pure reading that no infinitesimal repainting moves is zero. -/
theorem invariant_pure_iff (x y z : ℝ) :
    (∀ a b c : ℝ, (dmul (dmul (1, (⟨0, a, b, c⟩ : ℍ[ℝ])) (⟨0, x, y, z⟩, 0)) (1, -⟨0, a, b, c⟩)).2 = 0)
      ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro h
    have h1 := h 1 0 0
    have h2 := h 0 1 0
    rw [gauge_pure] at h1 h2
    have e1 := congrArg (fun q : ℍ[ℝ] => q.imJ) h1
    have e2 := congrArg (fun q : ℍ[ℝ] => q.imK) h1
    have e3 := congrArg (fun q : ℍ[ℝ] => q.imK) h2
    simp at e1 e2 e3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ a b c
    rw [gauge_pure]; ext <;> simp

/-- A common repainting of all primes keeps every distance. -/
theorem global_gauge_dist (u x y : ℍ[ℝ]) (hu : u ≠ 0) :
    normSq (u * x * u⁻¹ - u * y * u⁻¹) = normSq (x - y) := by
  have hn : normSq u ≠ 0 := (normSq_eq_zero.not).mpr hu
  rw [← sub_mul, ← mul_sub, map_mul, map_mul, map_inv₀]
  field_simp

/-! ## Four points with a coincident pair -/

def gap (d : Fin 4 → Fin 4 → ℝ) : ℝ := d 0 2 + d 1 3 - max (d 0 1 + d 2 3) (d 0 3 + d 1 2)

structure Pseudo (d : Fin 4 → Fin 4 → ℝ) : Prop where
  symm : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i k ≤ d i j + d j k

theorem zero_pair_gap {d : Fin 4 → Fin 4 → ℝ} (hd : Pseudo d) {i j : Fin 4} (hij : i ≠ j)
    (h0 : d i j = 0) : gap d ≤ 0 := by
  have t := hd.tri
  have s := hd.symm
  unfold gap
  have s01 := s 0 1; have s02 := s 0 2; have s03 := s 0 3
  have s12 := s 1 2; have s13 := s 1 3; have s23 := s 2 3
  fin_cases i <;> fin_cases j <;> simp at hij h0 <;>
  · first
    | (have := t 0 1 2; have := t 1 0 3; have := t 0 1 3; have := t 1 0 2
       have := t 2 0 1; have := t 3 0 1; have := t 0 2 3; have := t 2 0 3
       have := t 0 3 2; have := t 3 0 2; have := t 1 2 3; have := t 2 1 3
       have := t 1 3 2; have := t 3 1 2; have := t 0 2 1; have := t 0 3 1
       have := t 1 2 0; have := t 1 3 0; have := t 2 3 0; have := t 2 3 1
       have := t 3 2 0; have := t 3 2 1; have := t 2 1 0; have := t 3 1 0
       simp only [sub_nonpos]
       rcases le_total (d 0 1 + d 2 3) (d 0 3 + d 1 2) with hm | hm
       · rw [max_eq_right hm]; linarith
       · rw [max_eq_left hm]; linarith)

/-- Four elements of S₃ always contain a conjugate pair (3 classes). -/
theorem pigeonhole_S3 (cls : Fin 4 → Fin 3) : ∃ i j : Fin 4, i ≠ j ∧ cls i = cls j := by
  by_contra h
  push_neg at h
  have : Function.Injective cls := fun i j hij => by
    by_contra hne; exact h i j hne hij
  have := Fintype.card_le_of_injective cls this
  simp at this

/-- **Class readings of four S₃ elements give no strict gap.** Any pseudometric that reads elements only
through their conjugacy class (conjugate ⇒ distance 0) has gap ≤ 0 on every four elements. -/
theorem class_reading_gap {d : Fin 4 → Fin 4 → ℝ} (hd : Pseudo d) (cls : Fin 4 → Fin 3)
    (hcls : ∀ i j, cls i = cls j → d i j = 0) : gap d ≤ 0 := by
  obtain ⟨i, j, hij, hc⟩ := pigeonhole_S3 cls
  exact zero_pair_gap hd hij (hcls i j hc)

end ClassChebotarev.GaugeTurn
end

#print axioms ClassChebotarev.GaugeTurn.dmul_assoc
#print axioms ClassChebotarev.GaugeTurn.gauge_first_order
#print axioms ClassChebotarev.GaugeTurn.gauge_pure
#print axioms ClassChebotarev.GaugeTurn.invariant_pure_iff
#print axioms ClassChebotarev.GaugeTurn.global_gauge_dist
#print axioms ClassChebotarev.GaugeTurn.zero_pair_gap
#print axioms ClassChebotarev.GaugeTurn.class_reading_gap
