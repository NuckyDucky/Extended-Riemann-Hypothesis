import Discriminant23PaintedFrobenius
import Mathlib.Tactic.FieldSimp

/-! In the two signed Euler deletion factors of Liu, Section 13, reversing
the sign exchanges a marked class element with its inverse. Together the
readings detect the identity among cubic phases. -/

namespace FieldTarget

section Field

variable {K : Type*} [Field K]

def pairedEulerDeletion (r a d : K) : K :=
  (1 - r * a⁻¹ * d) * (1 - r * a * d⁻¹)

theorem pairedEulerDeletion_reverse (r a d : K) :
    pairedEulerDeletion r a⁻¹ d = pairedEulerDeletion r a d⁻¹ := by
  simp only [pairedEulerDeletion, inv_inv]
  ring

private theorem pairedEulerDeletion_sub_identity {r a d : K} (ha : a ≠ 0) (hd : d ≠ 0) :
    pairedEulerDeletion r a d - pairedEulerDeletion r a 1 =
      r * (d - 1) * (a * d⁻¹ - a⁻¹) := by
  simp only [pairedEulerDeletion, inv_one, mul_one]
  field_simp [ha, hd]
  ring

/-- Both signs agree with their identity-phase reference exactly in the
identity phase. This uses the individual readings, including in residue
characteristic two. -/
theorem pairedEulerDeletion_matches_iff {r a d : K} (hr : r ≠ 0) (ha : a ≠ 0)
    (hd : d ^ 3 = 1) :
    (pairedEulerDeletion r a d = pairedEulerDeletion r a 1 ∧
      pairedEulerDeletion r a d⁻¹ = pairedEulerDeletion r a 1) ↔ d = 1 := by
  constructor
  · rintro ⟨hForward, hReverse⟩
    by_contra hne
    have hd₀ : d ≠ 0 := fun hz ↦ by simp [hz] at hd
    have hinv : d⁻¹ ≠ 1 := by simpa using hne
    have hFactor {z : K} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1)
        (h : pairedEulerDeletion r a z = pairedEulerDeletion r a 1) : a * z⁻¹ = a⁻¹ := by
      rw [← sub_eq_zero, pairedEulerDeletion_sub_identity ha hz₀] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
        (mul_ne_zero hr (sub_ne_zero.mpr hz₁)))
    have h₁ := hFactor hd₀ hne hForward
    have h₂ := hFactor (inv_ne_zero hd₀) hinv hReverse
    rw [inv_inv] at h₂
    have he := mul_left_cancel₀ ha (h₁.trans h₂.symm)
    have hd₂ : d ^ 2 = 1 := by
      rw [pow_two]
      calc
        d * d = d⁻¹ * d := congrArg (· * d) he.symm
        _ = 1 := inv_mul_cancel₀ hd₀
    apply hne
    rwa [show 3 = 2 + 1 by rfl, pow_succ, hd₂, one_mul] at hd
  · rintro rfl
    simp

/-- The two deletion gaps recover the signed cubic trace with denominator
four times the square of the cutoff factor. -/
theorem pairedEulerDeletion_trace {K : Type*} [Field K] {r a d : K}
    (ha : a ≠ 0) (hd : d ^ 3 = 1) :
    let forward := pairedEulerDeletion r a d - pairedEulerDeletion r a 1
    let reverse := pairedEulerDeletion r a d⁻¹ - pairedEulerDeletion r a 1
    4 * r ^ 2 * (2 - (d + d⁻¹)) =
      (forward - reverse) ^ 2 + r * (a + a⁻¹) * (forward + reverse) := by
  have hd₀ : d ≠ 0 := fun hz ↦ by simp [hz] at hd
  have hInv : d ^ 2 = d⁻¹ := by
    calc
      d ^ 2 = d ^ 2 * (d * d⁻¹) := by simp [hd₀]
      _ = d ^ 3 * d⁻¹ := by ring
      _ = d⁻¹ := by rw [hd, one_mul]
  have hSq : (d - d⁻¹) ^ 2 = d + d⁻¹ - 2 := by
    rw [← hInv]
    linear_combination (d - 2) * hd
  dsimp only
  set f := pairedEulerDeletion r a d - pairedEulerDeletion r a 1 with hf
  set b := pairedEulerDeletion r a d⁻¹ - pairedEulerDeletion r a 1 with hb
  have hAdd : f + b = r * (a + a⁻¹) * (2 - (d + d⁻¹)) := by
    rw [hf, hb, pairedEulerDeletion_sub_identity ha hd₀,
      pairedEulerDeletion_sub_identity ha (inv_ne_zero hd₀), inv_inv]
    linear_combination (2 * r * a) * (mul_inv_cancel₀ hd₀)
  have hSub : f - b = r * (a - a⁻¹) * (d - d⁻¹) := by
    rw [hf, hb, pairedEulerDeletion_sub_identity ha hd₀,
      pairedEulerDeletion_sub_identity ha (inv_ne_zero hd₀), inv_inv]
    ring
  rw [hAdd, hSub, mul_pow, mul_pow, hSq]
  linear_combination (-4 * r ^ 2 * (2 - (d + d⁻¹))) * (mul_inv_cancel₀ ha)

end Field

/-- The two ordered quaternion probes retain the separate signed gaps. -/
theorem pairedEulerDeletion_paint_zero_iff {r a d : ℂ} (hr : r ≠ 0) (ha : a ≠ 0)
    (hd : d ^ 3 = 1) :
    readPaint (packPaint (pairedEulerDeletion r a d - pairedEulerDeletion r a 1)
      (pairedEulerDeletion r a d⁻¹ - pairedEulerDeletion r a 1)) = (0, 0) ↔ d = 1 := by
  simpa only [readPaint_pack, Prod.mk.injEq, sub_eq_zero] using
    (pairedEulerDeletion_matches_iff hr ha hd)

local instance : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩

theorem pairedEulerDeletion_example_mod13 :
    (3 : ZMod 13) ^ 3 = 1 ∧ pairedEulerDeletion (1 : ZMod 13) 4 1 = 1 ∧
      pairedEulerDeletion (1 : ZMod 13) 4 3 = 1 ∧
      pairedEulerDeletion (1 : ZMod 13) 4 (3 : ZMod 13)⁻¹ = 4 := by
  decide +kernel

#print axioms pairedEulerDeletion_trace
#print axioms pairedEulerDeletion_reverse
#print axioms pairedEulerDeletion_matches_iff
#print axioms pairedEulerDeletion_paint_zero_iff
#print axioms pairedEulerDeletion_example_mod13

end FieldTarget
