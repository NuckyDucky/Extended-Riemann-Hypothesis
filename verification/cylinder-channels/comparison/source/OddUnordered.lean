import OddShape
import Mathlib.Logic.Equiv.Nat

/-!
# No pairing, ordering or common complex scale is needed

I receive the complete nonreal squared spectrum in any enumeration.
The common complex multiplier is unknown. Two absolutely convergent
moments determine the real Dottie root and then that multiplier.
-/
namespace SuperZeta.Moments
open UnitSpectrum Spectrum Filter Topology Finset
noncomputable section

def Observations (w : ℕ → ℂ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ ∃ e : ℕ ≃ (ℕ ⊕ ℕ), ∀ j, w j = c * squaredRoot (.inr (e j))

def readRoot (a b : ℂ) : ℝ := decode (b/a^2).re
def readScale (a b : ℂ) : ℂ := (2 - ((readRoot a b:ℂ)^2)⁻¹) / a

theorem observations_exist (c : ℂ) (hc : c ≠ 0) : ∃ w, Observations w c :=
  ⟨fun j => c * squaredRoot (.inr (Equiv.natSumNatEquivNat.symm j)),hc,Equiv.natSumNatEquivNat.symm,
    fun _ => rfl⟩

private theorem omit_one (f : Unit ⊕ (ℕ ⊕ ℕ) → ℂ) {a : ℂ} (h : HasSum f a) :
    HasSum (f ∘ Sum.inr) (a - f (.inl ())) := by
  have hp := h.summable.comp_injective Sum.inr_injective
  have he := HasSum.sum (f:=f) (hasSum_unique (f ∘ Sum.inl)) hp.hasSum
  rw [← he.unique h]
  simp only [Function.comp_apply,add_sub_cancel_left]
  exact hp.hasSum

theorem off_real (n : ℕ) :
    HasSum (fun j : ℕ ⊕ ℕ => (squaredRoot (.inr j))⁻¹^(n+1))
      ((traceCoeff 1 n:ℂ) - ((dottie:ℂ)^2)⁻¹^(n+1)) := by
  rw [← Complex.ofReal_pow]
  exact omit_one _ (trace_moment n)

theorem measured {w : ℕ → ℂ} {c : ℂ} (h : Observations w c) :
    HasSum (fun j => (w j)⁻¹) ((first:ℂ)/c) ∧
    HasSum (fun j => (w j)⁻¹^2) ((second:ℂ)/c^2) := by
  obtain ⟨_,e,hw⟩ := h
  have h₁ : HasSum (fun j : ℕ ⊕ ℕ => (squaredRoot (.inr j))⁻¹) (first:ℂ) := by
    simpa only [first,first_four_unit_coupling_traces.1,Nat.zero_add,pow_one,
      Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat,
      Rat.cast_ofNat] using off_real 0
  have h₂ : HasSum (fun j : ℕ ⊕ ℕ => (squaredRoot (.inr j))⁻¹^2) (second:ℂ) := by
    have ht := off_real 1
    rw [first_four_unit_coupling_traces.2.1,show (1:ℕ)+1=2 by decide,inv_pow ((dottie:ℂ)^2),
      ← pow_mul] at ht
    unfold second
    push_cast at ht ⊢
    exact ht
  constructor
  · apply ((e.hasSum_iff.mpr h₁).div_const c).congr_fun
    intro j
    simp [hw,div_eq_mul_inv,mul_comm]
  · apply ((e.hasSum_iff.mpr h₂).div_const (c^2)).congr_fun
    intro j
    simp [hw,div_eq_mul_inv,mul_comm,mul_pow]

theorem cancel_scale {c : ℂ} (hc : c ≠ 0) :
    ((second:ℂ)/c^2) / ((first:ℂ)/c)^2 = (shape:ℂ) := by
  have hf := Complex.ofReal_ne_zero.mpr first_range.1.ne'
  unfold shape
  push_cast
  field_simp

theorem read_exact {c : ℂ} (hc : c ≠ 0) :
    readRoot (first/c) (second/c^2) = dottie ∧ readScale (first/c) (second/c^2) = c := by
  have hf := Complex.ofReal_ne_zero.mpr first_range.1.ne'
  have h : readRoot (first/c) (second/c^2) = dottie := by
    rw [readRoot,cancel_scale hc,Complex.ofReal_re,shape_decode]
  refine ⟨h,?_⟩
  rw [readScale,h,show (2:ℂ) - ((dottie:ℂ)^2)⁻¹ = (first:ℂ) by simp [first]]
  field_simp

theorem unordered_recovery {w : ℕ → ℂ} {c : ℂ} (h : Observations w c) :
    let a := ∑' j, (w j)⁻¹
    let b := ∑' j, (w j)⁻¹^2
    readRoot a b = dottie ∧ readScale a b = c := by
  dsimp only
  rw [(measured h).1.tsum_eq,(measured h).2.tsum_eq]
  exact read_exact h.1

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.observations_exist
#print axioms SuperZeta.Moments.off_real
#print axioms SuperZeta.Moments.measured
#print axioms SuperZeta.Moments.cancel_scale
#print axioms SuperZeta.Moments.read_exact
#print axioms SuperZeta.Moments.unordered_recovery
