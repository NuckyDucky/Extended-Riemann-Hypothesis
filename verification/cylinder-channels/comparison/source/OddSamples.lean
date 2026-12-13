import OddScale
import SuperZeta.Spectrum

/-!
# Odd samples of the reference spectrum

The input is the precise tuple in the OpenAI Hoffman basis statement.
The implication is separate from the proof of that input.
-/
namespace SuperZeta.OddScale

noncomputable section
open Set
local notation "Qbar" => algebraicClosure ℚ ℂ

def arg (n : ℕ) : ℂ := ((2*n+3 : ℕ) : ℂ)/2

theorem double_arg (n : ℕ) : 2 * arg n = ((2*n+3 : ℕ) : ℂ) := by
  unfold arg
  ring

def source : Option ℕ → ℂ
  | none => Real.pi
  | some n => riemannZeta (2*n+3)

def multiplier : Option ℕ → ℂ
  | none => 1
  | some n => Spectrum.riemannFactor (arg n)

theorem factor (n : ℕ) :
    multiplier (some n) =
    2 * ((Real.pi : ℂ) ^ (2*n+3 : ℕ))⁻¹ * ((2 : ℂ) ^ (2*n+3 : ℕ) - 1) := by
  rw [multiplier, Spectrum.riemannFactor,double_arg,Complex.cpow_neg,
    Complex.cpow_natCast,Complex.cpow_natCast]

theorem multiplier_mem (i : Option ℕ) :
    multiplier i ∈ IntermediateField.adjoin Qbar (source '' {none}) := by
  let K := IntermediateField.adjoin Qbar (source '' {none})
  have hp : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin _ _ ⟨none,rfl,rfl⟩
  have h2 : (2:ℂ) ∈ K := by simp
  cases i with
  | none => exact K.one_mem
  | some n =>
    rw [factor]
    exact K.mul_mem (K.mul_mem h2 (K.inv_mem (K.pow_mem hp (2*n+3 : ℕ))))
      (K.sub_mem (K.pow_mem h2 (2*n+3 : ℕ)) K.one_mem)

theorem multiplier_ne (i : Option ℕ) : multiplier i ≠ 0 := by
  cases i with
  | none => exact one_ne_zero
  | some n =>
    apply Spectrum.riemannFactor_ne_zero
    simp [arg,Complex.div_ofNat_re]
    positivity

/-- Algebraic independence after normalizing by the powers of π in the
reference spectrum at the odd half-integers. Retain π as a coordinate. -/
theorem normalized (h : AlgebraicIndependent Qbar (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2*n+3))) :
    AlgebraicIndependent Qbar (fun i => multiplier i * source i) := by
  have hx : AlgebraicIndependent Qbar source := by
    convert h using 1
    funext i
    cases i <;> rfl
  exact rescale source multiplier {none} hx
    (fun i hi => by rw [Set.mem_singleton_iff.mp hi]; rfl) multiplier_mem multiplier_ne

end
end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.double_arg
#print axioms SuperZeta.OddScale.factor
#print axioms SuperZeta.OddScale.multiplier_mem
#print axioms SuperZeta.OddScale.multiplier_ne
#print axioms SuperZeta.OddScale.normalized
