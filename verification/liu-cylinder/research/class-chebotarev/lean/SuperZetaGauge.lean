import GreenQuatGuardPair

/-!
# The Super Zeta readout records the axis; the Dottie turn is its residual gauge

Super Zeta paper, Lemma `lem:paint` (`SuperZeta/QuarterLine/QuarticTurn.lean`): the painted reading
Q_η = a + (b + η)j has ordered readout D(Q) = jQk − kQj = 2iā, which does not depend on the ink η.
The ink is the per-point paint freedom Nick described ("we can assign any quaternion paint structure
to any prime"). This file shows what else D ignores and what it sees.

* `readout_eq`: D⟨q₀,q₁,q₂,q₃⟩ = ⟨2q₁, 2q₀, 0, 0⟩. D keeps the complex slot span(1, i) and drops span(j, k).
* `readout_ink`: D(Q + ⟨0,0,c,c'⟩) = D(Q). This is the paper's ink independence, for ink in either j or k.
* `readout_turn`: for a pure generator X, D([X, Q]) = ⟨4(x₂q₃ − x₃q₂), 0, 0, 0⟩.
* `readout_turn_iff`: **D is blind to the infinitesimal repainting by X for every reading iff X turns
  about the recorded axis i** (x₂ = x₃ = 0). With `GaugeTurn.gauge_first_order` (the ε-part of
  repainting is [X, Q]), the recorded axis is exactly the stabilizer of the readout.
* `readout_rotation`: the finite turns u = cos θ + i sin θ leave D unchanged: D(u Q ū) = D(Q).
* `dottie_return_unit`: the Dottie fold parameter L* = i e^{−sin d} (paper, Theorem `thm:fold`) lies on
  the same axis. Its return e^{L* Q} at a real coordinate has modulus 1, so it is the turn
  cos θ + i sin θ with θ = e^{−sin d} Q.
* `dottie_turn_readout`: the Dottie turn therefore leaves the Super Zeta readout unchanged.

Combined with `GaugeTurn` and `FourPointGap.corner_gap`:
* independent per-prime repainting leaves class readings, which give no gap;
* the readout's gauge is U(1) about i, and it reads a complex number a;
* complex readings carry planar Euclidean geometry, where strict gaps exist (corner gap √2 − 1);
* the marked Dottie height T_D = 2π/Δ is the first full turn of that U(1) phase.

No OpenAI definitions. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.SuperZetaGauge
open Quaternion

def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The Super Zeta ordered readout. -/
def D (Q : ℍ[ℝ]) : ℍ[ℝ] := qj * Q * qk - qk * Q * qj

theorem readout_eq (q₀ q₁ q₂ q₃ : ℝ) : D ⟨q₀, q₁, q₂, q₃⟩ = ⟨2 * q₁, 2 * q₀, 0, 0⟩ := by
  ext <;> simp [D, qj, qk] <;> ring

theorem readout_ink (q₀ q₁ q₂ q₃ c c' : ℝ) :
    D (⟨q₀, q₁, q₂, q₃⟩ + ⟨0, 0, c, c'⟩) = D ⟨q₀, q₁, q₂, q₃⟩ := by
  have : (⟨q₀, q₁, q₂, q₃⟩ + ⟨0, 0, c, c'⟩ : ℍ[ℝ]) = ⟨q₀, q₁, q₂ + c, q₃ + c'⟩ := by
    ext <;> simp
  rw [this, readout_eq, readout_eq]

theorem readout_turn (x₁ x₂ x₃ q₀ q₁ q₂ q₃ : ℝ) :
    D ((⟨0, x₁, x₂, x₃⟩ : ℍ[ℝ]) * ⟨q₀, q₁, q₂, q₃⟩ - ⟨q₀, q₁, q₂, q₃⟩ * ⟨0, x₁, x₂, x₃⟩) =
      ⟨4 * (x₂ * q₃ - x₃ * q₂), 0, 0, 0⟩ := by
  ext <;> simp [D, qj, qk] <;> ring

theorem readout_turn_iff (x₁ x₂ x₃ : ℝ) :
    (∀ q₀ q₁ q₂ q₃ : ℝ,
      D ((⟨0, x₁, x₂, x₃⟩ : ℍ[ℝ]) * ⟨q₀, q₁, q₂, q₃⟩ - ⟨q₀, q₁, q₂, q₃⟩ * ⟨0, x₁, x₂, x₃⟩) = 0)
      ↔ x₂ = 0 ∧ x₃ = 0 := by
  constructor
  · intro h
    have h1 := h 0 0 1 0
    have h2 := h 0 0 0 1
    rw [readout_turn] at h1 h2
    have e1 := congrArg (fun q : ℍ[ℝ] => q.re) h1
    have e2 := congrArg (fun q : ℍ[ℝ] => q.re) h2
    simp at e1 e2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩ q₀ q₁ q₂ q₃
    rw [readout_turn]; ext <;> simp

theorem readout_rotation (c s q₀ q₁ q₂ q₃ : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    D ((⟨c, s, 0, 0⟩ : ℍ[ℝ]) * ⟨q₀, q₁, q₂, q₃⟩ * ⟨c, -s, 0, 0⟩) = D ⟨q₀, q₁, q₂, q₃⟩ := by
  have hrot : (⟨c, s, 0, 0⟩ : ℍ[ℝ]) * ⟨q₀, q₁, q₂, q₃⟩ * ⟨c, -s, 0, 0⟩ =
      ⟨q₀ * (c ^ 2 + s ^ 2), q₁ * (c ^ 2 + s ^ 2),
        q₂ * (c ^ 2 - s ^ 2) - 2 * c * s * q₃, q₃ * (c ^ 2 - s ^ 2) + 2 * c * s * q₂⟩ := by
    ext <;> simp <;> ring
  rw [hrot, readout_eq, readout_eq, h, mul_one, mul_one]

/-- The Dottie return at a real coordinate is a unit turn. -/
theorem dottie_return_unit (d Q : ℝ) :
    ‖Complex.exp (Complex.I * (Real.exp (-Real.sin d) : ℂ) * Q)‖ = 1 := by
  have : Complex.I * (Real.exp (-Real.sin d) : ℂ) * Q = ((Real.exp (-Real.sin d) * Q : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- The Dottie turn cos θ + i sin θ, with θ = e^{−sin d}·Q, leaves the Super Zeta readout unchanged. -/
theorem dottie_turn_readout (d Q q₀ q₁ q₂ q₃ : ℝ) :
    let θ := Real.exp (-Real.sin d) * Q
    D ((⟨Real.cos θ, Real.sin θ, 0, 0⟩ : ℍ[ℝ]) * ⟨q₀, q₁, q₂, q₃⟩ * ⟨Real.cos θ, -Real.sin θ, 0, 0⟩)
      = D ⟨q₀, q₁, q₂, q₃⟩ :=
  readout_rotation _ _ _ _ _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)

/-- The Dottie turn as a complex number is the return e^{L* Q}. -/
theorem dottie_turn_is_return (d Q : ℝ) :
    Complex.exp (Complex.I * (Real.exp (-Real.sin d) : ℂ) * Q) =
      Real.cos (Real.exp (-Real.sin d) * Q) + Real.sin (Real.exp (-Real.sin d) * Q) * Complex.I := by
  have : Complex.I * (Real.exp (-Real.sin d) : ℂ) * Q = ((Real.exp (-Real.sin d) * Q : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

end ClassChebotarev.SuperZetaGauge
end

#print axioms ClassChebotarev.SuperZetaGauge.readout_eq
#print axioms ClassChebotarev.SuperZetaGauge.readout_ink
#print axioms ClassChebotarev.SuperZetaGauge.readout_turn
#print axioms ClassChebotarev.SuperZetaGauge.readout_turn_iff
#print axioms ClassChebotarev.SuperZetaGauge.readout_rotation
#print axioms ClassChebotarev.SuperZetaGauge.dottie_return_unit
#print axioms ClassChebotarev.SuperZetaGauge.dottie_turn_readout
#print axioms ClassChebotarev.SuperZetaGauge.dottie_turn_is_return
