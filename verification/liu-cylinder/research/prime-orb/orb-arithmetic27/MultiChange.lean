import OrbVariablePeak
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Variation

/-! ## Different directions for the fee and the common shift

Adapts OpenAI math Activation/Gain/Variation, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Simultaneous
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

open private differentiable deriv_le deriv_cost derivative_mono cost_le_peak_mul from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Variation

variable {ι : Type} [Finite ι] {Ω : Set (ι → ℝ)}
  {B : (ι → ℝ) → ℝ} {C : (ι → ℝ) → ℝ → ℝ} {V : Type}
  {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}

lemma compare
    (hD : HasFDerivAt B D x)
    {fee : ι → ℝ} {U M : ℝ}
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M)
    {a : V → ι → ℝ}
    (hPF : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * B (x - c • fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    D (∑ v ∈ s, w v • a v) ≤ M * D fee + U := by
  have hf₁ := (deriv_cost hD fee).const_mul M
  have hf₂ : HasDerivAt (fun t : ℝ => ∑ v ∈ s, w v * B (x - t • a v) + t * U)
      (∑ v ∈ s, w v * (-D (a v)) + 1 * U) 0 := by
    refine HasDerivAt.add ?_ ((hasDerivAt_id' _).mul_const U)
    exact HasDerivAt.fun_sum fun v _ => (deriv_cost hD (a v)).const_mul _
  have hd := deriv_le hf₁ hf₂ (by simp [← Finset.sum_mul, hw]) hPF
  simp_rw [mul_neg, Finset.sum_neg_distrib, one_mul] at hd
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  linarith

theorem charge {peak U b base M : ℝ} {fee : ι → ℝ}
    (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0)
    (hp : 0 < peak) (hz : ∀ x ∈ Ω, C x peak ≤ base)
    (hb : ∀ x ∈ Ω, b ≤ B x)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M)
    {a : V → ι → ℝ}
    (hgain : ∀ i, M * fee i + 1 ≤ ∑ v ∈ s, w v * a v i)
    (hPF : ∀ x, Ω ∈ 𝓝 x → ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * B (x - c • fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    b - base ≤ peak * U := by
  obtain ⟨z, hz', D, hD⟩ := differentiable h hΩ
  have hmem := mem_of_mem_nhds hz'
  have c₁ := (sub_le_sub (hb z hmem) (hz z hmem)).trans (cost_le_peak_mul h hz' hD hp)
  have c₂ := compare hD hw (hPF z hz')
  have c₃ : D (M • fee + 1) ≤ _ :=
    (derivative_mono h hz' hD (by intro i; simpa [Finset.sum_apply] using hgain i)).trans c₂
  rw [map_add, map_smul, smul_eq_mul, add_le_add_iff_left] at c₃
  exact c₁.trans (mul_le_mul_of_nonneg_left c₃ hp.le)

#print axioms compare
#print axioms charge
end OrbArithmetic.Simultaneous
