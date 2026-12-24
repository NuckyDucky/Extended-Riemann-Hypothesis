import GreenGridScale

/-!
# How strong is the one-J cap?

The cap `GreenGrid.Pair K J` has two halves. Here the rational half alone,
`Guard ℚ J (· = 1)`, is shown to give a zero-free strip for the Riemann zeta
function: ζ(z) ≠ 0 for 1/2 + 51/(2J+100) < Re z < 1.

So no proof of the cap at one fixed J can be easier than a quasi-Riemann
hypothesis for ζ itself. That is a strip of fixed width that is not known
today. This is the reason the cylinder's exact identities (volumes, spire
reader, twelve-class duals) can't supply the cap without new analytic input.

Extracted from the ℚ step of `GreenGrid.clear` (2b0a04f2).
OPENAI MARKS: `IsContinuation`, `existsContinuation`, `meromorphicZeta`
(0a7d702b, Apache-2.0). Tensor geometry: none. The cap is a hypothesis.
-/
noncomputable section
namespace ClassChebotarev.RationalCap
open GreenGrid Filter NumberField FieldTarget FieldTarget.PrimePairs RelativeSelector AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The rational half of the cap gives a quasi-RH strip for ζ. -/
theorem zeta_strip_of_rational_cap {J : ℕ} (hJ : 100000 ≤ J)
    (cap : Guard ℚ J (fun g => g = 1)) {z : ℂ}
    (hl : cutoff J < z.re) (hu : z.re < 1) : riemannZeta z ≠ 0 := by
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  have base : orderPerDegree ℚ F z = 0 := by
    have sign (x : ℝ) (ha : 1/2 < x) (hb : x < 1) : 0 ≤ (-orderPerDegree ℚ F x).re := by
      simp [rational_real_order hF ha hb]
    exact neg_eq_zero.mp (vanish hJ cap (fun _ : Unit => 1) (by simp)
      (r := fun s => -orderPerDegree ℚ F s) (by simpa using OrbitAnalyticTurn.identity hF)
      sign hl hu)
  have hz1 : z ≠ 1 := by rintro rfl; simp at hu
  have hFz : F z ≠ 0 := fun h => order_detects hF h base
  rw [← hF.meromorphicZeta_eq_riemannZeta hz1]
  exact fun h => hFz ((meromorphicZeta_zero_iff hz1).mp h)

end ClassChebotarev.RationalCap
end

#print axioms ClassChebotarev.RationalCap.zeta_strip_of_rational_cap
