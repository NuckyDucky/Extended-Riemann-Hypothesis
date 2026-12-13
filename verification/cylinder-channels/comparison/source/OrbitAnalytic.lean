import OrbitObstruction
import OrbitGaussSpread

/-!
# A common resolution for all exponents from the prime analytic data

The error from the contour bound is charged only on the selected
windows. This version bypasses the full explicit-formula interface.
-/
namespace FieldTarget.OrbitCenters
open Filter Real
open OrbitRescale (exponent)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

theorem analytic
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ J q : ℕ, 1 < q → ∃ g c, 0 < c ∧ Witness q A J d c (w g) := by
  obtain ⟨A,ha,hcut⟩ := OrbitRescale.common hl
  refine ⟨A,ha,fun J q hq => ?_⟩
  obtain ⟨g,c,hc,hs⟩ := OrbitGauss.spread han hreal hu hpole ha hcut J q hq
  refine ⟨g,c,hc,?_⟩
  unfold Witness
  filter_upwards [hs, OrbitAny.rounded q (exponent A J) hq, eventually_ge_atTop 2] with t h hr ht
  obtain ⟨H,hH,_,hsub,hread⟩ := h
  have ht1 : 1 ≤ t := by omega
  have hm := (OrbitRescale.read ha J ht1 q H d (w g)).mpr hread
  obtain ⟨L,core,hL,he⟩ := hr H d (w g) hH.subset (han g).nonneg (han g).le hm
  exact ⟨H,L,core,hH,hL,OrbitRegular.carrier ht (OrbitRescale.pos ha) hc hH,hsub,
    hL.subset.trans (OrbitRescale.window ha ht1),
    (OrbitRescale.excess ha J ht1 q H core d (w g)).mp he⟩

end FieldTarget.OrbitCenters

#print axioms FieldTarget.OrbitCenters.analytic
