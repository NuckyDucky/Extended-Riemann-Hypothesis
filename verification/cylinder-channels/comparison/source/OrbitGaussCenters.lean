import OrbitGaussUniform
import OrbitCenters

/-!
# Uniform direction at the original center

The exponent A is fixed first. For each J, a single direction and
regularity constant then work for every digit base. The cap may select
the digit base in response to that direction and constant.
-/
namespace FieldTarget.OrbitGauss
open OrbitCenters (Witness)
open OrbitRescale (exponent)
open Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

theorem all
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ J : ℕ, ∃ g c, 0 < c ∧ ∀ q : ℕ, 1 < q → Witness q A J d c (w g) := by
  obtain ⟨A,ha,hcut⟩ := OrbitRescale.common hl
  refine ⟨A,ha,fun J => ?_⟩
  obtain ⟨g,c,hc,hs⟩ := uniform_spread han hreal hu hpole ha hcut J
  refine ⟨g,c,hc,fun q hq => ?_⟩
  unfold Witness
  filter_upwards [hs q hq, OrbitAny.rounded q (exponent A J) hq, eventually_ge_atTop 2]
    with t h hr ht
  obtain ⟨H,hH,hm,hsub,_⟩ := h
  obtain ⟨L,core,hL,he⟩ := hr H d (w g) hH.subset (han g).nonneg (han g).le hm
  have ht1 : 1 ≤ t := by omega
  exact ⟨H,L,core,hH,hL,OrbitRegular.carrier ht (OrbitRescale.pos ha) hc hH,hsub,
    hL.subset.trans (OrbitRescale.window ha ht1),
    (OrbitRescale.excess ha J ht1 q H core d (w g)).mp he⟩

theorem no_pole
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (cap : ∀ A : ℕ, 2 ≤ A → ∃ J : ℕ, ∀ g c, 0 < c →
      ∃ q : ℕ, 1 < q ∧ ¬ Witness q A J d c (w g))
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : ∀ g, r g ρ = 0 := by
  intro g
  by_contra hg
  obtain ⟨A,ha,h⟩ := all han hreal hl hu ⟨g,hg⟩
  obtain ⟨J,hcap⟩ := cap A ha
  obtain ⟨i,c,hc,hi⟩ := h J
  obtain ⟨q,hq,hq'⟩ := hcap i c hc
  exact hq' (hi q hq)

end FieldTarget.OrbitGauss

#print axioms FieldTarget.OrbitGauss.all
#print axioms FieldTarget.OrbitGauss.no_pole
