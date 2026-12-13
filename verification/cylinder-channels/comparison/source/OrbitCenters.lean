import OrbitAny
import OrbitRescaleRound
import OrbitRegular

/-!
# A single pole tested at every prescribed power

We keep the observable X(b,b^J) unchanged. For b=t^A, the resolution
and rounding tolerance come from the smaller base t. The auxiliary m'
equals t^(A(J+50)-50). The regularity predicates below refer to this
auxiliary scale, and both bands lie in the physical window.
-/
namespace FieldTarget.OrbitCenters
open Real Filter
open OrbitRescale (exponent)
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

def Reading (q A J t d : ℕ) (H core : Band) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier,
    log q / d + (((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1)) ≤
      core.weight (s / Xval (t^A) ((t^A)^J)) w

/-- The same direction and dilation constant work throughout the tail. -/
def Witness (q A J d : ℕ) (c : ℝ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop,
    let m' := t ^ exponent A J
    ∃ H L core, RegularH t m' c H ∧ RegularL t m' q L core ∧ H.carrier.Nonempty ∧
      H.carrier ⊆ Set.Icc (1/((t^A:ℕ):ℝ)) ((t^A:ℕ):ℝ) ∧
      L.carrier ⊆ Set.Icc (1/((t^A:ℕ):ℝ)) ((t^A:ℕ):ℝ) ∧ Reading q A J t d H core w

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

/-- A is chosen before the physical exponent, digit prime, and base. -/
theorem all
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (hw : ∀ g p, 0 ≤ w g p) (hw' : ∀ g p, w g p ≤ log p.val / p.val) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ J q : ℕ, 1 < q → ∃ g c, 0 < c ∧ Witness q A J d c (w g) := by
  obtain ⟨A,ha,hcut⟩ := OrbitRescale.common hl
  refine ⟨A,ha,fun J q hq => ?_⟩
  obtain ⟨g,c,hc,hs⟩ := OrbitRescale.spread hexp hmain hconj hreal hu hpole ha hcut J q hq
  refine ⟨g,c,hc,?_⟩
  unfold Witness
  filter_upwards [hs, OrbitAny.rounded q (exponent A J) hq, eventually_ge_atTop 2] with t h hr ht
  obtain ⟨H,hH,_,hsub,hread⟩ := h
  have ht1 : 1 ≤ t := by omega
  have hm := (OrbitRescale.read ha J ht1 q H d (w g)).mpr hread
  obtain ⟨L,core,hL,he⟩ := hr H d (w g) hH.subset (hw g) (hw' g) hm
  exact ⟨H,L,core,hH,hL,OrbitRegular.carrier ht (OrbitRescale.pos ha) hc hH,hsub,
    hL.subset.trans (OrbitRescale.window ha ht1),
    (OrbitRescale.excess ha J ht1 q H core d (w g)).mp he⟩

/-- It suffices to obstruct one chosen family of observations for each A. -/
theorem no_pole (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hw : ∀ g p, 0 ≤ w g p) (hw' : ∀ g p, w g p ≤ log p.val / p.val)
    (cap : ∀ A : ℕ, 2 ≤ A → ∃ J q : ℕ, 1 < q ∧
      ∀ g c, 0 < c → ¬ Witness q A J d c (w g))
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : ∀ g, r g ρ = 0 := by
  intro g
  by_contra hg
  obtain ⟨A,ha,h⟩ := all hexp hmain hconj hreal hl hu ⟨g,hg⟩ hw hw'
  obtain ⟨J,q,hq,hcap⟩ := cap A ha
  obtain ⟨i,c,hc,hi⟩ := h J q hq
  exact hcap i c hc hi

end FieldTarget.OrbitCenters

#print axioms FieldTarget.OrbitCenters.all
#print axioms FieldTarget.OrbitCenters.no_pole
