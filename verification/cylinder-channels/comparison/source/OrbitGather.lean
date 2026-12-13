import OrbitGaussCenters
import OrbitObstruction

/-!
# Simultaneous observations at a common physical center

At fixed J the direction and regularity constant precede the finite set Q.
Each digit base keeps its own auxiliary frame and bands. At a common physical
b all readings use Xval b (b^J). A cap can choose its member of Q after b.
-/
namespace FieldTarget.OrbitGather
open Filter OrbitRecenter
open OrbitCenters (Witness every_base)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {A J d : ℕ} {c : ℝ} {v : Nat.Primes → ℝ}

theorem simultaneous (ha : 2 ≤ A) (h : ∀ q : ℕ, 1 < q → Witness q A J d c v)
    (Q : Finset ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ q ∈ Q, 1 < q → ∃ n : ℕ,
      Frame A J q b (q^n) ∧ Observation A J b (q^n) q d c v := by
  apply (eventually_all_finset Q).mpr
  intro q _
  by_cases hq : 1 < q
  · filter_upwards [every_base ha hq (h q hq)] with b hb _
    exact hb
  · filter_upwards with b hq'
    exact (hq hq').elim

/-- A cap on a single weight, with a finite menu of digit bases. -/
def Changing (A J d : ℕ) (c : ℝ) (v : Nat.Primes → ℝ) : Prop :=
  ∃ Q : Finset ℕ, ∃ᶠ b : ℕ in atTop, ∃ q ∈ Q, 1 < q ∧
    ImageCap A J q b c d (fun _ : Unit => v)

theorem blocked (ha : 2 ≤ A) (cap : Changing A J d c v) :
    ¬ ∀ q : ℕ, 1 < q → Witness q A J d c v := by
  intro h
  obtain ⟨Q,hQ⟩ := cap
  obtain ⟨b,⟨q,hq,hq',hb⟩,hobs⟩ := (hQ.and_eventually (simultaneous ha h Q)).exists
  obtain ⟨n,f,hn⟩ := hobs q hq hq'
  exact no_observation (w := fun _ : Unit => v) hq' hb f () hn

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {ρ : ℂ}

/-- One direction recurs on cofinally many exponents, even after restricting
to any prescribed cofinal subset. The constant can depend on the exponent. -/
theorem common_on
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    {P : ℕ → Prop} (hP : ∃ᶠ J in atTop, P J) :
    ∃ A : ℕ, 2 ≤ A ∧ ∃ g, ∃ᶠ J : ℕ in atTop, P J ∧
      ∃ k : ℝ, 0 < k ∧ ∀ q : ℕ, 1 < q → Witness q A J d k (w g) := by
  obtain ⟨A,ha,h⟩ := OrbitGauss.all han hreal hl hu hpole
  refine ⟨A,ha,frequently_exists.mp ?_⟩
  apply hP.mono
  intro J hJ
  obtain ⟨g,hg⟩ := h J
  exact ⟨g,hJ,hg⟩

theorem common
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ A : ℕ, 2 ≤ A ∧ ∃ g, ∃ᶠ J : ℕ in atTop,
      ∃ k : ℝ, 0 < k ∧ ∀ q : ℕ, 1 < q → Witness q A J d k (w g) := by
  obtain ⟨A,ha,h⟩ := OrbitGauss.all han hreal hl hu hpole
  exact ⟨A,ha,frequently_exists.mp (Eventually.of_forall h).frequently⟩

theorem no_pole
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (cap : ∀ A : ℕ, 2 ≤ A → ∃ J : ℕ, ∀ g k, 0 < k → Changing A J d k (w g))
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : ∀ g, r g ρ = 0 := by
  intro g
  by_contra hg
  obtain ⟨A,ha,h⟩ := OrbitGauss.all han hreal hl hu ⟨g,hg⟩
  obtain ⟨J,hcap⟩ := cap A ha
  obtain ⟨i,k,hk,hi⟩ := h J
  exact blocked ha (hcap i k hk) hi

theorem no_pole_cofinal
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (cap : ∀ A : ℕ, 2 ≤ A → ∀ g, ∀ᶠ J : ℕ in atTop,
      ∀ k, 0 < k → Changing A J d k (w g))
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : ∀ g, r g ρ = 0 := by
  intro g
  by_contra hg
  obtain ⟨A,ha,i,hi⟩ := common han hreal hl hu ⟨g,hg⟩
  obtain ⟨J,⟨k,hk,h⟩,hcap⟩ := (hi.and_eventually (cap A ha i)).exists
  exact blocked ha (hcap k hk) h

end FieldTarget.OrbitGather

#print axioms FieldTarget.OrbitGather.simultaneous
#print axioms FieldTarget.OrbitGather.blocked
#print axioms FieldTarget.OrbitGather.common_on
#print axioms FieldTarget.OrbitGather.common
#print axioms FieldTarget.OrbitGather.no_pole
#print axioms FieldTarget.OrbitGather.no_pole_cofinal
