import OrbitCap
import OrbitRange
import OrbitHorizon
import OrbitRecenterUnique

/-!
# The exact exponent range for the field bound

A single digit prime works for all physical exponents. The raw bound
holds precisely at positive exponents. On inhabited bands it holds at
every exponent. The recentered inequality also works for physical
exponent zero and has witnesses at the auxiliary scale.
-/
namespace FieldTarget.OrbitPositiveCap
open OrbitRescale (exponent)
open OrbitRecenter (Frame ImageCap)
open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Arbitrary fixed J. The eventual base may depend on J and c. -/
theorem exact_range :
    ∃ q : ℕ, q.Prime ∧ ∀ (J : ℕ) (c : ℝ), 0 < c →
      OrbitRange.InhabitedBound q J (Module.finrank ℚ K) c (fun g : Gal(K/ℚ) => primeWeight g) ∧
      (OrbitRange.Bound q J (Module.finrank ℚ K) c (fun g : Gal(K/ℚ) => primeWeight g) ↔ 0 < J) := by
  obtain ⟨q,hq,h⟩ := OrbitCap.raw K
  refine ⟨q,hq,fun J c hc => ?_⟩
  have hh : OrbitRange.InhabitedBound q J (Module.finrank ℚ K) c (fun g : Gal(K/ℚ) => primeWeight g) :=
    OrbitRange.inhabited (fun hJ => h ⟨J,hJ,c,hc⟩)
  exact ⟨hh, OrbitRange.exact_range hq.two_le hc hh⟩

/-- Each frame has a nonempty regular test for a fixed positive constant.
The inequality holds for every direction and every admissible triple. -/
theorem all_centers :
    ∃ q : ℕ, q.Prime ∧ ∀ (A : ℕ), 2 ≤ A → ∀ J : ℕ,
      (∀ c : ℝ, 0 < c → ∀ᶠ b in atTop,
        ImageCap A J q b c (Module.finrank ℚ K) (fun g : Gal(K/ℚ) => primeWeight g)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        ∃ n : ℕ, let t := q^n
          Frame A J q b t ∧ ∃ L core H, RegularL t (t ^ exponent A J) q L core ∧
            RegularH t (t ^ exponent A J) c H ∧ H.carrier.Nonempty) := by
  obtain ⟨q,hq,h⟩ := exact_range K
  refine ⟨q,hq,fun A ha J => ⟨fun c hc => ?_,?_⟩⟩
  · have hb := (h (exponent A J) c hc).2.mpr (OrbitRescale.pos ha)
    exact OrbitRecenter.digit_cap ha J hq.one_lt hb
  · obtain ⟨c,hc,ht⟩ := OrbitRegular.regular hq.two_le (OrbitRescale.pos (J := J) ha)
    exact ⟨c,hc,OrbitRecenter.digit ha J hq.one_lt ht⟩

/-- The field and digit prime are fixed first. At each b every pair
in a growing square is then admissible, with a common shrinking floor
on the regularity constant. No growth rate for R is assumed. -/
theorem simultaneous :
    ∃ q : ℕ, q.Prime ∧ ∃ (k : ℕ → ℕ → ℝ) (R : ℕ → ℕ), Monotone R ∧
      Tendsto R atTop atTop ∧ (∀ A J, 0 < k A J) ∧
      ∀ b A J, 2 ≤ A → A ≤ R b → J ≤ R b →
        ∀ c : ℝ, 1 / ((R b : ℝ) + 1) ≤ c →
          OrbitHorizon.AtBase q (Module.finrank ℚ K)
            (fun g : Gal(K/ℚ) => primeWeight g) b A J c (k A J) := by
  obtain ⟨q,hq,h⟩ := exact_range K
  exact ⟨q,hq,OrbitHorizon.shrinking hq.two_le (fun J hJ c hc => (h J c hc).2.mpr hJ)⟩

end FieldTarget.OrbitPositiveCap

#print axioms FieldTarget.OrbitPositiveCap.exact_range
#print axioms FieldTarget.OrbitPositiveCap.all_centers
#print axioms FieldTarget.OrbitPositiveCap.simultaneous
