import OrbitCenters
import OrbitRange
import OrbitRecenterUnique

/-!
# Prime tests at arbitrary physical centers

The cap and the positive reading may choose their auxiliary digit powers
independently. Their physical centers agree. Uniqueness of a half-open
digit interval then identifies the two powers. This lets one refute a
positive reading with a cap on only an unbounded subsequence.
-/
namespace FieldTarget.OrbitCenters
open Filter OrbitRecenter
open OrbitRescale (exponent)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {A J q d : ℕ} {c : ℝ} {w : Nat.Primes → ℝ}

theorem every_base (ha : 2 ≤ A) (hq : 1 < q) (h : Witness q A J d c w) :
    ∀ᶠ b : ℕ in atTop, ∃ n : ℕ, Frame A J q b (q^n) ∧
      Observation A J b (q^n) q d c w := by
  filter_upwards [digit ha J hq h] with b hb
  obtain ⟨n,f,H,L,core,hH,hL,_,_,_,hr⟩ := hb
  exact ⟨n,f,f.observe hH hL ((OrbitRescale.excess ha J f.pos q H core d w).mpr hr)⟩

theorem blocked {ι : Type*} {W : ι → Nat.Primes → ℝ} (ha : 2 ≤ A) (hq : 1 < q)
    (cap : ∃ᶠ b in atTop, ImageCap A J q b c d W) (i : ι) :
    ¬ Witness q A J d c (W i) := by
  intro hw
  apply cofinal hq cap
  filter_upwards [every_base ha hq hw] with b hb
  obtain ⟨n,f,h⟩ := hb
  exact ⟨n,f,i,h⟩

theorem obstruction {ι : Type*} {W : ι → Nat.Primes → ℝ} (ha : 2 ≤ A) (hq : 1 < q)
    (cap : OrbitRange.Bound q (exponent A J) d c W) (i : ι) :
    ¬ Witness q A J d c (W i) := by
  have hc : ∀ᶠ b in atTop, ImageCap A J q b c d W := digit_cap ha J hq cap
  exact blocked ha hq hc.frequently i

end FieldTarget.OrbitCenters

#print axioms FieldTarget.OrbitCenters.every_base
#print axioms FieldTarget.OrbitCenters.blocked
#print axioms FieldTarget.OrbitCenters.obstruction
