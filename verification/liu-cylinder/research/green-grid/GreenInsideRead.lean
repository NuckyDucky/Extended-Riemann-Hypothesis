import GreenInsideLayer
import GreenInsideGaussian

/-! One fixed Gaussian for the signed and unsigned readings in the sextic.
The larger direction can vary at every shift. -/
noncomputable section
namespace GreenInsideRead
open FieldTarget NumberField GreenInsideLayer PrimeHorn GreenTraffic
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open AxisGaussian (read)
open private window exact_sum from AxisGaussianPass
open scoped Classical

local notation "K" => Discriminant23GaloisField

def contrast (p : Nat.Primes) := discriminant23PrimeLogWeight p.val * factor p
def total (P : PlaceChoices) (p : Nat.Primes) :=
  (green P p.val / 2 + turn P p.val) * factor p

def score (P : PlaceChoices) (B V T D u : ℝ) :=
  let z := read contrast B V T D u
  read (total P) B V T D u + max (-z) (z/2)

theorem combine (a b : ℝ) :
    (a + 2*b) + max (-(2*(b-a))) (2*(b-a)/2) = 3 * max a b := by
  rw [← max_add_add_left, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  congr 1 <;> ring

theorem readings (P : PlaceChoices) (B V T D u : ℝ)
    (late : Real.log 23 < T-u-D) :
    let I := read (primeWeight (1 : Gal(K/ℚ))) B V T D u
    let C := read (AxisLayer.mean inc) B V T D u
    read contrast B V T D u = 2*(C-I) ∧
    read (total P) B V T D u = I + 2*C := by
  obtain ⟨S,hs⟩ := window T u D
  have good : ∀ p ∈ S, p.val ≠ 23 := by
    intro p hp h
    have he := (abs_le.mp ((hs p).mp hp)).1
    rw [h] at he
    norm_num at he
    linarith only [he,late]
  dsimp only
  simp only [exact_sum _ B V T D u hs]
  constructor
  · exact weighted P S good _
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hg,ht⟩ := GreenInsideLayer.split P p (good p hp)
    rw [total, ← hg, ← ht]
    ring

theorem exact_score (P : PlaceChoices) (B V T D u : ℝ)
    (late : Real.log 23 < T-u-D) :
    score P B V T D u = 3 * max (read (primeWeight (1 : Gal(K/ℚ))) B V T D u)
      (read (AxisLayer.mean inc) B V T D u) := by
  obtain ⟨h,h'⟩ := readings P B V T D u late
  unfold score
  rw [h,h']
  exact combine _ _

#print axioms combine
#print axioms readings
#print axioms exact_score
end GreenInsideRead
