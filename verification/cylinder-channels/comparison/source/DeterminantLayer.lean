import DeterminantBand
import RelativeGrid
import FrobeniusTurns

/-! # From modular ranks to relative disk certificates

Each direction may use a different dilation and matrix. In the specific
degree-24 compositum the two directions have identical local weights,
so a single witness serves both, at every prime.
-/

namespace FieldTarget.PrimePairs.RelativeGrid

open Filter NumberField ArtinPrimitiveRootsConjecture
open CylinderDet RelativeSelector FixedDottieMesh MinimalCompositum
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
    (i : k →+* K)

/-- One matrix at an admissible dilation for each relative direction. -/
def RankCap (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
    ∀ g : Layer i, ∃ t ∈ s.H.carrier,
      RankPass (s.core.primes (t / s.X)) (localFactor g.val)
        (Real.log q / Module.finrank ℚ K + (s.b : ℝ) / s.m)

omit [NumberField k] in
theorem rankCap_iff (q : ℕ) : RankCap i q ↔ Cap i q := by
  simp only [RankCap, Cap, band_rankPass_iff]

variable [IsGalois ℚ K]

theorem rank_disk_lift {q : ℕ} (hq : q.Prime) (cap : RankCap i q) (ha : FrobAnalytic K)
    {f F : ℂ → ℂ} (hf : IsContinuation K f) (hF : IsContinuation k F)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 →
      (orderPerDegree k F x).re ≤ (orderPerDegree K f x).re)
    {a : Address} (hbase : TwoPass k a) : TwoPass K a :=
  disk_lift i hq ((rankCap_iff i q).mp cap) ha hf hF hreal hbase

theorem rank_records {q : ℕ} (hq : q.Prime) (cap : RankCap i q) (ha : FrobAnalytic K)
    (hk : DedekindZetaRH k) (B : ℚ) (hB : twoCap K ≤ B) (N H : ℕ) :
    ∃ (t : ℕ) (D : GridData N H t),
      Measured K t t D ∧ checkGrid N H t t t B D = true :=
  records i hq ((rankCap_iff i q).mp cap) ha hk B hB N H

/-- There is no prime-size assumption here. -/
theorem turn_factor_eq (g h : Turn) : localFactor h.val = localFactor g.val := by
  funext p
  rw [localFactor, localFactor, FrobeniusTurns.turn_mass_eq g h p]

def TurnRankCap (g : Turn) (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
    ∃ t ∈ s.H.carrier, RankPass (s.core.primes (t / s.X)) (localFactor g.val)
      (Real.log q / 24 + (s.b : ℝ) / s.m)

theorem turn_rankCap_iff (g : Turn) (q : ℕ) :
    TurnRankCap g q ↔ Cap lowerInclusion q := by
  rw [← rankCap_iff, RankCap, TurnRankCap, upper_finrank, Nat.cast_ofNat]
  refine forall_congr' fun P => eventually_congr ?_
  filter_upwards with s
  refine ⟨fun h g' => ?_,fun h => h g⟩
  rw [turn_factor_eq g g']
  exact h

theorem turn_records (g : Turn) {q : ℕ} (hq : q.Prime)
    (cap : TurnRankCap g q) (ha : FrobAnalytic Upper)
    (hk : DedekindZetaRH CommutatorField) (B : ℚ) (hB : twoCap Upper ≤ B) (N H : ℕ) :
    ∃ (t : ℕ) (D : GridData N H t),
      Measured Upper t t D ∧ checkGrid N H t t t B D = true :=
  records lowerInclusion hq ((turn_rankCap_iff g q).mp cap) ha hk B hB N H

end FieldTarget.PrimePairs.RelativeGrid

#print axioms FieldTarget.PrimePairs.RelativeGrid.rankCap_iff
#print axioms FieldTarget.PrimePairs.RelativeGrid.rank_disk_lift
#print axioms FieldTarget.PrimePairs.RelativeGrid.rank_records
#print axioms FieldTarget.PrimePairs.RelativeGrid.turn_factor_eq
#print axioms FieldTarget.PrimePairs.RelativeGrid.turn_rankCap_iff
#print axioms FieldTarget.PrimePairs.RelativeGrid.turn_records
