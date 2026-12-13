import SpireProjection
import PaintedTower
import DeterminantCopies

/-!
# Returning from a measured spire to the painted prime estimate

A painted label is the encoder's input. Only the complex reading of
that label goes to the decoder. The determinant test itself may use
any integral matrix whose modular rank losses meet the specified bounds.
-/
namespace FieldTarget.PrimePairs.SpireReader

open Filter Topology Finset SuperZeta.Moments
open PrimeHorn CylinderBand CylinderBand.Twelve MinimalCompositum
open CylinderDet RelativeSelector TurnReading ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
noncomputable section

def lookup (v : Idx → ℝ) (z : ℂ) : ℝ :=
  ∑ j : Idx, if on z (slot j) then v j else 0

theorem lookup_correct {V : Idx → ℂ} (hv : Correct V) (i : Idx) (v : Idx → ℝ) :
    lookup v (V i) = v i := by
  simp [lookup,hv i]

theorem matrix_decoded {V : Idx → ℂ} (hv : Correct V) (i k : Idx) :
    lookup (fun j => M j k) (V i) = M i k := lookup_correct hv i _

def recoveredTurn (z : ℂ) : ℝ :=
  2 * ((∑ k, M (ix (1,.turn)) k * lookup (fun j => M j k) z) / 24)

theorem recovered {V : Idx → ℂ} (hv : Correct V) (i : Idx) :
    recoveredTurn (V i) = matrixRowTurn i := by
  simp only [recoveredTurn, matrix_decoded hv, matrixRowTurn]

def observedDensity (V : Idx → ℂ) (P : PlaceChoices) (p : Nat.Primes) : ℝ :=
  recoveredTurn (V (ix (paintAt P p.val))) * (((p.val:ℝ)-1)/p.val^2)/2

theorem restored {V : Idx → ℂ} (hv : Correct V) (P : PlaceChoices) :
    observedDensity V P = density P := by
  funext p
  simp only [observedDensity, recovered hv, density, matrixTurn]

theorem independent {V : Idx → ℂ} (hv : Correct V) (P P' : PlaceChoices) :
    observedDensity V P = density P' := by
  rw [restored hv P]
  funext p
  rw [density,density,matrixTurn_independent P P']

def ObservedCap (x : Nat.Primes → ℝ) (q : ℕ) : Prop :=
  ∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
    ∃ t ∈ s.H.carrier, RankPass (sample s t) x (threshold s)

/-- Read the actual price from any admissible matrix, using the integer product formula. -/
theorem det_of_rank {x : Nat.Primes → ℝ} {q : ℕ}
    (h : ObservedCap x q) : DetCap x q := by
  intro A
  filter_upwards [h A] with s hs
  obtain ⟨t,ht,n,ι,_,_,M,hn,hM,he,hb⟩ := hs
  exact ⟨t,ht,n,hn,(bill_le_height _ _ M hM he).trans_lt hb⟩

/-- A diagonal with one copy of p per requested rank loss attains the bill. -/
theorem rank_of_det {x : Nat.Primes → ℝ} {q : ℕ} (hx : ∀ p, 0 ≤ x p)
    (h : DetCap x q) : ObservedCap x q := by
  intro A
  filter_upwards [h A] with s hs
  obtain ⟨t,ht,n,hn,hb⟩ := hs
  have hpos : ∀ p ∈ sample s t, 0 ≤ x p := fun p _ => hx p
  exact ⟨t,ht,(rankPass_iff _ _ hpos).mpr ((pass_iff _ _ hpos).mpr ⟨n,hn,hb⟩)⟩

theorem cap_exact {V : Idx → ℂ} (hv : Correct V) (P : PlaceChoices) (q : ℕ) :
    ObservedCap (observedDensity V P) q ↔ RelativeGrid.Cap lowerInclusion q := by
  rw [restored hv P, ← det_iff P q]
  exact ⟨det_of_rank, rank_of_det (density_nonneg P)⟩

/-- A single auxiliary prime works across all vanishing readout errors,
all allowed paint choices and all sufficiently large observation counts.
The observation cutoff may depend on the error sequence. -/
theorem calibrated_rank {u : ℝ} (hu : Neutral u) {w : ℕ → ℂ} {c : ℂ}
    (hw : Observations w c) :
    ∃ q : ℕ, q.Prime ∧ ∀ e : ℕ → Idx → ℂ,
      (∀ i, Tendsto (fun N => e N i) atTop (𝓝 0)) →
      ∀ᶠ N in atTop, let V := fun i => encoded u w N i + e N i
      Correct V ∧ ∀ P : PlaceChoices, ObservedCap (observedDensity V P) q := by
  obtain ⟨q,hq,h⟩ := PaintedTower.prime_input
  refine ⟨q,hq,fun e he => ?_⟩
  filter_upwards [uniform hu hw he] with N hv
  exact ⟨hv,fun P => (cap_exact hv P q).mpr h⟩

theorem upper_of_reading {V : Idx → ℂ} (hv : Correct V) (P : PlaceChoices) {q : ℕ}
    (hq : q.Prime) (h : ObservedCap (observedDensity V P) q) : DedekindZetaRH Upper := by
  rw [restored hv P] at h
  exact PaintedTower.upper_of_det P hq (det_of_rank h)

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨w,hw⟩ := observations_exist 1 one_ne_zero
  obtain ⟨q,hq,h⟩ := calibrated_rank neutral_exists hw
  obtain ⟨N,hv,hr⟩ := (h (fun _ _ => 0) (fun _ => tendsto_const_nhds)).exists
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact upper_of_reading hv P hq (hr P)

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  PaintedTower.supplied_of_upper upper

end
end FieldTarget.PrimePairs.SpireReader

#print axioms FieldTarget.PrimePairs.SpireReader.lookup_correct
#print axioms FieldTarget.PrimePairs.SpireReader.matrix_decoded
#print axioms FieldTarget.PrimePairs.SpireReader.recovered
#print axioms FieldTarget.PrimePairs.SpireReader.restored
#print axioms FieldTarget.PrimePairs.SpireReader.independent
#print axioms FieldTarget.PrimePairs.SpireReader.det_of_rank
#print axioms FieldTarget.PrimePairs.SpireReader.rank_of_det
#print axioms FieldTarget.PrimePairs.SpireReader.cap_exact
#print axioms FieldTarget.PrimePairs.SpireReader.calibrated_rank
#print axioms FieldTarget.PrimePairs.SpireReader.upper_of_reading
#print axioms FieldTarget.PrimePairs.SpireReader.upper
#print axioms FieldTarget.PrimePairs.SpireReader.supplied_erh
