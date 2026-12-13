import RelativeDisk
import CylinderComparison
import FixedDottieCheckedGrid
import FixedDottieTwoGrid

/-!
# A replaceable prime input for the Dottie matrix test

The input is a weighted inequality restricted to one relative layer. It is
used directly at each disk. The local implication needs the real-axis
order comparison and one lower pass, with no upper-field RH assumption.
-/

namespace FieldTarget.PrimePairs.RelativeGrid

open Filter NumberField ArtinPrimitiveRootsConjecture RelativeSelector FixedDottieMesh
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private clear_at_iff from FixedDottieTwoGrid

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
  (i : k →+* K)

/-- The dilation is allowed to depend on the direction. -/
def Cap (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
    ∀ g : Layer i, ∃ t ∈ s.H.carrier,
      s.core.weight (t / s.X) (primeWeight g.val) <
        Real.log q / Module.finrank ℚ K + (s.b : ℝ) / s.m

omit [NumberField k] in
theorem cap_iff (q : ℕ) :
    Cap i q ↔ ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
      ∀ g : Layer i, ¬ s.Excess g.val⁻¹ := by
  simp only [Cap, Scale.Excess, BandExcess, Scale.X, inv_inv, not_forall, not_le, exists_prop]

variable [IsGalois ℚ K]

omit [NumberField k] in
/-- One supplier for Cap. Everything below this step also accepts a direct
prime argument for that inequality. -/
theorem cap_of_comparison (cheb : Chebotarev K) : ∃ q : ℕ, q.Prime ∧ Cap i q := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  refine ⟨Q.q,Q.prime_q,(cap_iff i _).mpr ?_⟩
  intro P
  filter_upwards [CylinderComparison.no_excess K cheb Q hq.le P] with s hs g
  exact hs g.val⁻¹

theorem disk_lift {q : ℕ} (hq : q.Prime) (cap : Cap i q) (ha : FrobAnalytic K)
    {f F : ℂ → ℂ} (hf : IsContinuation K f) (hF : IsContinuation k F)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 →
      (orderPerDegree k F x).re ≤ (orderPerDegree K f x).re)
    {a : Address} (hbase : TwoPass k a) : TwoPass K a := by
  by_contra hmiss
  obtain ⟨g,P,often⟩ := disk_excess i ha hf hF hreal hbase hmiss q hq.one_lt
  exact often (((cap_iff i q).mp cap P).mono fun _ hs => hs g)

/-- Every fixed finite rectangle admits one successful measured matrix record
per disk, with the same order, integration cutoff and precision across the box. -/
theorem records {q : ℕ} (hq : q.Prime) (cap : Cap i q) (ha : FrobAnalytic K)
    (hk : DedekindZetaRH k) (B : ℚ) (hB : twoCap K ≤ B) (N H : ℕ) :
    ∃ (t : ℕ) (D : GridData N H t),
      Measured K t t D ∧ checkGrid N H t t t B D = true := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨F,hF,_⟩ := existsContinuation k
  apply (clear_iff_checked_grid K B hB N H).mp
  intro a _
  apply (clear_at_iff K a).mpr
  apply (nonzero_iff_two_moments K a).mpr
  refine disk_lift i hq cap ha hf hF ?_ ?_
  · intro x hx hx'
    rw [base_order_zero hF hk (z := ↑x) hx hx',Complex.zero_re]
    exact order_nonneg hf hx'
  · apply (twoPass_iff_orders hF a).mpr
    intro z hz
    exact base_order_zero hF hk (disk_strip hz).1 (disk_strip hz).2

theorem field_of_cap {q : ℕ} (hq : q.Prime) (cap : Cap i q) (ha : FrobAnalytic K)
    (hk : DedekindZetaRH k) : DedekindZetaRH K := by
  obtain ⟨b,hb⟩ := exists_nat_gt (twoCap K)
  have hB : twoCap K ≤ ((b : ℚ) : ℝ) := by simpa using hb.le
  exact (rh_iff_checked_grid K b hB).mpr fun n => records i hq cap ha hk b hB n n

end FieldTarget.PrimePairs.RelativeGrid

#print axioms FieldTarget.PrimePairs.RelativeGrid.cap_iff
#print axioms FieldTarget.PrimePairs.RelativeGrid.cap_of_comparison
#print axioms FieldTarget.PrimePairs.RelativeGrid.disk_lift
#print axioms FieldTarget.PrimePairs.RelativeGrid.records
#print axioms FieldTarget.PrimePairs.RelativeGrid.field_of_cap
