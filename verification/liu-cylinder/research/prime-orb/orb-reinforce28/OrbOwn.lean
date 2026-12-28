import OrbPullback
import OrbIntrinsic

/-! Transport the original normalization to an arbitrary field. -/
noncomputable section
namespace PrimeOrb.Intrinsic
open Filter Real FieldTarget NumberField OrbArithmetic.Common
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.PrimePairs FieldTarget.PrimePairs.RelativeSelector
open FieldTarget.LiuOneWeight (θ)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option linter.concreteInstances false
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [IsGalois ℚ K] (i : k →+* K)

theorem same [Fintype Gal(K/ℚ)] :
    ∀ᶠ p in Filter.cofinite, LiuOneWeight.weight k p =
      ((Module.finrank ℚ K:ℝ)/(2:ℕ)) * blend id (Embedded.coefficient i θ) p := by
  filter_upwards [AxisLayer.total K,cofinite i] with p hp idsum
  have eq : blend id (Embedded.coefficient i θ) p =
      (dLog p - θ * primeWeight (1 : Gal(k/ℚ)) p) / Embedded.normal k K θ := by
    rw [← hp,← idsum,blend,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    by_cases e : ∀ x, g (i x) = i x <;>
      simp [Embedded.coefficient,e] <;> ring
  rw [eq,LiuOneWeight.weight,LiuOneWeight.rational_weight,Embedded.normal,LiuOneWeight.scale]
  have hk : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  push_cast
  have he : 1 - θ / Module.finrank ℚ k ≠ 0 :=
    (mul_pos_iff_of_pos_left (show 0 < (Module.finrank ℚ K:ℝ) by exact_mod_cast Module.finrank_pos)).mp
      (Embedded.normal_pos k K LiuOneWeight.range.1.le
        (LiuOneWeight.range.2.trans_lt (by norm_num))) |>.ne'
  field_simp

include i in
theorem at_digit (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P,
      ¬ BandExcess s.b s.m Q.q s.H s.core 2 (LiuOneWeight.weight k) := by
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  have ht := LiuOneWeight.range.1.le
  have hu : θ < 1 := LiuOneWeight.range.2.trans_lt (by norm_num)
  exact Pullback.normalized Q hq 2 (by decide) _ id (Embedded.coefficient i θ)
    (fun g => (Embedded.coefficient_pos _ ht hu g).le) (Embedded.mass_one _ ht hu) (same i) P

theorem all_weights (k : Type) [Field k] [NumberField k] :
    Single.Quiet 2 (LiuOneWeight.weight k) := by
  let L := RationalNormalClosure k
  obtain ⟨Q,hq⟩ := hasDigitPrimes L 1000000
  exact ⟨Q.q,Q.prime_q.one_lt,at_digit (algebraMap k L) Q hq.le⟩

theorem smooth (k : Type) [Field k] [NumberField k] :
    LiuLayer.SmoothCap (LiuOneWeight.weight k) 2 := by
  obtain ⟨f,hf,_⟩ := existsContinuation k
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  exact LiuLayer.smooth_of_band (analytic hf hF) (Single.to_band (all_weights k))

theorem all_fields (k : Type) [Field k] [NumberField k] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH k :=
  receive (smooth k)

theorem statement : _root_.ExtendedRiemannHypothesis.Statement := by
  intro k _ _
  obtain ⟨f,hf,_⟩ := existsContinuation k
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact all_fields k _ (continuation_dedekind hf) z hp hu
      ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (AxisLayer.right hf hu hz).elim

#print axioms same
#print axioms at_digit
#print axioms all_weights
#print axioms smooth
#print axioms all_fields
#print axioms statement
end PrimeOrb.Intrinsic
