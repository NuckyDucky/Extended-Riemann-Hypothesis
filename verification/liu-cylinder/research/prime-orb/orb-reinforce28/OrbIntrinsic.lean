import OrbEmbedded
import DedekindSolvableClosure

/-! Compute the intrinsic degree-one weight of any number field. At the
lower field the identity mass need not be a splitting indicator. The
finite-place calculation follows Primes.FrobZeta in OpenAI math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0). -/
noncomputable section
namespace PrimeOrb.Intrinsic
open Filter Real FieldTarget NumberField
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.concreteInstances false

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [IsGalois ℚ K] [Fintype Gal(K/ℚ)] (i : k →+* K)

theorem degree_one (p : Nat.Primes)
    (upper : ∀ v ∈ pPlaces K p.val, v.e = 1)
    (lower : ∀ v ∈ pPlaces k p.val, v.e = 1) :
    (∑ g : Gal(K/ℚ), if ∀ x, g (i x) = i x then primeWeight g p else 0) =
    primeWeight (1 : Gal(k/ℚ)) p := by
  let F (v : OAI.NumberTheory.Transcendence.Arith.FinPlace k) : ℂ := if v.f = 1 then 1 else 0
  let C (g : Gal(K/ℚ)) : ℂ := if ∀ x, g (i x) = i x then 1 else 0
  have hsum : ∑ g, C g * Primes.mass g p =
      ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) := by
    simp only [Primes.mass, frobPlaces, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨g, hg⟩ := exists_isFrob (upper v hv)
    rw [Finset.sum_eq_single g,ite_eq_left hg,mul_comm]
    · simp only [F,C,hg.fixes_iff i]
    · intro g' _ hne
      have : ¬IsFrob v g' := fun hf => hne (hf.unique hg)
      simp [this]
    · simp
  have bot : (∑ v ∈ pPlaces k p.val, (v.place.weight : ℂ) * F v) =
      (Primes.mass (1 : Gal(k/ℚ)) p : ℂ) := by
    rw [Primes.mass,frobPlaces,Complex.ofReal_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp [F,isFrob_one_iff,OAI.NumberTheory.Transcendence.Arith.FinPlace.deg,lower v hv]
  rw [weight_push,bot] at hsum
  apply Complex.ofReal_injective
  rw [primeWeight,Complex.ofReal_mul,← hsum,Finset.sum_mul,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : ∀ x, g (i x) = i x <;> simp [C,hg,primeWeight]

theorem cofinite :
    ∀ᶠ p in Filter.cofinite, (∑ g : Gal(K/ℚ),
      if ∀ x, g (i x) = i x then primeWeight g p else 0) =
      primeWeight (1 : Gal(k/ℚ)) p := by
  filter_upwards [eventually_unramified K,eventually_unramified k] with p a b
  exact degree_one i p a b

variable {f F : ℂ → ℂ}

theorem identity (hf : IsContinuation k f) :
    PrimeAnalytic (primeWeight (1 : Gal(k/ℚ))) (fun z => -orderPerDegree k f z)
      (Module.finrank ℚ k) := by
  let L := RationalNormalClosure k
  let j := algebraMap k L
  let : Fintype Gal(L/ℚ) := Fintype.ofFinite _
  refine ⟨(OrbitAnalyticTurn.fixed j hf).congr_cofinite ?_, OrbitAnalyticTurn.boundary hf,
    primeWeight_nonneg _,primeWeight_le _⟩
  filter_upwards [cofinite j] with p hp
  rw [←hp,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun g _ => by split <;> simp

open FieldTarget.LiuOneWeight (θ scale range scale_pos scale_ge rational_weight residue weight)

theorem analytic (hf : IsContinuation k f) (hF : IsContinuation ℚ F) :
    PrimeAnalytic (weight k) (residue k f F) 2 := by
  have a := identity hf
  have b := OrbitAnalyticTurn.identity hF
  have hn : (scale k : ℂ) ≠ 0 := by exact_mod_cast (scale_pos k).ne'
  constructor
  · have h := (b.hasResidues.add (a.hasResidues.mul (-(θ : ℂ)))).mul (scale k : ℂ)⁻¹
    have he : (fun z => (scale k : ℂ)⁻¹ *
        (-orderPerDegree ℚ F z + -(θ : ℂ) * -orderPerDegree k f z)) = residue k f F := by
      funext z
      unfold residue
      ring
    rw [he] at h
    apply h.congr_cofinite
    exact Filter.Eventually.of_forall fun p => by
      simp only [weight,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
      ring
  · intro z hz
    have h₁ := a.boundary z hz
    have h₂ := b.boundary z hz
    change -orderPerDegree k f z = _ at h₁
    change -orderPerDegree ℚ F z = _ at h₂
    rw [residue,div_eq_iff hn]
    by_cases e : z = 1
    · rw [ite_eq_left e] at h₁ h₂ ⊢
      rw [neg_eq_iff_eq_neg.mp h₁,neg_eq_iff_eq_neg.mp h₂]
      simp only [scale,Module.finrank_self, Nat.cast_one, Nat.cast_ofNat,
        Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_ofNat,Complex.ofReal_natCast]
      ring
    · rw [ite_eq_right e] at h₁ h₂ ⊢
      rw [neg_eq_zero.mp h₁,neg_eq_zero.mp h₂]
      ring
  · intro p
    rw [weight,rational_weight]
    refine div_nonneg (sub_nonneg.mpr ?_) (scale_pos k).le
    have e : primeWeight (1 : Gal(k/ℚ)) p ≤ dLog p :=
      mul_le_of_le_one_left (dLog_pos p).le (mass_le_one _ _)
    exact (mul_le_of_le_one_left (primeWeight_nonneg _ p)
      (range.2.trans (by norm_num))).trans e
  · intro p
    rw [weight,div_le_iff₀ (scale_pos k)]
    exact (sub_le_self _ (mul_nonneg range.1.le (primeWeight_nonneg _ _))).trans
      ((b.le p).trans (le_mul_of_one_le_right ((b.nonneg p).trans (b.le p)) (scale_ge k)))

theorem receive (test : LiuLayer.SmoothCap (weight k) 2) :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH k := by
  apply PrimePairs.RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  exact LiuOneWeight.detect hf hz F
    (LiuLayer.vanish (analytic hf hF) (LiuOneWeight.sign hf hF) test hl hu)

#print axioms degree_one
#print axioms cofinite
#print axioms identity
#print axioms analytic
#print axioms receive
end PrimeOrb.Intrinsic
