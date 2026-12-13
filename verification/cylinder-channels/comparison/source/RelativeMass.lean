import RelativeLayer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict

/-!
# Prime side of the relative selector

The arithmetic of places uses the definitions of OpenAI math. The relative
selector can be evaluated at a single prime without an asymptotic exception.
-/

namespace FieldTarget.PrimePairs.RelativeSelector
open NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
local notation "frobMass" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]

theorem ram_one (p : Nat.Primes) (h : ¬ (p.val : ℤ) ∣ discr K)
    (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) (hv : v.resPrime = p) : v.e = 1 := by
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.property)).mp h
  exact hun.ramificationIdx_eq_one ⟨by rw [v.under_int, hv]⟩

variable [IsGalois ℚ K]

/-- The place definition of complete splitting equals the project prime-count test. -/
theorem splits_iff (p : Nat.Primes) :
    Splits K p ↔ rationalPrimeSplitsCompletely K p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v,hv⟩ := pPlaces_nonempty K p.val
  have hp := mem_pPlaces_iff.mp hv
  let I := Ideal.span ({(p.val : ℤ)} : Set ℤ)
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  let : v.asIdeal.LiesOver I := ⟨by rw [v.under_int,hp]⟩
  have he := Ideal.ramificationIdxIn_eq_ramificationIdx I v.asIdeal Gal(K/ℚ)
  have hf := Ideal.inertiaDegIn_eq_inertiaDeg I v.asIdeal Gal(K/ℚ)
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 K) Gal(K/ℚ)
  rw [he, hf, IsGalois.card_aut_eq_finrank] at h
  change (I.primesOver (𝓞 K)).ncard * v.deg = Module.finrank ℚ K at h
  rw [splits_iff_deg hp]
  change v.deg = 1 ↔ (I.primesOver (𝓞 K)).ncard = Module.finrank ℚ K
  constructor
  · intro ha
    simpa only [ha,mul_one] using h
  · intro ha
    rw [ha] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (mul_one _).symm)

variable [IsGalois ℚ k] (i : k →+* K)

/-- At each good prime, the full mass fixing k is the splitting indicator for k. -/
theorem fixed_mass [Fintype Gal(K/ℚ)] (p : Nat.Primes)
    (hk : ¬ (p.val : ℤ) ∣ discr k) (hK : ¬ (p.val : ℤ) ∣ discr K) :
    (∑ g : Gal(K/ℚ), if ∀ x, g (i x) = i x then frobMass g p else 0) =
      if rationalPrimeSplitsCompletely k p.val then (1 : ℝ) else 0 := by
  rw [← sum_weight_pPlaces K p, Finset.ite_sum_zero]
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass, frobPlaces, Finset.sum_filter, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvp := mem_pPlaces_iff.mp hv
  obtain ⟨g,hg⟩ := exists_isFrob (ram_one p hK v hvp)
  have hu : (v.comap i).resPrime = p := by rw [OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_comap,hvp]
  rw [Finset.sum_eq_single g, ite_eq_left hg, hg.fixes_iff i, ← splits_iff p,
      splits_iff_deg hu, OAI.NumberTheory.Transcendence.Arith.FinPlace.deg, ram_one p hk _ hu, one_mul]
  · intro j _ hne
    have hj : ¬ IsFrob v j := fun hf => hne (hf.unique hg)
    simp [hj]
  · simp

/-- The nonidentity part is precisely a relative splitting difference. -/
theorem layer_mass [Fintype Gal(K/ℚ)] [Fintype (Layer i)] (p : Nat.Primes)
    (hk : ¬ (p.val : ℤ) ∣ discr k) (hK : ¬ (p.val : ℤ) ∣ discr K) :
    (∑ g : Layer i, frobMass g.val p) =
      (if rationalPrimeSplitsCompletely k p.val then (1 : ℝ) else 0) -
      (if rationalPrimeSplitsCompletely K p.val then (1 : ℝ) else 0) := by
  let T := Finset.univ.filter (fun g : Gal(K/ℚ) => ∀ x, g (i x) = i x)
  have he : ∑ g ∈ T.erase 1, frobMass g p = ∑ g : Layer i, frobMass g.val p :=
    Finset.sum_subtype (p := fun g => (∀ x, g (i x) = i x) ∧ g ≠ 1)
      (T.erase 1) (by simp [T, and_comm]) (fun g => frobMass g p)
  have h := fixed_mass i p hk hK
  rw [← Finset.sum_filter, ← Finset.add_sum_erase T _ (show (1 : Gal(K/ℚ)) ∈ T by simp [T]),
    he, mass_one, splits_iff] at h
  rw [← h, add_sub_cancel_left]

end FieldTarget.PrimePairs.RelativeSelector

#print axioms FieldTarget.PrimePairs.RelativeSelector.ram_one
#print axioms FieldTarget.PrimePairs.RelativeSelector.splits_iff
#print axioms FieldTarget.PrimePairs.RelativeSelector.fixed_mass
#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_mass
